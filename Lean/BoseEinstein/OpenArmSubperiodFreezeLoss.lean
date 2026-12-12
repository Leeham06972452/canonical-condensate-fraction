import BoseEinstein.OpenArmSubperiodFreezeSurvival
import BoseEinstein.OpenArmFrozenCountLoss

/-! # Quantitative subperiod freezing loss on the actual physical sample -/

namespace BoseEinstein.OpenArmSubperiodFreezeData

open MeasureTheory Set Filter
open OAI.HardSphere.Wiener (Time)
open scoped Classical

noncomputable section

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [MeasurableSpace I]
  {L : SideLength} (D : OpenArmSubperiodFreezeData Ω I I L)

omit [Fintype I] [DecidableEq I] in
private theorem measurable_pinSample (j : I × Fin 2) :
    Measurable (fun p : FreezeSample Ω I L ↦ pinSample p j) :=
  measurable_snd.comp (measurable_fst.comp
    ((measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp measurable_snd)))

omit [Fintype I] [DecidableEq I] in
/-- Visiting the site ball is measurable on the actual sampled bridge. -/
theorem measurableSet_pieceVisitsSite (z : Torus L) (j : I × Fin 2) :
    MeasurableSet {p : FreezeSample Ω I L | D.pieceVisitsSite p z j} := by
  let sample (p : FreezeSample Ω I L) := (z, pinSample p j)
  have hM : Measurable sample := measurable_const.prodMk (measurable_pinSample j)
  exact hM (measurableSet_openArmPinnedVisits L D.duration (openArmElapsedClock D.duration)
    (Icc 0 D.duration) (200 * D.r))

private theorem measurableSet_pieceRegular (j : I × Fin 2) :
    MeasurableSet {p : FreezeSample Ω I L | ¬ (D.sampledLayout.context p).pieceIrregular j} := by
  have hM : Measurable (fun p : FreezeSample Ω I L ↦ pinSample p j) := measurable_pinSample j
  have h := hM (measurableSet_openArmPinnedRegular D.duration D.u (openArmElapsedClock D.duration) (Icc 0 D.duration))
  convert h using 1
  ext p
  change (¬¬ MarkedSegment.RegularPiece D.u _ (Icc 0 D.duration)) ↔ _
  exact not_not

omit [Fintype I] [DecidableEq I] in
/-- The short-diameter screen on the actual two lifted arms is measurable. -/
theorem measurableSet_shortArmPair (i : I) : MeasurableSet {p : FreezeSample Ω I L | D.shortArmPair p i} := by
  let Q : Set OpenArmPinnedSample := ⋂ a : Time, ⋂ b : Time,
    {p | openArmLiftedNorm (openArmPinnedEval D.duration (fun _ ↦ a) p 0 -
      openArmPinnedEval D.duration (fun _ ↦ b) p 0) ≤ D.r / 8}
  have hQ : IsClosed Q := isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
    isClosed_le (continuous_openArmLiftedNorm.comp
      ((continuous_openArmPinnedEval D.duration (fun _ ↦ a) 0).sub
        (continuous_openArmPinnedEval D.duration (fun _ ↦ b) 0))) continuous_const
  rw [show {p : FreezeSample Ω I L | D.shortArmPair p i} =
    ⋂ s : Fin 2, (fun p ↦ pinSample p (i, s)) ⁻¹' Q by
      ext p
      simp only [Q, mem_ofPred_eq, mem_iInter, mem_preimage]
      rfl]
  exact MeasurableSet.iInter fun s ↦ hQ.measurableSet.preimage (measurable_pinSample (i, s))

omit [Fintype I] [DecidableEq I] in
private theorem measurable_vertexDist (x y : FreezeSample Ω I L → Torus L)
    (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun p ↦ torusDistance L (x p) (y p)) :=
  show Measurable ((fun q : Torus L × Torus L ↦ torusDistance L q.1 q.2) ∘
    (fun p ↦ (x p, y p))) from (continuous_torusDistance L).measurable.comp (hx.prodMk hy)

/-- The local count, regularity and separation witness forms a measurable
event of the whole sampled physical layout. -/
theorem measurableSet_sitePass (z : Torus L) : MeasurableSet {p : FreezeSample Ω I L | D.SitePass p z} := by
  have hCount := measurable_openArmVisitorCount Finset.univ (fun p j ↦ D.pieceVisitsSite p z j)
    (fun j _ ↦ D.measurableSet_pieceVisitsSite z j)
  have hVisitor : MeasurableSet {p : FreezeSample Ω I L | (D.siteVisitors p z).card ≤ D.visitorCap} :=
    measurableSet_le hCount measurable_const
  have hAnchor : MeasurableSet {p : FreezeSample Ω I L | (D.siteVisitors p z).card ≤ D.anchorCap} :=
    measurableSet_le hCount measurable_const
  have hRegular : MeasurableSet {p : FreezeSample Ω I L | ∀ j ∈ D.siteVisitors p z,
      ¬ (D.sampledLayout.context p).pieceIrregular j} := by
    simp only [D.mem_siteVisitors, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ (D.measurableSet_pieceVisitsSite z j).imp (D.measurableSet_pieceRegular j)
  have hNear (v : OpenArmSubperiodVertex I I) : MeasurableSet {p : FreezeSample Ω I L |
      torusDistance L z (D.sampledLayout.vertex p v) < 200 * D.r} :=
    measurableSet_lt (measurable_vertexDist _ _ measurable_const (D.sampledLayout.measurable_vertex v)) measurable_const
  have hSep : MeasurableSet {p : FreezeSample Ω I L | ∀ v w : OpenArmSubperiodVertex I I,
      D.ActiveVertex v → D.ActiveVertex w →
      v ≠ w → D.layout.vertexPhase v = D.layout.vertexPhase w →
      torusDistance L z (D.sampledLayout.vertex p v) < 200 * D.r →
      torusDistance L z (D.sampledLayout.vertex p w) < 200 * D.r →
      D.clearance < torusDistance L (D.sampledLayout.vertex p v) (D.sampledLayout.vertex p w)} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun v ↦ MeasurableSet.iInter fun w ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact (hNear v).imp ((hNear w).imp
      (measurableSet_lt (measurable_const (a := D.clearance)) (measurable_vertexDist _ _
        (D.sampledLayout.measurable_vertex v) (D.sampledLayout.measurable_vertex w))))
  convert hVisitor.inter (hAnchor.inter (hRegular.inter hSep)) using 1
  ext p
  exact ⟨fun h ↦ ⟨h.visitorCap, h.anchorCap, h.regular, h.separated⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

variable [DiscreteMeasurableSpace I]

/-- Applying the finite second-moment loss bound to actual subperiod freezing.
The sample map can come from any canonical path law, including a weighted
closed law with separately sampled marks. -/
theorem integral_frozenTerminalCount_le {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsFiniteMeasure μ]
    (sample : Ξ → FreezeSample Ω I L) (hSample : Measurable sample)
    (baseline : OpenArmPhysicalFreezeRecord I (I × Fin 2) L) (assign : Fin 2 → Equiv.Perm I)
    (hFits : ∀ᵐ ξ ∂μ, D.RecordFits assign (sample ξ))
    (ht : 0 < D.duration) (hr : 0 < D.r) (hs : D.clearance ≤ D.r) (z : Torus L)
    (S cand : Ξ → Finset I) (hS : ∀ i, MeasurableSet {ξ | i ∈ S ξ})
    (hCand : ∀ i, MeasurableSet {ξ | i ∈ cand ξ})
    (hShort : ∀ᵐ ξ ∂μ, ∀ i ∈ cand ξ,
      (∀ s, torusDistance L z ((sample ξ).2 i s).2 ≤ D.r) ∧ D.shortArmPair (sample ξ) i)
    {v : ℝ} (hv : 0 < v) :
    (∫ ξ, ((cand ξ ∩ ((D.dynamicGeometry baseline).rules (sample ξ).1).final (S ξ) (sample ξ).2).card : ℝ)
        / v ∂μ) ≤ Real.sqrt ((μ.real {ξ | ¬ D.SitePass (sample ξ) z}) *
          ∫ ξ, (((cand ξ).card : ℝ) / v) ^ 2 ∂μ) := by
  let G := D.dynamicGeometry baseline
  let bad : Set Ξ := {ξ | ¬ D.SitePass (sample ξ) z}
  have hBad : MeasurableSet bad := (D.measurableSet_sitePass z).compl.preimage hSample
  have hTests := G.observedTests (Prod.fst ∘ sample) (measurable_fst.comp hSample)
      (Prod.snd ∘ sample) (measurable_snd.comp hSample)
  apply integral_openArmFrozenCount_le hTests μ S cand hS hCand hBad hv
  filter_upwards [hFits, hShort] with ξ hF hD
  intro hξ i hi
  obtain ⟨hLocal, hSmall⟩ := hD i hi
  exact D.not_mem_final_of_sitePass baseline hF ht hr hs (not_not.mp hξ) (S ξ) hLocal hSmall

end
end BoseEinstein.OpenArmSubperiodFreezeData

