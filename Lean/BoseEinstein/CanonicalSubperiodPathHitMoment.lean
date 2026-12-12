import BoseEinstein.CanonicalSubperiodPathSelectionHits
import BoseEinstein.CanonicalSubperiodTerminalGlobalHitIntensity

/-! # The physical hit moment on the joint full-path law -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box)

local notation "Paired" => CanonicalSubperiodPairedSample b
local notation "Paths" => CanonicalSubperiodPathSelectionSample b
local notation "pairs" => canonicalSubperiodSelectedPairs b ∘ canonicalSubperiodPathSelectionSelected b

private def pairedHitCount {m : ℕ} (hm : 0 < m) (site : Child m)
    (A : Set (Torus b.side)) (p : Paired) : ℝ :=
  let c := canonicalSubperiodPairCellCode b p.1 hm p.2
  canonicalSubperiodPairCellHitCount b p.1 hm c site A (canonicalSubperiodPairCellSplit b p.1 c p.2)

private theorem measurable_pairedHitCount {m : ℕ} (hm : 0 < m) (site : Child m)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) : Measurable (pairedHitCount b hm site A) := by
  apply measurable_deletionSigmaFamily
  intro j S hS
  let g (c : CanonicalSubperiodPairCellCode b j m) (p : CanonicalSubperiodPairFibre b j) :=
    canonicalSubperiodPairCellHitCount b j hm c site A (canonicalSubperiodPairCellSplit b j c p)
  have hMeas (c : CanonicalSubperiodPairCellCode b j m) : Measurable (g c) :=
    (measurable_canonicalSubperiodPairCellHitCount b j hm c site hA).comp
      (canonicalSubperiodPairCellSplit b j c).measurable
  have he : (fun p : CanonicalSubperiodPairFibre b j ↦ pairedHitCount b hm site A ⟨j, p⟩) ⁻¹' S =
      ⋃ c : CanonicalSubperiodPairCellCode b j m, {p | canonicalSubperiodPairCellCode b j hm p = c} ∩
        (g c) ⁻¹' S := by
    ext p
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hp
      exact ⟨canonicalSubperiodPairCellCode b j hm p, rfl, hp⟩
    · rintro ⟨c, hc, hp⟩
      subst c
      exact hp
  rw [he]
  exact MeasurableSet.iUnion fun c ↦ (measurableSet_canonicalSubperiodPairCellCode_eq b j hm c).inter (hMeas c hS)

private theorem pairCell_restrict_sum_eq {m : ℕ} (hm : 0 < m) (j : CanonicalSubperiodPairStratum b)
    (μ : Measure (CanonicalSubperiodPairFibre b j)) :
    (∑ c : CanonicalSubperiodPairCellCode b j m, μ.restrict {p | canonicalSubperiodPairCellCode b j hm p = c}) =
      μ := by
  let E (c : CanonicalSubperiodPairCellCode b j m) := {p | canonicalSubperiodPairCellCode b j hm p = c}
  have hDisj : Pairwise (fun a a' ↦ Disjoint (E a) (E a')) := by
    intro a a' hn
    exact disjoint_left.mpr fun _ hp hq ↦ hn (hp.symm.trans hq)
  have hCover : (⋃ c, E c) = univ := by
    ext p
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨_, rfl⟩
  rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hDisj
    (fun c ↦ measurableSet_canonicalSubperiodPairCellCode_eq b j hm c), hCover, Measure.restrict_univ]

variable (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "ν[" q "]" => canonicalSubperiodSelectedLaw b v T l hr radius regularity clearance
  anchorCap visitorCap baseline fill q
local notation "mass" => canonicalSubperiodPairFibreWeight b v T
local notation "fibre[" q "]" => canonicalSubperiodPairFibreMeasure b v l hr radius regularity clearance
  anchorCap visitorCap baseline fill q
local notation "pairLaw[" q "]" => canonicalSubperiodPairedLaw b v T l hr radius regularity clearance
  anchorCap visitorCap baseline fill q

set_option maxHeartbeats 1600000 in
/-- The summed native hit error over the weighted cell restrictions is
exactly the hit error on the normalized original path coupling. -/
theorem sum_integral_abs_canonicalSubperiodPairCellHitCount_eq_path
    (hl : 0 < l) (q : ℝ) {m : ℕ} (hm : 0 < m) (site : Child m)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) {denom : ℝ} (hDenom : 0 < denom) (target : ℝ)
    (P : Measure Paths) [IsProbabilityMeasure P]
    (hSelected : MeasurePreserving (canonicalSubperiodPathSelectionSelected b) P ν[q]) :
    (∑ k : CanonicalSubperiodTerminalCellIndex b m,
      ∫ p, |canonicalSubperiodPairCellHitCount b k.1 hm k.2 site A
        (canonicalSubperiodPairCellSplit b k.1 k.2 p) / denom - target|
        ∂(mass k.1 • (fibre[q] k.1).restrict {p | canonicalSubperiodPairCellCode b k.1 hm p = k.2})) =
      ∫ p, |canonicalSubperiodPathCellHitCount b hm site A p / denom - target| ∂P := by
  let F (p : Paired) := |pairedHitCount b hm site A p / denom - target|
  have hF : Measurable F := (((measurable_pairedHitCount b hm site hA).div_const _).sub_const _).abs
  have hPairs : MeasurePreserving pairs P pairLaw[q] :=
    (measurePreserving_canonicalSubperiodSelectedPairs b v T l hr radius regularity clearance
      anchorCap visitorCap baseline fill hl q).comp hSelected
  let _ : IsProbabilityMeasure pairLaw[q] := hPairs.map_eq ▸
    (Measure.isProbabilityMeasure_map_iff hPairs.measurable.aemeasurable).mpr inferInstance
  let M : ℝ := ∑ j : CanonicalSubperiodPairStratum b, (Fintype.card (CanonicalSubperiodPairAnchor b j) : ℝ)
  have hFI : Integrable F pairLaw[q] := by
    apply Integrable.of_bound hF.aestronglyMeasurable (M / denom + |target|)
    filter_upwards with p
    let c := canonicalSubperiodPairCellCode b p.1 hm p.2
    obtain ⟨h₀, h₁⟩ := canonicalSubperiodPairCellHitCount_mem_Icc b p.1 hm c site A
      (canonicalSubperiodPairCellSplit b p.1 c p.2)
    have hCount : (c.1.card : ℝ) ≤ M := by
      refine (Nat.cast_le.mpr (Finset.card_le_univ c.1)).trans ?_
      exact Finset.single_le_sum
        (f := fun j : CanonicalSubperiodPairStratum b ↦ (Fintype.card (CanonicalSubperiodPairAnchor b j) : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ p.1)
    change 0 ≤ pairedHitCount b hm site A p at h₀
    change ‖|pairedHitCount b hm site A p / denom - target|‖ ≤ _
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_of_nonneg (div_nonneg h₀ hDenom.le)]
    exact div_le_div_of_nonneg_right (h₁.trans hCount) hDenom.le
  have hI (j : CanonicalSubperiodPairStratum b) :
      Integrable F (mass j • (fibre[q] j).map (Sigma.mk j)) :=
    integrable_finsetSum_measure.mp hFI j (Finset.mem_univ _)
  have hMap (j : CanonicalSubperiodPairStratum b) : (mass j • fibre[q] j).map (Sigma.mk j) =
      mass j • (fibre[q] j).map (Sigma.mk j) :=
    Measure.map_smul _ (measurableEmbedding_deletionSigmaMk j).measurable.aemeasurable
  have hR (j : CanonicalSubperiodPairStratum b) :
      Integrable (fun p ↦ F ⟨j, p⟩) (mass j • fibre[q] j) := by
    have hm := (measurableEmbedding_deletionSigmaMk (E := CanonicalSubperiodPairFibre b) j).measurable
    exact (integrable_map_measure hF.aestronglyMeasurable hm.aemeasurable).mp (hMap j ▸ hI j)
  have hSummand (j : CanonicalSubperiodPairStratum b) (c : CanonicalSubperiodPairCellCode b j m) :
      (∫ p, F ⟨j, p⟩ ∂mass j • (fibre[q] j).restrict {p | canonicalSubperiodPairCellCode b j hm p = c}) =
        ∫ p, |canonicalSubperiodPairCellHitCount b j hm c site A (canonicalSubperiodPairCellSplit b j c p) /
          denom - target| ∂mass j • (fibre[q] j).restrict {p | canonicalSubperiodPairCellCode b j hm p = c} := by
    let C := {p : CanonicalSubperiodPairFibre b j | canonicalSubperiodPairCellCode b j hm p = c}
    have hC := measurableSet_canonicalSubperiodPairCellCode_eq b j hm c
    apply integral_congr_ae
    have hAE : ∀ᵐ p ∂mass j • (fibre[q] j).restrict C, p ∈ C :=
      Measure.ae_smul_measure (ae_restrict_mem hC) _
    filter_upwards [hAE] with p hp
    have he : canonicalSubperiodPairCellCode b j hm p = c := hp
    exact congrArg (fun d : CanonicalSubperiodPairCellCode b j m ↦
      |canonicalSubperiodPairCellHitCount b j hm d site A (canonicalSubperiodPairCellSplit b j d p) /
        denom - target|) he
  have hTotal :
      ∫ p, F p ∂pairLaw[q] = ∑ j : CanonicalSubperiodPairStratum b,
        ∫ p, F ⟨j, p⟩ ∂mass j • fibre[q] j := by
    unfold canonicalSubperiodPairedLaw deletionSigmaEnvironment
    rw [integral_finsetSum_measure (fun j _ ↦ hI j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hMap j, integral_map (measurableEmbedding_deletionSigmaMk j).measurable.aemeasurable
      hF.aestronglyMeasurable]
  have hRefine (j : CanonicalSubperiodPairStratum b) :
      (∫ p, F ⟨j, p⟩ ∂mass j • fibre[q] j) =
        ∑ c : CanonicalSubperiodPairCellCode b j m,
          ∫ p, F ⟨j, p⟩ ∂mass j • (fibre[q] j).restrict {p | canonicalSubperiodPairCellCode b j hm p = c} := by
    have hEq : (∑ c : CanonicalSubperiodPairCellCode b j m,
        mass j • (fibre[q] j).restrict {p | canonicalSubperiodPairCellCode b j hm p = c}) = mass j • fibre[q] j := by
      rw [← Finset.smul_sum, pairCell_restrict_sum_eq]
    rw [← hEq, integral_finsetSum_measure (integrable_finsetSum_measure.mp (hEq.symm ▸ hR j))]
  have hRead := integral_map (μ := P) hPairs.measurable.aemeasurable hF.aestronglyMeasurable
  rw [hPairs.map_eq, hTotal] at hRead
  simp_rw [hRefine, hSummand] at hRead
  rw [Fintype.sum_sigma]
  exact hRead


set_option maxHeartbeats 1300000 in
/-- The sum of the exterior home populations is the expectation of
the corresponding original compact free marks, with all positions
admitted as hits. -/
theorem sum_integral_canonicalSubperiodTerminalHomeCount_eq_path
    (hl : 0 < l) (q : ℝ) {m : ℕ} (hm : 0 < m) (site : Child m)
    (P : Measure Paths) [IsProbabilityMeasure P]
    (hSelected : MeasurePreserving (canonicalSubperiodPathSelectionSelected b) P ν[q]) :
    (∑ k : CanonicalSubperiodTerminalCellIndex b m,
      ∫ e, ∑ a : k.2.1,
        if torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b k.1 e.1 a.val 0) = site
          then (1 : ℝ) else 0
        ∂mass k.1 • canonicalSubperiodTerminalCellMarginal v l hr radius regularity clearance
          anchorCap visitorCap baseline fill q hm k) =
      ∫ p, ((canonicalSubperiodPathHitLabels b hm site univ p).card : ℝ) ∂P := by
  have hMoment := sum_integral_abs_canonicalSubperiodPairCellHitCount_eq_path b v T l hr radius regularity
    clearance anchorCap visitorCap baseline fill hl q hm site (A := univ) MeasurableSet.univ
    (denom := 1) one_pos 0 P hSelected
  have hAbs (n : ℕ) : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
  simp only [div_one, sub_zero, canonicalSubperiodPathCellHitCount_eq_card, hAbs] at hMoment
  rw [← hMoment]
  apply Finset.sum_congr rfl
  intro k _
  let M := (fibre[q] k.1).restrict {p | canonicalSubperiodPairCellCode b k.1 hm p = k.2}
  let f (e : CanonicalSubperiodPairCellFibre b k.1 k.2) := ∑ a : k.2.1,
    if torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b k.1 e.1 a.val 0) = site
      then (1 : ℝ) else 0
  let read := canonicalSubperiodPairCellRead b k.1 k.2
  have hRead := measurable_canonicalSubperiodPairCellRead b k.1 k.2
  have hf : Measurable f := by
    have h := (measurable_canonicalSubperiodPairCellHitCount b k.1 hm k.2 site MeasurableSet.univ).comp
      (measurable_id.prodMk (measurable_const (a := (0 : k.2.1 → Torus b.side))))
    change Measurable (fun e ↦ canonicalSubperiodPairCellHitCount b k.1 hm k.2 site univ (e, 0)) at h
    simpa only [f, canonicalSubperiodPairCellHitCount, mem_univ, and_true] using h
  change (∫ e, f e ∂mass k.1 • M.map read) = _
  rw [← Measure.map_smul _ hRead.aemeasurable, integral_map hRead.aemeasurable hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with p
  have hn := (canonicalSubperiodPairCellHitCount_mem_Icc b k.1 hm k.2 site univ
    (canonicalSubperiodPairCellSplit b k.1 k.2 p)).1
  rw [abs_of_nonneg hn]
  simp only [f, canonicalSubperiodPairCellHitCount, mem_univ, and_true]
  rfl

end
end BoseEinstein
