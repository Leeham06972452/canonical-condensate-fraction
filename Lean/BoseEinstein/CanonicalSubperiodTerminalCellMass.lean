import BoseEinstein.CanonicalSubperiodTerminalCellIntensity

/-! # The canonical unary mass is the mean of the observed terminal intensity -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable (b : Box) (j : CanonicalSubperiodPairStratum b)
  (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "F" => Subtype.val (Sigma.fst (Sigma.fst j))
local notation "s" => Sigma.snd (Sigma.fst j)
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "τ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd j))
local notation "σ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd (Sigma.snd j)))
local notation "π" => Sigma.snd (Sigma.snd (Sigma.snd j))
local notation "Paired" => CanonicalSubperiodPairFibre b j
local notation "Pos" => Torus b.side
local notation "Names" => (CanonicalFreeMarks D ≃ CanonicalSubperiodPairAnchor b j)
local notation "initial" => canonicalRepresentativeFreeAnchors D τ

local instance terminalCellMassMeasurableEquiv {A B : Type} : MeasurableSpace (A ≃ B) := ⊤
local instance terminalCellMassMeasurableEquivSingletons {A B : Type} : MeasurableSingletonClass (A ≃ B) :=
  ⟨fun _ ↦ trivial⟩

set_option maxHeartbeats 1200000 in
theorem canonicalSubperiodPairTerminalCellOrbitMeasure_univ (hl : 0 < l) (q : ℝ) {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) (site : Child m) {denom : ℝ} (hD : 0 ≤ denom)
    (Q : Set Pos) :
    canonicalSubperiodPairTerminalCellOrbitMeasure b j v l hr radius regularity clearance anchorCap
      visitorCap baseline fill q hm c site denom Q univ =
    ∫⁻ e, ENNReal.ofReal (canonicalSubperiodTerminalCellIntensity v hr radius regularity clearance
      anchorCap visitorCap baseline fill hm ⟨j, c⟩ site denom Q e) ∂
      canonicalSubperiodTerminalCellMarginal v l hr radius regularity clearance anchorCap visitorCap
        baseline fill q hm ⟨j, c⟩ := by
  let A : Set Paired := {p | canonicalSubperiodPairCellCode b j hm p = c}
  let ν := (canonicalSubperiodPairFibreMeasure b v l hr radius regularity clearance anchorCap
    visitorCap baseline fill q j).restrict A
  let read := canonicalSubperiodPairCellRead b j c
  let nameLaw := (Fintype.card Names : ℝ≥0∞)⁻¹ • (Measure.count : Measure Names)
  let erase (a : c.1) (p : Names × Paired) := canonicalSubperiodPairNamedErase b F s τ σ π p.1 a.val p.2
  let f (a : c.1) := canonicalSubperiodPairCellEndpointWeight b j v hr radius regularity clearance
    anchorCap visitorCap baseline fill hm c a site denom Q
  have hf (a : c.1) : Measurable (f a) := measurable_canonicalSubperiodPairCellEndpointWeight b j v hr
    radius regularity clearance anchorCap visitorCap baseline fill hm c a site denom Q
  have hf₀ (a : c.1) (e : CanonicalSubperiodPairCellFibre b j c) : 0 ≤ f a e :=
    canonicalSubperiodPairCellEndpointWeight_nonneg b j v hr radius regularity clearance anchorCap
      visitorCap baseline fill hm c a site hD Q e
  have hRead : Measurable read := measurable_canonicalSubperiodPairCellRead b j c
  have hErase (a : c.1) : Measurable (erase a) := measurable_from_prod_countable_right fun n ↦
    measurable_canonicalSubperiodPairNamedErase b F s τ σ π n a.val
  have : IsFiniteMeasure (subperiodMarkExteriorPrior b l) := subperiodMarkExteriorPrior_isFinite b hl
  have : SFinite ν := by
    unfold ν canonicalSubperiodPairFibreMeasure canonicalSubperiodFixedPairEndpointLaw
      canonicalSubperiodClosedSelectionSummand canonicalSubperiodFrozenMarkPrior
    infer_instance
  have hNames : nameLaw univ = 1 := by
    have : Nonempty Names := ⟨initial⟩
    rw [show nameLaw = _ from rfl, Measure.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  let weight (a : c.1) := canonicalSubperiodPairTerminalUnaryWeight b F s τ σ v hr radius regularity
    clearance anchorCap visitorCap baseline fill π initial a.val site (torusMeshWidth b.side m) denom Q
  have hWeight (a : c.1) : weight a =ᵐ[ν] fun p ↦ ENNReal.ofReal (f a (read p)) := by
    filter_upwards [ae_restrict_mem (μ := canonicalSubperiodPairFibreMeasure b v l hr radius regularity
      clearance anchorCap visitorCap baseline fill q j) (measurableSet_canonicalSubperiodPairCellCode_eq b j hm c)]
      with p hp
    exact canonicalSubperiodPairTerminalUnaryWeight_eq_cellEndpointWeight b j v hr radius regularity
      clearance anchorCap visitorCap baseline fill hm c a p hp site denom Q
  change (∑ a : c.1, (nameLaw.prod (ν.withDensity (weight a))).map (erase a)) univ =
    ∫⁻ e, ENNReal.ofReal (∑ a : c.1, f a e) ∂ν.map read
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hf₀ a _)]
  rw [Measure.finsetSum_apply, lintegral_finsetSum _ (fun a _ ↦ (hf a).ennreal_ofReal)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Measure.map_apply (hErase a) MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
    Measure.prod_prod, hNames,
    one_mul, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_map (hf a).ennreal_ofReal hRead]
  exact lintegral_congr_ae (hWeight a)

omit j in
/-- The averaging intensity has exactly the physical canonical unary mass. -/
theorem canonicalSubperiodTerminalUnaryRemainderMeasure_univ_eq_lintegral_intensity
    (hl : 0 < l) (T : Temperature) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {m : ℕ} (hm : 0 < m) (site : Child m) {α : ℝ} (hα : 0 < α)
    (Q : Set Pos) (hQ : 0 < (volume : Measure Pos).real Q) :
    canonicalSubperiodTerminalUnaryRemainderMeasure v l hr radius regularity clearance anchorCap
      visitorCap baseline fill T (subperiodTerminalSiteRetention site) q (torusMeshWidth b.side m) α Q univ =
    ∫⁻ e, ENNReal.ofReal (canonicalSubperiodTerminalIntensity v hr radius regularity clearance anchorCap
      visitorCap baseline fill hm site (α * (volume : Measure Pos).real Q) Q e) ∂
      canonicalSubperiodTerminalCellEnvironment b v l hr radius regularity clearance anchorCap
        visitorCap baseline fill T q hm := by
  let denom := α * (volume : Measure Pos).real Q
  rw [canonicalSubperiodTerminalUnaryRemainderMeasure_eq_cellOrbitSum b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl T hq hq₁ hm site hα Q hQ,
    canonicalSubperiodTerminalCellEnvironment_eq_sigma, Measure.finsetSum_apply]
  rw [lintegral_deletionSigmaEnvironment _ _
    (measurable_canonicalSubperiodTerminalIntensity v hr radius regularity clearance anchorCap
      visitorCap baseline fill hm site denom Q).ennreal_ofReal]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Measure.smul_apply, smul_eq_mul, canonicalSubperiodPairTerminalCellOrbitMeasure_univ b k.1 v l hr
    radius regularity clearance anchorCap visitorCap baseline fill hl q hm k.2 site (mul_nonneg hα.le hQ.le) Q]
  rfl

omit j in
theorem canonicalSubperiodTerminalUnaryRemainderMeasure_real_univ_eq_integral_intensity
    (hl : 0 < l) (T : Temperature) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {m : ℕ} (hm : 0 < m) (site : Child m) {α : ℝ} (hα : 0 < α)
    (Q : Set Pos) (hQ : 0 < (volume : Measure Pos).real Q)
    (hν : IsFiniteMeasure (canonicalSubperiodTerminalCellEnvironment b v l hr radius regularity clearance
      anchorCap visitorCap baseline fill T q hm)) :
    (canonicalSubperiodTerminalUnaryRemainderMeasure v l hr radius regularity clearance anchorCap
      visitorCap baseline fill T (subperiodTerminalSiteRetention site) q (torusMeshWidth b.side m) α Q).real univ =
    ∫ e, canonicalSubperiodTerminalIntensity v hr radius regularity clearance anchorCap visitorCap baseline
      fill hm site (α * (volume : Measure Pos).real Q) Q e ∂
      canonicalSubperiodTerminalCellEnvironment b v l hr radius regularity clearance anchorCap
        visitorCap baseline fill T q hm := by
  let ν := canonicalSubperiodTerminalCellEnvironment b v l hr radius regularity clearance anchorCap
    visitorCap baseline fill T q hm
  let f := canonicalSubperiodTerminalIntensity v hr radius regularity clearance anchorCap visitorCap baseline
    fill hm site (α * (volume : Measure Pos).real Q) Q
  have hD := mul_pos hα hQ
  have hf : Integrable f ν := integrable_canonicalSubperiodTerminalIntensity v hr radius regularity
    clearance anchorCap visitorCap baseline fill hm site hD Q ν
  have h₀ : ∀ e, 0 ≤ f e := fun e ↦ (canonicalSubperiodTerminalIntensity_mem_Icc v hr radius regularity
    clearance anchorCap visitorCap baseline fill hm site hD Q e).1
  rw [measureReal_def, canonicalSubperiodTerminalUnaryRemainderMeasure_univ_eq_lintegral_intensity b v l hr
    radius regularity clearance anchorCap visitorCap baseline fill hl T hq hq₁ hm site hα Q hQ]
  change (∫⁻ e, ENNReal.ofReal (f e) ∂ν).toReal = ∫ e, f e ∂ν
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall h₀),
    ENNReal.toReal_ofReal (integral_nonneg h₀)]

end
end BoseEinstein
