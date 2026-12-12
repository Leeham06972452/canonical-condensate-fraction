import BoseEinstein.CanonicalSubperiodTerminalHitIntensity

/-! # The joint hit-count estimate on the canonical measured exterior -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped Classical ENNReal

open private nativePairSource_sFinite from BoseEinstein.CanonicalSubperiodTerminalNativeSampler

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Pos" => Torus b.side
local notation "K[" m "]" => CanonicalSubperiodTerminalCellIndex b m
local notation "ν" => canonicalSubperiodTerminalCellEnvironment b v l hr radius regularity clearance
  anchorCap visitorCap baseline fill T
local notation "marginal" => canonicalSubperiodTerminalCellMarginal v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "w" => canonicalSubperiodPairFibreWeight b v T
local notation "intensity" => canonicalSubperiodTerminalIntensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "raw[" k "]" => canonicalSubperiodPairCellEndpointUnary b (Sigma.fst k) v hr radius regularity clearance
  anchorCap visitorCap baseline fill (Sigma.snd k)

set_option maxHeartbeats 1350000 in
/-- Summing the exact physical cell laws proves the terminal intensity error
estimate using observed hits of the selected closed paths. -/
theorem integral_abs_canonicalSubperiodTerminalIntensity_sub_le
    (hl : 0 < l) (hSide : r ≤ b.side.val ^ 2) (q : ℝ) {m : ℕ} (hm : 0 < m)
    [IsFiniteMeasure (ν q hm)] (site : Child m)
    {Q : Set Pos} (hQ : MeasurableSet Q) {denom : ℝ} (hD : 0 < denom) (target : ℝ) {ε : ℝ} :
    let R (k : K[m]) := (w k.1) • marginal q hm k
    let split (k : K[m]) := canonicalSubperiodPairCellSplit b k.1 k.2
    let P (k : K[m]) := (w k.1) •
      (canonicalSubperiodPairFibreMeasure b v l hr radius regularity clearance anchorCap visitorCap
        baseline fill q k.1).restrict {p | canonicalSubperiodPairCellCode b k.1 hm p = k.2}
    let Γ (k : K[m]) := canonicalSubperiodTerminalGibbsKernel b k.1 v l hr radius regularity clearance
      anchorCap visitorCap baseline fill hl hSide q hm k.2
    (∀ k, ∀ᵐ e ∂(R k), ∀ a : k.2.1,
      torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b k.1 e.1 a.val 0) = site →
      |(∫ x in Q, deletionNormalizedDensity volume (raw[k] e a) x) - (Γ k e).real {u | u a ∈ Q}| ≤ ε) →
    (∫ e, |intensity hm site denom Q e - target| ∂(ν q hm)) ≤
      (∑ k, ∫ p, |canonicalSubperiodPairCellHitCount b k.1 hm k.2 site Q (split k p) / denom - target| ∂(P k)) +
      (ε / denom) * ∑ k, ∫ e, ∑ a : k.2.1,
        if torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b k.1 e.1 a.val 0) = site
          then (1 : ℝ) else 0 ∂(R k) := by
  intro R split P Γ hReplace
  have hEnv : ν q hm = deletionSigmaEnvironment (fun _ : K[m] ↦ 1) R := by
    rw [canonicalSubperiodTerminalCellEnvironment_eq_sigma v l hr radius regularity clearance anchorCap visitorCap
      baseline fill T q hm]
    simp only [deletionSigmaEnvironment, R, one_smul]
    exact Finset.sum_congr rfl fun k _ ↦
      (Measure.map_smul (w k.1) (measurableEmbedding_deletionSigmaMk k).measurable.aemeasurable).symm
  have hFin (k : K[m]) : IsFiniteMeasure (R k) := by
    have hMass : (ν q hm) univ = ∑ k, R k univ := by
      rw [hEnv, deletionSigmaEnvironment_univ]
      simp only [one_mul]
    exact ⟨(Finset.single_le_sum (f := fun k ↦ R k univ) (fun _ _ ↦ zero_le) (Finset.mem_univ k)).trans_lt
      (hMass ▸ measure_lt_top (ν q hm) univ)⟩
  have hJoint (k : K[m]) : (P k).map (split k) = R k ⊗ₘ Γ k := by
    have : SFinite (canonicalSubperiodPairFibreMeasure b v l hr radius regularity clearance anchorCap visitorCap
      baseline fill q k.1) := nativePairSource_sFinite b k.1 v l hr radius regularity clearance anchorCap visitorCap
        baseline fill hl q
    have : SFinite (marginal q hm k) := by
      unfold canonicalSubperiodTerminalCellMarginal deletionRefinedFibreMeasure
      infer_instance
    have : IsMarkovKernel (Γ k) := isMarkovKernel_canonicalSubperiodTerminalGibbsKernel b k.1 v l hr
      radius regularity clearance anchorCap visitorCap baseline fill hl hSide q hm k.2
    unfold P R
    rw [Measure.map_smul (w k.1) (split k).measurable.aemeasurable, Measure.compProd_smul_left]
    congr 1
    exact canonicalSubperiodTerminalGibbsKernel_compProd b k.1 v l hr radius regularity clearance
      anchorCap visitorCap baseline fill hl hSide q hm k.2
  let dev (e : CanonicalSubperiodTerminalExterior b m) := |intensity hm site denom Q e - target|
  have hDev : Measurable dev := ((measurable_canonicalSubperiodTerminalIntensity v hr radius regularity clearance
    anchorCap visitorCap baseline fill hm site denom Q).sub_const _).abs
  have hDevI (k : K[m]) : Integrable (fun e ↦ dev ⟨k, e⟩) (R k) := by
    let := hFin k
    apply Integrable.of_bound (hDev.comp (measurableEmbedding_deletionSigmaMk k).measurable).aestronglyMeasurable
      (b.particles / denom + |target|)
    filter_upwards with e
    have h := canonicalSubperiodTerminalIntensity_mem_Icc v hr radius regularity clearance anchorCap visitorCap
      baseline fill hm site hD Q ⟨k, e⟩
    change ‖|intensity hm site denom Q ⟨k, e⟩ - target|‖ ≤ _
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (abs_sub _ _).trans (add_le_add_left ((abs_of_nonneg h.1).trans_le h.2) _)
  change (∫ e, dev e ∂(ν q hm)) ≤ _
  rw [hEnv, integral_deletionSigmaEnvironment _ _ hDev (fun _ ↦ ENNReal.one_ne_top) hDevI]
  simp only [ENNReal.toReal_one, one_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let := hFin k
  let := isMarkovKernel_canonicalSubperiodTerminalGibbsKernel b k.1 v l hr
    radius regularity clearance anchorCap visitorCap baseline fill hl hSide q hm k.2
  let f (p : _ × (k.2.1 → Pos)) :=
    |canonicalSubperiodPairCellHitCount b k.1 hm k.2 site Q p / denom - target|
  have hf : Measurable f := (((measurable_canonicalSubperiodPairCellHitCount b k.1 hm k.2 site hQ).div_const _).sub_const _).abs
  have hChange : (∫ p, f p ∂(R k ⊗ₘ Γ k)) = ∫ p, f (split k p) ∂(P k) := by
    rw [← hJoint k]
    exact integral_map (split k).measurable.aemeasurable hf.aestronglyMeasurable
  have h := integral_abs_canonicalSubperiodTerminalCellIntensity_sub_le b k.1 v hr radius regularity
    clearance anchorCap visitorCap baseline fill hm k.2 site hQ hD target (R k) (Γ k) (hReplace k)
  change _ ≤ (∫ p, f (split k p) ∂(P k)) + _
  rw [← hChange]
  exact h

end
end BoseEinstein
