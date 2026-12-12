import BoseEinstein.CartesianFockExponential
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Read a fixed particle sector from the exponential-vector identity -/

namespace BoseEinstein

open Filter Function Set Topology
open scoped ENNReal InnerProductSpace NNReal Topology
open private coe_cartesianSymmetricNumberProjection from BoseEinstein.CanonicalTerminalModalFock

noncomputable section

variable (Q : Set (Fin 3 → ℝ))

theorem cartesianSymmetricNumberProjection_val (n : ℕ) (v : cartesianSymmetricFock Q) :
    (cartesianSymmetricNumberProjection Q n v).val = lp.single 2 n (v.val n) :=
  coe_cartesianSymmetricNumberProjection Q n v

theorem norm_cartesianSymmetricNumberProjection_apply_le (n : ℕ) (v : cartesianSymmetricFock Q) :
    ‖cartesianSymmetricNumberProjection Q n v‖ ≤ ‖v‖ := by
  change ‖(cartesianSymmetricNumberProjection Q n v).val‖ ≤ ‖v.val‖
  rw [cartesianSymmetricNumberProjection_val, lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞))]
  exact lp.norm_apply_le_norm (by norm_num) v.val n

theorem hasSum_cartesianSymmetricNumberProjection (v : cartesianSymmetricFock Q) :
    HasSum (fun n ↦ cartesianSymmetricNumberProjection Q n v) v := by
  apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
  have hSum := lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num) v.val
  unfold HasSum at hSum
  convert hSum using 1
  funext s
  change (↑(∑ n ∈ s, cartesianSymmetricNumberProjection Q n v) : CartesianCutFock Q) = _
  rw [Submodule.coe_sum]
  simp only [cartesianSymmetricNumberProjection_val]

theorem cartesianSymmetricNumberProjection_exponential_smul (n : ℕ) (z : ℂ)
    (v : CartesianCutOrbital Q) :
    cartesianSymmetricNumberProjection Q n (cartesianFockExponential Q (z • v)) =
      z ^ n • cartesianSymmetricNumberProjection Q n (cartesianFockExponential Q v) := by
  apply Subtype.ext
  change (cartesianSymmetricNumberProjection Q n (cartesianFockExponential Q (z • v))).val =
    z ^ n • (cartesianSymmetricNumberProjection Q n (cartesianFockExponential Q v)).val
  rw [cartesianSymmetricNumberProjection_val, cartesianSymmetricNumberProjection_val,
    cartesianFockExponential_sector_smul, lp.single_smul]

set_option maxHeartbeats 800000 in
/-- A homogeneous exponential-vector coefficient comes precisely from the
matching physical particle-number sector. -/
theorem cartesianExponentialSector_readout_of_monomial
    (v : CartesianCutOrbital Q) (U : cartesianSymmetricFock Q →L[ℂ] ℂ)
    (m : ℕ) (b : ℂ)
    (h : ∀ z : ℂ, U (cartesianFockExponential Q (z • v)) = z ^ m * b) (n : ℕ) :
    U (cartesianSymmetricNumberProjection Q n (cartesianFockExponential Q v)) =
      if n = m then b else 0 := by
  let c (k : ℕ) := U (cartesianSymmetricNumberProjection Q k (cartesianFockExponential Q v))
  let d (k : ℕ) := if k = m then b else 0
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k ↦ c k - d k)
  have hC (z : ℂ) (k : ℕ) :
      U (cartesianSymmetricNumberProjection Q k (cartesianFockExponential Q (z • v))) = z ^ k * c k := by
    rw [cartesianSymmetricNumberProjection_exponential_smul, map_smul, smul_eq_mul]
  have hWeight (r : ℝ≥0) : Summable (fun k : ℕ ↦ ‖c k‖ * (r : ℝ) ^ k) := by
    let w := cartesianFockExponential Q (((2 * (r : ℝ) : ℝ) : ℂ) • v)
    have hBound (k : ℕ) : ‖c k‖ * (r : ℝ) ^ k ≤ (‖U‖ * ‖w‖) * (1 / 2 : ℝ) ^ k := by
      have hU := (U.le_opNorm (cartesianSymmetricNumberProjection Q k w)).trans
        (mul_le_mul_of_nonneg_left (norm_cartesianSymmetricNumberProjection_apply_le Q k w) (norm_nonneg U))
      change ‖U (cartesianSymmetricNumberProjection Q k
        (cartesianFockExponential Q (((2 * (r : ℝ) : ℝ) : ℂ) • v)))‖ ≤ _ at hU
      have hr : 0 ≤ 2 * (r : ℝ) := mul_nonneg (by norm_num) r.coe_nonneg
      rw [hC, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr] at hU
      have hSmall := mul_le_mul_of_nonneg_right hU
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k)
      calc
        _ = (2 * (r : ℝ)) ^ k * ‖c k‖ * (1 / 2 : ℝ) ^ k := by
          rw [mul_right_comm ((2 * (r : ℝ)) ^ k), ← mul_pow,
            show (2 * (r : ℝ)) * (1 / 2) = (r : ℝ) by ring, mul_comm]
        _ ≤ _ := hSmall
    exact (((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (‖U‖ * ‖w‖)).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _)) hBound)
  have hRadius : p.radius = ⊤ := by
    apply p.radius_eq_top_of_summable_norm
    intro r
    have hd (k : ℕ) : ‖d k‖ * (r : ℝ) ^ k =
        if k = m then ‖b‖ * (r : ℝ) ^ m else 0 := by
      by_cases hk : k = m <;> simp [d, hk]
    have hD : Summable (fun k : ℕ ↦ ‖d k‖ * (r : ℝ) ^ k) := by
      simp_rw [hd]
      exact (hasSum_ite_eq m (‖b‖ * (r : ℝ) ^ m)).summable
    refine ((hWeight r).add hD).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    rw [show p = FormalMultilinearSeries.ofScalars ℂ (fun k ↦ c k - d k) from rfl,
      FormalMultilinearSeries.ofScalars_norm]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg r.coe_nonneg _)
  have hSeries : HasFPowerSeriesOnBall (fun _ : ℂ ↦ (0 : ℂ)) p 0 ⊤ := by
    refine ⟨hRadius.ge, by simp, fun {z} _ ↦ ?_⟩
    have hG := U.hasSum (hasSum_cartesianSymmetricNumberProjection Q (cartesianFockExponential Q (z • v)))
    simp only [hC, h] at hG
    have hd (k : ℕ) : z ^ k * d k = if k = m then z ^ m * b else 0 := by
      by_cases hk : k = m <;> simp [d, hk]
    have hD : HasSum (fun k : ℕ ↦ z ^ k * d k) (z ^ m * b) := by
      simp_rw [hd]
      exact hasSum_ite_eq m _
    have hDiff := hG.sub hD
    rw [sub_self] at hDiff
    refine hDiff.congr_fun fun k ↦ ?_
    change p k (fun _ ↦ z) = z ^ k * c k - z ^ k * d k
    rw [show p = FormalMultilinearSeries.ofScalars ℂ (fun k ↦ c k - d k) from rfl,
      FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    ring
  have hZero : p = 0 :=
    hSeries.hasFPowerSeriesAt.eq_zero_of_eventually (Eventually.of_forall fun _ ↦ rfl)
  have hN := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q n (fun _ ↦ 1)) hZero
  have hSub : c n - d n = 0 := by
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
      FormalMultilinearSeries.zero_apply, zero_apply] using hN
  exact sub_eq_zero.mp hSub

end
end BoseEinstein
