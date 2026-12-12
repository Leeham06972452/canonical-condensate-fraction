import BoseEinstein.StaticProbePathOperator
import BoseEinstein.VacancyHeatJensen
import BoseEinstein.SampledPathPairing

/-! The infinitesimal diagonal of the hard-sphere probe semigroup. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

noncomputable section

private theorem tendsto_repulsiveExpSlope (E : ℝ) :
    Tendsto (fun t : ℝ ↦ (Real.exp (-t * E) - 1) / t) (𝓝[>] 0) (𝓝 (-E)) := by
  have h := (Real.hasDerivAt_exp ((-id) (0 : ℝ) * E)).comp 0 ((hasDerivAt_id 0).neg.mul_const E)
  have h' : HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-t * E)) (-E) (Ioi 0) 0 := by
    simpa only [Function.comp_def, Pi.neg_apply, id_eq, neg_zero, zero_mul, Real.exp_zero, one_mul, neg_mul]
      using h.hasDerivWithinAt (s := Ioi 0)
  rw [hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 by simp)] at h'
  refine h'.congr (fun t ↦ ?_)
  simp only [slope_def_module, sub_zero, neg_zero, zero_mul, Real.exp_zero, smul_eq_mul, div_eq_inv_mul]

private theorem abs_repulsiveExpSlope_le {E t : ℝ} (hE : 0 ≤ E) (ht : 0 < t) :
    |(Real.exp (-t * E) - 1) / t| ≤ E := by
  rw [abs_div, abs_of_pos ht, abs_of_nonpos (sub_nonpos.mpr
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hE))),
    div_le_iff₀ ht]
  linarith only [Real.add_one_le_exp (-t * E)]

/-- The unperturbed hard-sphere diagonal is right differentiable for every
physical form state and reads off its quadratic kinetic energy. -/
theorem tendsto_hardSphereLabelledHeat_formSlope (b : Box) (a : {a : ℝ // 0 < a})
    (u : hilbertFormDomain b (.hardSphere a)) :
    let f := (formEmbedding b (.hardSphere a) u).val
    Tendsto (fun t : ℝ ↦
      if ht : 0 < t then ((⟪f, labelledHeat b (.hardSphere a) t ht f⟫_ℂ).re - ‖f‖ ^ 2) / t else 0)
      (𝓝[>] 0) (𝓝 (-quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b u.val))) := by
  intro f
  let x := hardSphereFormEmbedding b a u
  let B := hardSphereEigenbasis b a
  let E := hardSphereEigenenergy b a
  let P (i : HardSphereEigenIndex b a) := ‖B.repr x i‖ ^ 2
  let Q := quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b u.val)
  have hE : HasSum (fun i ↦ E i * P i) Q := hardSphereEigenbasis_energy_hasSum b a u
  have hP : HasSum P (‖f‖ ^ 2) := by
    change HasSum P (‖x‖ ^ 2)
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr x)
    simpa only [P, ENNReal.toReal_ofNat, Real.rpow_two, B.repr.norm_map] using h
  have hLimit := tendsto_tsum_of_dominated_convergence hE.summable
    (fun i ↦ (tendsto_repulsiveExpSlope (E i)).mul_const (P i))
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, ‖((Real.exp (-t * E i) - 1) / t) * P i‖ ≤ E i * P i by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht i
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (abs_repulsiveExpSlope_le (hardSphereEigenenergy_nonneg b a i) ht)
        (sq_nonneg _))
  have hLimit' : Tendsto (fun t : ℝ ↦ ∑' i, ((Real.exp (-t * E i) - 1) / t) * P i)
      (𝓝[>] 0) (𝓝 (-Q)) := by
    have heq : (∑' i, -E i * P i) = -Q := by
      simp only [neg_mul, tsum_neg, hE.tsum_eq]
    rwa [heq] at hLimit
  refine hLimit'.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  change 0 < t at ht
  rw [dite_eq_left ht]
  have hTransfer := DFunLike.congr_fun (killedTransition_comp_hardSphereZeroExtension b a ht) x
  change labelledHeat b (.hardSphere a) t ht f = hardSphereZeroExtension b a (hardSphereHeat b a t ht.le x) at hTransfer
  have hD := hardSphereHeat_diagonal_hasSum b a ht.le x
  have hDiag : HasSum (fun i ↦ Real.exp (-t * E i) * P i) (⟪f, labelledHeat b (.hardSphere a) t ht f⟫_ℂ).re := by
    rw [hTransfer]
    exact hD
  have hQuot := (hDiag.sub hP).div_const t
  refine (hQuot.congr_fun (fun i ↦ ?_)).tsum_eq
  change ((Real.exp (-t * E i) - 1) / t) * P i = (Real.exp (-t * E i) * P i - P i) / t
  ring

end
end BoseEinstein
