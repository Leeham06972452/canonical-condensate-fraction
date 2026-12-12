import BoseEinstein.HardSphereCellAnnihilationOperator
import BoseEinstein.TorusExponentialIntegral
import BoseEinstein.HardSphereVacancyInsertion
import BoseEinstein.TorusCloseChain

/-!
# Summing local norms of a decaying test wave

The variation of an exponential envelope on a small cell converts
its local L² bound to an integral bound. Disjoint cells then have a
uniformly bounded sum of local norms.
-/

namespace BoseEinstein

open MeasureTheory Set Filter Function
open scoped ENNReal

noncomputable section

private theorem integral_torusDecay_integrable (L : SideLength) (x : Torus L) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun y : Torus L ↦ Real.exp (-c * torusDistance L x y)) volume := by
  let g (r : ℝ) := Real.exp (-c * r)
  have hg : Measurable g := ((continuous_const.mul continuous_id).rexp).measurable
  have hMeas := hg.comp (measurable_torusDistance_at L x)
  apply (integrable_const (1 : ℝ)).mono' hMeas.aestronglyMeasurable
  exact Eventually.of_forall fun y ↦ by
    change ‖Real.exp (-c * torusDistance L x y)‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (Real.sqrt_nonneg _)

set_option maxHeartbeats 650000 in
private theorem norm_cellTestWave_le_integral_envelope (b : Box) (x : Torus b.side)
    (f : Lp ℂ 2 (volume : Measure (Torus b.side))) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q)
    {a c C v : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hv : 0 < v)
    (hDiam : ∀ y ∈ Q, ∀ z ∈ Q, torusDistance b.side y z ≤ a)
    (hVol : v ≤ ((volume : Measure (Torus b.side)) Q).toReal)
    (hEnv : ∀ᵐ y ∂(volume : Measure (Torus b.side)), ‖f y‖ ≤ C * Real.exp (-c * torusDistance b.side x y)) :
    ‖cellTestWave b f hQ‖ ≤ C * Real.exp (c * a) / Real.sqrt v *
      (∫ y in Q, Real.exp (-c * torusDistance b.side x y)) := by
  let μ := (volume : Measure (Torus b.side))
  let E (y : Torus b.side) := Real.exp (-c * torusDistance b.side x y)
  let B := C * Real.exp (c * a)
  let vQ := (μ Q).toReal
  let s := Real.sqrt vQ
  let bQ := ‖cellTestWave b f hQ‖
  have hB : 0 ≤ B := mul_nonneg hC (Real.exp_nonneg _)
  have hs : 0 < s := Real.sqrt_pos.mpr (hv.trans_le hVol)
  have hPoint (y : Torus b.side) (hy : y ∈ Q) : bQ ≤ s * (B * E y) := by
    have hEnvQ (z : Torus b.side) (hz : z ∈ Q) (hzEnv : ‖f z‖ ≤ C * E z) : ‖f z‖ ≤ B * E y := by
      have hTri := (torusDistance_triangle b.side x z y).trans
        (add_le_add le_rfl (hDiam z hz y hy))
      have hExp := Real.exp_le_exp.mpr (show -c * torusDistance b.side x z ≤
        c * a - c * torusDistance b.side x y from by nlinarith [mul_le_mul_of_nonneg_left hTri hc])
      refine (hzEnv.trans (mul_le_mul_of_nonneg_left hExp hC)).trans_eq ?_
      simp only [B, E, sub_eq_add_neg, neg_mul, Real.exp_add, mul_assoc]
    have hSq : ENNReal.ofReal (bQ ^ 2) ≤ ENNReal.ofReal ((s * (B * E y)) ^ 2) := by
      dsimp only [bQ]
      rw [sq_norm_cellTestWave_eq]
      calc
        _ ≤ ∫⁻ _z in Q, ENNReal.ofReal ((B * E y) ^ 2) ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hQ, ae_restrict_of_ae hEnv] with z hz hzEnv
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hEnvQ z hz hzEnv) 2)
        _ = _ := by
          have hS : s ^ 2 = vQ := Real.sq_sqrt ENNReal.toReal_nonneg
          have hV : ENNReal.ofReal vQ = μ Q := ENNReal.ofReal_toReal (measure_ne_top μ Q)
          rw [lintegral_const, Measure.restrict_apply_univ, ← hV, mul_comm,
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          change ENNReal.ofReal (vQ * (B * E y) ^ 2) = _
          rw [← hS, ← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs.le (mul_nonneg hB (Real.exp_nonneg _)))).mp
      ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hSq)
  have hE : Integrable E μ := integral_torusDecay_integrable b.side x hc
  have hIntegrate : vQ * bQ ≤ s * B * ∫ y in Q, E y ∂μ := by
    have hMain := integral_mono_ae (integrable_const bQ) (hE.integrableOn.const_mul (s * B))
      (μ := μ.restrict Q) (f := fun _ ↦ bQ) (g := fun y ↦ s * B * E y) (by
        filter_upwards [ae_restrict_mem hQ] with y hy
        simpa only [mul_assoc] using hPoint y hy)
    rwa [integral_const, smul_eq_mul, integral_const_mul,
      Measure.real_def, Measure.restrict_apply_univ] at hMain
  have hLocal : s * bQ ≤ B * ∫ y in Q, E y ∂μ := by
    apply (mul_le_mul_iff_of_pos_left hs).mp
    rw [← mul_assoc s, ← pow_two, Real.sq_sqrt ENNReal.toReal_nonneg, ← mul_assoc s]
    exact hIntegrate
  have hFloor : Real.sqrt v * bQ ≤ s * bQ :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hVol) (norm_nonneg _)
  have hFinal : bQ ≤ (B * ∫ y in Q, E y ∂μ) / Real.sqrt v :=
    (le_div_iff₀ (Real.sqrt_pos.mpr hv)).2 (by rw [mul_comm bQ]; exact hFloor.trans hLocal)
  exact hFinal.trans_eq (by dsimp only [B, E]; ring)

set_option maxHeartbeats 650000 in
/-- For any disjoint small cells with volumes bounded below, the local
L² norms of a wave dominated by the stated exponential have bounded sum. -/
theorem exists_uniform_sum_norm_cellTestWave_le {a c C v : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hv : 0 < v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (b : Box) (x : Torus b.side)
      (f : Lp ℂ 2 (volume : Measure (Torus b.side)))
      {I : Type*} [Fintype I] (Q : I → Set (Torus b.side)) (hQ : ∀ i, MeasurableSet (Q i)),
      Pairwise (Disjoint on Q) →
      (∀ i, ∀ y ∈ Q i, ∀ z ∈ Q i, torusDistance b.side y z ≤ a) →
      (∀ i, v ≤ ((volume : Measure (Torus b.side)) (Q i)).toReal) →
      (∀ᵐ y ∂(volume : Measure (Torus b.side)), ‖f y‖ ≤ C * Real.exp (-c * torusDistance b.side x y)) →
      (∑ i, ‖cellTestWave b f (hQ i)‖) ≤ M := by
  obtain ⟨A, hA, hEnvA⟩ := exists_uniform_lintegral_torusExponential_le hc
  let R := C * Real.exp (c * a) / Real.sqrt v
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  refine ⟨R * A.toReal, mul_nonneg hR ENNReal.toReal_nonneg, ?_⟩
  intro b x f I _ Q hQ hSep hDiam hVol hEnv
  let μ := (volume : Measure (Torus b.side))
  let E (y : Torus b.side) := Real.exp (-c * torusDistance b.side x y)
  have hE : Integrable E μ := integral_torusDecay_integrable b.side x hc.le
  have hE₀ : ∀ y, 0 ≤ E y := fun _ ↦ Real.exp_nonneg _
  have hInt : (∫ y, E y ∂μ) ≤ A.toReal := by
    have h := hEnvA b.side x
    change (∫⁻ y, ENNReal.ofReal (E y) ∂μ) ≤ A at h
    rw [← ofReal_integral_eq_lintegral_ofReal hE (Eventually.of_forall hE₀)] at h
    simpa only [ENNReal.toReal_ofReal (integral_nonneg hE₀)] using ENNReal.toReal_mono hA h
  calc
    _ ≤ ∑ i, R * ∫ y in Q i, E y ∂μ := Finset.sum_le_sum (fun i _ ↦
      norm_cellTestWave_le_integral_envelope b x f (hQ i) hc.le hC hv (hDiam i) (hVol i) hEnv)
    _ = R * ∫ y in ⋃ i, Q i, E y ∂μ := by
      rw [← Finset.mul_sum, integral_iUnion_fintype hQ hSep (fun _ ↦ hE.integrableOn)]
    _ ≤ R * ∫ y, E y ∂μ :=
      mul_le_mul_of_nonneg_left (setIntegral_le_integral hE (Eventually.of_forall hE₀)) hR
    _ ≤ _ := mul_le_mul_of_nonneg_left hInt hR

end
end BoseEinstein
