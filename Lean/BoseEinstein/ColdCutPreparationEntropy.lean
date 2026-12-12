import BoseEinstein.CountableQuantumLogMean
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The classical-to-quantum preparation entropy bound at a time cut -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate InnerProductSpace

open private shiftedLog shiftedLog_bound tendsto_shiftedLog_atTop continuousAt_shiftedLog_zero
  tendsto_tsum_shiftedLog_atTop tendsto_tsum_shiftedLog_zero hasDerivAt_tsum_shiftedLog
  from BoseEinstein.CountableQuantumLogMean
open private finite_measurement_complete_square from BoseEinstein.LocalQuantumMeasurementEntropy

noncomputable section

variable {Ω I : Type*} [MeasurableSpace Ω]

private theorem hasDerivAt_integral_shiftedLog (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : Ω → ℝ) (ha : Measurable a) (hA : ∀ x, 0 < a x)
    (hLog : Integrable (fun x ↦ Real.log (a x)) μ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t ↦ ∫ x, shiftedLog (a x) t ∂μ)
      ((∫ x, 1 / (a x + t) ∂μ) - μ.real univ / (1 + t)) t := by
  let d (u : ℝ) (x : Ω) := 1 / (a x + u) - 1 / (1 + u)
  have hF (u : ℝ) : Measurable (fun x ↦ shiftedLog (a x) u) := (ha.add_const u).log.sub measurable_const
  have hD (u : ℝ) : Measurable (d u) := (measurable_const.div (ha.add_const u)).sub measurable_const
  have hI : Integrable (fun x ↦ shiftedLog (a x) t) μ := by
    apply hLog.norm.mono' (hF t).aestronglyMeasurable
    exact Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using shiftedLog_bound (hA x) ht.le
  have hhalf : 0 < t / 2 := half_pos ht
  have hDeriv (x : Ω) (u : ℝ) (hu : u ∈ Ioi (t / 2)) : HasDerivAt (shiftedLog (a x)) (d u x) u := by
    have hU : 0 < u := hhalf.trans hu
    have hNum : 0 < a x + u := add_pos (hA x) hU
    have hDen : 0 < 1 + u := by positivity
    change HasDerivAt ((fun t ↦ Real.log (a x + t)) - (fun t ↦ Real.log (1 + t))) (d u x) u
    simpa only [Function.comp_def, div_eq_mul_inv, one_mul, mul_one, d] using
      (((Real.hasDerivAt_log hNum.ne').comp u ((hasDerivAt_id u).const_add (a x))).sub
        ((Real.hasDerivAt_log hDen.ne').comp u ((hasDerivAt_id u).const_add 1)))
  have hBound (x : Ω) (u : ℝ) (hu : u ∈ Ioi (t / 2)) : ‖d u x‖ ≤ 4 / t := by
    have hU : 0 < u := hhalf.trans hu
    have hNum : 0 < a x + u := add_pos (hA x) hU
    have hDen : 0 < 1 + u := by positivity
    have h₁ : 1 / (a x + u) ≤ 1 / (t / 2) :=
      div_le_div_of_nonneg_left zero_le_one hhalf (hu.le.trans (le_add_of_nonneg_left (hA x).le))
    have h₂ : 1 / (1 + u) ≤ 1 / (t / 2) :=
      div_le_div_of_nonneg_left zero_le_one hhalf (hu.le.trans (le_add_of_nonneg_left zero_le_one))
    simp only [d, Real.norm_eq_abs]
    calc
      _ ≤ |1 / (a x + u)| + |1 / (1 + u)| := abs_sub _ _
      _ ≤ 1 / (t / 2) + 1 / (t / 2) := by
        rw [abs_of_nonneg (div_nonneg zero_le_one hNum.le), abs_of_nonneg (div_nonneg zero_le_one hDen.le)]
        exact add_le_add h₁ h₂
      _ = 4 / t := by ring
  have hDer := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun u x ↦ shiftedLog (a x) u) (F' := d) (Ioi_mem_nhds (half_lt_self ht))
    (Eventually.of_forall fun u ↦ (hF u).aestronglyMeasurable) hI (hD t).aestronglyMeasurable
    (Eventually.of_forall hBound) (integrable_const (4 / t)) (Eventually.of_forall hDeriv)).2
  have hR : Integrable (fun x ↦ 1 / (a x + t)) μ := by
    apply (integrable_const (1 / t)).mono' (measurable_const.div (ha.add_const t)).aestronglyMeasurable
    exact Eventually.of_forall fun x ↦ by
      change ‖1 / (a x + t)‖ ≤ 1 / t
      rw [Real.norm_of_nonneg (div_nonneg zero_le_one (add_pos (hA x) ht).le)]
      exact div_le_div_of_nonneg_left zero_le_one ht (le_add_of_nonneg_left (hA x).le)
  have hEq : (∫ x, d t x ∂μ) = (∫ x, 1 / (a x + t) ∂μ) - μ.real univ / (1 + t) := by
    rw [show d t = (fun x ↦ 1 / (a x + t) - 1 / (1 + t)) from rfl,
      integral_sub hR (integrable_const _), integral_const, smul_eq_mul, mul_one_div]
  exact hEq ▸ hDer

/-- The relative logarithmic moment of a spectral preparation is bounded by the logarithmic
moment of the measured scalar density ratio when its resolvent has the same ordering. -/
theorem integral_log_le_tsum_log_of_resolvent (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : Ω → ℝ) (w b : I → ℝ) (ha : Measurable a) (hA : ∀ x, 0 < a x)
    (hB : ∀ i, 0 < b i) (hw : ∀ i, 0 ≤ w i) (hW : Summable w)
    (hLogA : Integrable (fun x ↦ Real.log (a x)) μ) (hLogB : Summable (fun i ↦ w i * Real.log (b i)))
    (hMass : μ.real univ = ∑' i, w i)
    (hRes : ∀ t : ℝ, 0 < t → (∑' i, w i / (b i + t)) ≤ ∫ x, 1 / (a x + t) ∂μ) :
    (∫ x, Real.log (a x) ∂μ) ≤ ∑' i, w i * Real.log (b i) := by
  let C (t : ℝ) := ∫ x, shiftedLog (a x) t ∂μ
  let D (t : ℝ) := ∑' i, w i * shiftedLog (b i) t
  have hC (t : ℝ) (ht : 0 < t) := hasDerivAt_integral_shiftedLog μ a ha hA hLogA ht
  have hD (t : ℝ) (ht : 0 < t) := hasDerivAt_tsum_shiftedLog w b hw hB hW hLogB ht
  have hMono : MonotoneOn (fun t ↦ C t - D t) (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht ↦ ((hC t ht).sub (hD t ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hC t (interior_subset ht)).sub (hD t (interior_subset ht))).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' : 0 < t := interior_subset ht
        change 0 ≤ deriv (C - D) t
        rw [((hC t ht').sub (hD t ht')).deriv, hMass]
        linarith only [hRes t ht'])
  have hMeas (t : ℝ) : AEStronglyMeasurable (fun x ↦ shiftedLog (a x) t) μ :=
    ((ha.add_const t).log.sub measurable_const).aestronglyMeasurable
  have hBound (l : Filter ℝ) (hl : ∀ᶠ t in l, 0 ≤ t) :
      ∀ᶠ t in l, ∀ᵐ x ∂μ, ‖shiftedLog (a x) t‖ ≤ ‖Real.log (a x)‖ :=
    hl.mono fun t ht ↦ Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using shiftedLog_bound (hA x) ht
  have hCInf : Tendsto C atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (f := fun _ ↦ (0 : ℝ)) (fun x ↦ ‖Real.log (a x)‖) (Eventually.of_forall hMeas)
      (hBound atTop (eventually_ge_atTop 0)) hLogA.norm
      (Eventually.of_forall fun x ↦ tendsto_shiftedLog_atTop (hA x))
  have hInf := hCInf.sub (tendsto_tsum_shiftedLog_atTop w b hB hLogB)
  rw [sub_zero] at hInf
  have hNonpos (t : ℝ) (ht : 0 < t) : C t - D t ≤ 0 := by
    apply ge_of_tendsto hInf
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hMono ht (ht.trans_le hs) hs
  have hPos : ∀ᶠ t in (𝓝[>] (0 : ℝ)), 0 < t := self_mem_nhdsWithin
  have hCZero : Tendsto C (𝓝[>] 0) (𝓝 (∫ x, Real.log (a x) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖Real.log (a x)‖)
      (Eventually.of_forall hMeas) (hBound _ (hPos.mono fun _ ht ↦ ht.le)) hLogA.norm
    apply Eventually.of_forall
    intro x
    have hAt : ContinuousWithinAt (shiftedLog (a x)) (Ioi 0) 0 :=
      (continuousAt_shiftedLog_zero (hA x)).continuousWithinAt
    change Tendsto (shiftedLog (a x)) (𝓝[>] 0) (𝓝 (Real.log (a x)))
    have hT := hAt.tendsto
    rwa [show shiftedLog (a x) 0 = Real.log (a x) by simp [shiftedLog]] at hT
  have hZero := hCZero.sub (tendsto_tsum_shiftedLog_zero w b hB hLogB)
  exact sub_nonpos.1 (le_of_tendsto hZero (hPos.mono hNonpos))

set_option maxHeartbeats 1200000 in
/-- The finite-rank compression inequalities prove the sharp preparation entropy bound.
The incident scalar measure is the tilted density itself, so `a` is the reference density
divided by the tilted density. Only finitely supported spectral tests are needed. -/
theorem preparation_relativeEntropy_le_of_finite_compression (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : Ω → ℝ) (r s : I → ℝ) (u : I → ℂ) (ha : Measurable a) (hA : ∀ x, 0 < a x)
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (hW : Summable (fun i ↦ r i * Complex.normSq (u i)))
    (hLogA : Integrable (fun x ↦ Real.log (a x)) μ)
    (hLogB : Summable (fun i ↦ r i * Complex.normSq (u i) * Real.log (s i / r i)))
    (hMass : μ.real univ = ∑' i, r i * Complex.normSq (u i))
    (hCompression : ∀ (S : Finset I) (z : I → ℂ) (t : ℝ), 0 < t →
      ∃ c : Ω → ℂ, Integrable (fun x ↦ (c x).re) μ ∧
        Integrable (fun x ↦ (a x + t) * Complex.normSq (c x)) μ ∧
        (∫ x, (c x).re ∂μ) = ∑ i ∈ S, r i * (star (u i) * z i).re ∧
        (∫ x, (a x + t) * Complex.normSq (c x) ∂μ) ≤
          ∑ i ∈ S, (s i + t * r i) * Complex.normSq (z i)) :
    (∑' i, r i * Complex.normSq (u i) * (Real.log (r i) - Real.log (s i))) ≤
      -(∫ x, Real.log (a x) ∂μ) := by
  let w i := r i * Complex.normSq (u i)
  let b i := s i / r i
  have hW₀ (i : I) : 0 ≤ w i := mul_nonneg (hr i).le (Complex.normSq_nonneg _)
  have hB (i : I) : 0 < b i := div_pos (hs i) (hr i)
  have hRes (t : ℝ) (ht : 0 < t) : (∑' i, w i / (b i + t)) ≤ ∫ x, 1 / (a x + t) ∂μ := by
    apply Real.tsum_le_of_sum_le (fun i ↦ div_nonneg (hW₀ i) (add_pos (hB i) ht).le)
    intro S
    let q (i : I) := r i / (s i + t * r i)
    let z (i : I) := (q i : ℂ) * u i
    obtain ⟨c, hL, hQ, hLi, hQi⟩ := hCompression S z t ht
    have hEq (i : I) : w i / (b i + t) =
        2 * (r i * (star (u i) * z i).re) - (s i + t * r i) * Complex.normSq (z i) := by
      have hd : 0 < s i + t * r i := add_pos (hs i) (mul_pos ht (hr i))
      have hRe : (star (u i) * z i).re = q i * Complex.normSq (u i) := by
        change (conj (u i) * ((q i : ℂ) * u i)).re = _
        rw [show conj (u i) * ((q i : ℂ) * u i) = (q i : ℂ) * (u i * conj (u i)) by ring,
          Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hSq : Complex.normSq (z i) = q i ^ 2 * Complex.normSq (u i) := by
        rw [show z i = (q i : ℂ) * u i from rfl, Complex.normSq_mul, Complex.normSq_ofReal, pow_two]
      have hDen : b i + t = (s i + t * r i) / r i := by
        dsimp only [b]
        field_simp [(hr i).ne']
      rw [hRe, hSq, hDen]
      dsimp only [q, w]
      field_simp
      ring
    have hR : Integrable (fun x ↦ 1 / (a x + t)) μ := by
      apply (integrable_const (1 / t)).mono' (measurable_const.div (ha.add_const t)).aestronglyMeasurable
      exact Eventually.of_forall fun x ↦ by
        change ‖1 / (a x + t)‖ ≤ 1 / t
        rw [Real.norm_of_nonneg (div_nonneg zero_le_one (add_pos (hA x) ht).le)]
        exact div_le_div_of_nonneg_left zero_le_one ht (le_add_of_nonneg_left (hA x).le)
    calc
      _ = 2 * (∑ i ∈ S, r i * (star (u i) * z i).re) -
          ∑ i ∈ S, (s i + t * r i) * Complex.normSq (z i) := by
        simp only [hEq, Finset.sum_sub_distrib, Finset.mul_sum]
      _ ≤ 2 * (∫ x, (c x).re ∂μ) - ∫ x, (a x + t) * Complex.normSq (c x) ∂μ := by
        rw [hLi]
        exact sub_le_sub_left hQi _
      _ = ∫ x, 2 * (c x).re - (a x + t) * Complex.normSq (c x) ∂μ := by
        rw [integral_sub (hL.const_mul _) hQ, integral_const_mul]
      _ ≤ _ := integral_mono ((hL.const_mul _).sub hQ) hR (fun x ↦ by
        simpa only [star_one, one_mul, mul_one, Complex.normSq_one, div_one] using
          finite_measurement_complete_square (r := 1) zero_lt_one (hA x) ht.le 1 (c x))
  have h := neg_le_neg (integral_log_le_tsum_log_of_resolvent μ a w b ha hA hB hW₀ hW hLogA hLogB hMass hRes)
  rw [← tsum_neg] at h
  convert h using 1
  apply tsum_congr
  intro i
  rw [show b i = s i / r i from rfl, Real.log_div (hs i).ne' (hr i).ne']
  dsimp only [w]
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Compress a test operator to its scalar expectation in the normalized preparation columns.
Both sides of the operator give a pointwise Cauchy–Schwarz bound. The two preparation measures
combine in exactly the order of the relative spectral resolvent. -/
theorem preparation_compress_operator (μ : Measure Ω) (φ : Ω → H) (a : Ω → ℝ)
    (hφ : AEStronglyMeasurable φ μ) (hφNorm : ∀ᵐ x ∂μ, ‖φ x‖ ≤ 1)
    (ha : Measurable a) (hA : ∀ x, 0 ≤ a x) (V : H →L[ℂ] H)
    {t L R Q : ℝ} (ht : 0 ≤ t)
    (hLin : Integrable (fun x ↦ (⟪φ x, V (φ x)⟫_ℂ).re) μ)
    (hRight : Integrable (fun x ↦ ‖V (φ x)‖ ^ 2) μ)
    (hLeft : Integrable (fun x ↦ a x * ‖V.adjoint (φ x)‖ ^ 2) μ)
    (hL : (∫ x, (⟪φ x, V (φ x)⟫_ℂ).re ∂μ) = L)
    (hR : (∫ x, ‖V (φ x)‖ ^ 2 ∂μ) = R)
    (hQ : (∫ x, a x * ‖V.adjoint (φ x)‖ ^ 2 ∂μ) = Q) :
    ∃ c : Ω → ℂ, Integrable (fun x ↦ (c x).re) μ ∧
      Integrable (fun x ↦ (a x + t) * Complex.normSq (c x)) μ ∧
      (∫ x, (c x).re ∂μ) = L ∧
      (∫ x, (a x + t) * Complex.normSq (c x) ∂μ) ≤ Q + t * R := by
  let c (x : Ω) := ⟪φ x, V (φ x)⟫_ℂ
  let bound (x : Ω) := a x * ‖V.adjoint (φ x)‖ ^ 2 + t * ‖V (φ x)‖ ^ 2
  have hc : AEStronglyMeasurable c μ := continuous_inner.comp_aestronglyMeasurable
    (hφ.prodMk (V.continuous.comp_aestronglyMeasurable hφ))
  have hBound : Integrable bound μ := hLeft.add (hRight.const_mul t)
  have hPoint : ∀ᵐ x ∂μ, (a x + t) * Complex.normSq (c x) ≤ bound x := by
    filter_upwards [hφNorm] with x hx
    have hR₁ : ‖c x‖ ≤ ‖V (φ x)‖ := (norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hx)
    have hL₁ : ‖c x‖ ≤ ‖V.adjoint (φ x)‖ := by
      change ‖⟪φ x, V (φ x)⟫_ℂ‖ ≤ _
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
    have hR₂ : Complex.normSq (c x) ≤ ‖V (φ x)‖ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hR₁ 2
    have hL₂ : Complex.normSq (c x) ≤ ‖V.adjoint (φ x)‖ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hL₁ 2
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hL₂ (hA x)) (mul_le_mul_of_nonneg_left hR₂ ht)
  have hI : Integrable (fun x ↦ (a x + t) * Complex.normSq (c x)) μ := by
    apply hBound.mono' ((ha.add_const t).aestronglyMeasurable.mul
      (Complex.continuous_normSq.comp_aestronglyMeasurable hc))
    refine hPoint.mono (fun x hx ↦ ?_)
    change ‖(a x + t) * Complex.normSq (c x)‖ ≤ bound x
    rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (hA x) ht) (Complex.normSq_nonneg _))]
    exact hx
  refine ⟨c, hLin, hI, hL, (integral_mono_ae hI hBound hPoint).trans_eq ?_⟩
  rw [show bound = (fun x ↦ a x * ‖V.adjoint (φ x)‖ ^ 2 + t * ‖V (φ x)‖ ^ 2) from rfl,
    integral_add hLeft (hRight.const_mul t), integral_const_mul, hQ, hR]

end
end BoseEinstein
