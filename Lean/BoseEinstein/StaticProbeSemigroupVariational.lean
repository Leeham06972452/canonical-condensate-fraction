import BoseEinstein.CuttingGibbsVariational
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A pressure comparison from the short-time form of a path semigroup. -/

namespace BoseEinstein

open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate

private theorem pow_dyadicDiagonal_le (F : ℝ → ℝ)
    (hDouble : ∀ t > 0, F (t / 2) ^ 2 ≤ F t) {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    F (β * (1 / 2 : ℝ) ^ n) ^ (2 ^ n) ≤ F β := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hPos : 0 < β * (1 / 2 : ℝ) ^ n := by positivity
    have hTime : β * (1 / 2 : ℝ) ^ (n + 1) = (β * (1 / 2 : ℝ) ^ n) / 2 := by rw [pow_succ]; ring
    rw [hTime, pow_succ', pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (hDouble _ hPos) _).trans ih

/-- A nonnegative semigroup diagonal with its right derivative prescribed
at zero dominates the exponential of that derivative at every time. -/
theorem exp_mul_le_of_dyadicDiagonal (F : ℝ → ℝ)
    (hDouble : ∀ t > 0, F (t / 2) ^ 2 ≤ F t) (hZero : F 0 = 1)
    {d β : ℝ} (hβ : 0 < β) (hDeriv : HasDerivWithinAt F d (Ici 0) 0) :
    Real.exp (β * d) ≤ F β := by
  let t (n : ℕ) := β * (1 / 2 : ℝ) ^ n
  have htPos (n : ℕ) : 0 < t n := by unfold t; positivity
  have ht0 : Tendsto t atTop (𝓝 0) := by
    simpa only [t, mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)).const_mul β
  have htIci : Tendsto t atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall fun n ↦ (htPos n).le⟩
  have htIoi : Tendsto t atTop (𝓝[Ioi 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall htPos⟩
  have hF₁ := hDeriv.continuousWithinAt.tendsto.comp htIci
  rw [hZero] at hF₁
  have hPos : ∀ᶠ n in atTop, 0 < F (t n) := (tendsto_order.1 hF₁).1 0 zero_lt_one
  have hPow (n : ℕ) : F (t n) ^ (2 ^ n) ≤ F β := pow_dyadicDiagonal_le F hDouble hβ n
  obtain ⟨n, hn⟩ := hPos.exists
  have hFβ : 0 < F β := (pow_pos hn _).trans_le (hPow n)
  have hDer := (Real.hasDerivAt_log (by rw [hZero]; norm_num : F 0 ≠ 0)).comp_hasDerivWithinAt 0 hDeriv
  have hDer' := HasDerivWithinAt.mono hDer (show Ioi (0 : ℝ) ⊆ Ici 0 from Ioi_subset_Ici_self)
  rw [hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 by simp)] at hDer'
  have hSlope : Tendsto (fun n ↦ Real.log (F (t n)) / t n) atTop (𝓝 d) := by
    have hL : Tendsto (slope (Real.log ∘ F) 0) (𝓝[Ioi 0] 0) (𝓝 d) := by
      simpa only [hZero, inv_one, one_mul] using hDer'
    refine (hL.comp htIoi).congr ?_
    intro n
    simp only [Function.comp_apply, slope_def_module, sub_zero, hZero, Real.log_one,
      smul_eq_mul, div_eq_inv_mul]
  have hScaled : Tendsto (fun n ↦ β * (Real.log (F (t n)) / t n)) atTop (𝓝 (β * d)) := hSlope.const_mul β
  have hLe : ∀ᶠ n in atTop, β * (Real.log (F (t n)) / t n) ≤ Real.log (F β) := by
    filter_upwards [hPos] with n hFn
    have h := Real.log_le_log (pow_pos hFn (2 ^ n)) (hPow n)
    rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at h
    refine le_trans ?_ h
    dsimp only [t]
    rw [div_pow, one_pow]
    field_simp [hβ.ne']
    exact le_rfl
  exact (Real.exp_le_exp.mpr (le_of_tendsto hScaled hLe)).trans_eq (Real.exp_log hFβ)

/-- A self-adjoint semigroup supplies the diagonal inequality needed for
its short-time form to control every positive-time diagonal. -/
theorem exp_mul_le_semigroupDiagonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : ℝ → H →L[ℂ] H) (hA : A 0 = ContinuousLinearMap.id ℂ H)
    (hSquare : ∀ t > 0, A t = (A (t / 2)).comp (A (t / 2)))
    (hSym : ∀ t > 0, IsSelfAdjoint (A t)) (x : H) (hx : ‖x‖ = 1)
    {d β : ℝ} (hβ : 0 < β)
    (hDeriv : HasDerivWithinAt (fun t ↦ (⟪x, A t x⟫_ℂ).re) d (Ici 0) 0) :
    Real.exp (β * d) ≤ (⟪x, A β x⟫_ℂ).re := by
  apply exp_mul_le_of_dyadicDiagonal (fun t ↦ (⟪x, A t x⟫_ℂ).re) _ _ hβ hDeriv
  · intro t ht
    let B := A (t / 2)
    have hS := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hSym (t / 2) (half_pos ht))
    have hNorm : (⟪x, A t x⟫_ℂ).re = ‖B x‖ ^ 2 := by
      rw [hSquare t ht, ContinuousLinearMap.comp_apply]
      change (⟪x, B (B x)⟫_ℂ).re = ‖B x‖ ^ 2
      have h' : ⟪B x, B x⟫_ℂ = ⟪x, B (B x)⟫_ℂ := hS x (B x)
      rw [← h']
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) (B x)).symm
    rw [hNorm]
    have h := Complex.abs_re_le_norm (⟪x, B x⟫_ℂ)
    have h' := norm_inner_le_norm (𝕜 := ℂ) x (B x)
    rw [hx, one_mul] at h'
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.trans h') _
  · rw [hA, ContinuousLinearMap.id_apply]
    change RCLike.re ⟪x, x⟫_ℂ = 1
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ), hx, one_pow]

/-- For countably supported trial probabilities, the dyadic comparison
and a finite diagonal trace bound imply the static-field Gibbs
variational inequality. -/
theorem staticProbeFreeEnergy_le_of_semigroupDiagonals {I : Type*}
    (T : Temperature) (E p : I → ℝ) (F : I → ℝ → ℝ) (Z : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hP : HasSum p 1)
    (hZero : ∀ i, F i 0 = 1) (hDouble : ∀ i t, 0 < t → F i (t / 2) ^ 2 ≤ F i t)
    (hDeriv : ∀ i, HasDerivWithinAt (F i) (-E i) (Ici 0) 0)
    (hTrace : ∀ s : Finset I, (∑ i ∈ s, F i T.val⁻¹) ≤ Z)
    {e : ℝ} (hE : HasSum (fun i ↦ p i * E i) e) :
    -T.val * Real.log Z ≤ e - T.val * ∑' i, Real.negMulLog (p i) := by
  classical
  have hPoint (i : I) : boltzmannWeight E T i ≤ F i T.val⁻¹ := by
    have h := exp_mul_le_of_dyadicDiagonal (F i) (hDouble i) (hZero i)
      (inv_pos.mpr T.property) (hDeriv i)
    unfold boltzmannWeight
    have hEq : T.val⁻¹ * -E i = -E i / T.val := by ring
    rwa [hEq] at h
  have hSum (s : Finset I) : (∑ i ∈ s, boltzmannWeight E T i) ≤ Z :=
    (Finset.sum_le_sum (fun i _ ↦ hPoint i)).trans (hTrace s)
  have hS : Summable (boltzmannWeight E T) := summable_of_sum_le (fun i ↦ (boltzmannWeight_pos E T i).le) hSum
  have hPart : partitionFunction E T ≤ Z := le_of_tendsto hS.hasSum (Eventually.of_forall hSum)
  have hNonempty : Nonempty I := by
    by_contra! h
    have := hP.tsum_eq
    simp at this
  obtain ⟨i⟩ := hNonempty
  have hPos : 0 < partitionFunction E T := (boltzmannWeight_pos E T i).trans_le
    (hS.le_tsum i (fun a _ ↦ (boltzmannWeight_pos E T a).le))
  have hComp := mul_le_mul_of_nonpos_left (Real.log_le_log hPos hPart) (neg_nonpos.mpr T.property.le)
  exact hComp.trans (spectralFreeEnergy_le_meanEnergy_sub_entropy E p T hp hP hE hS hPos).2

end BoseEinstein


