import BoseEinstein.StaticProbeHardSphereSpectrum

/-! Positive tilted heat eigenvectors and their dyadic evolution. -/

namespace BoseEinstein

open Filter Set
open OAI.HardSphere
open scoped Topology InnerProductSpace ComplexConjugate

noncomputable section

theorem staticProbeHardSphereHeat_square (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) : staticProbeHardSphereHeat b a hw hw₀ ht =
    (staticProbeHardSphereHeat b a hw hw₀ (half_pos ht)).comp (staticProbeHardSphereHeat b a hw hw₀ (half_pos ht)) := by
  let A (u : {u : ℝ // 0 < u}) := staticProbeHardSphereHeat b a hw hw₀ u.property
  change A ⟨t, ht⟩ = (A ⟨t / 2, half_pos ht⟩).comp (A ⟨t / 2, half_pos ht⟩)
  have h := staticProbeHardSphereHeat_add b a hw hw₀ hwC (half_pos ht) (half_pos ht)
  change A ⟨t / 2 + t / 2, add_pos (half_pos ht) (half_pos ht)⟩ = _ at h
  rwa [show (⟨t / 2 + t / 2, add_pos (half_pos ht) (half_pos ht)⟩ : {u : ℝ // 0 < u}) =
    ⟨t, ht⟩ from Subtype.ext (by ring)] at h

theorem isPositive_staticProbeHardSphereHeat (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) : (staticProbeHardSphereHeat b a hw hw₀ ht).IsPositive := by
  let A := staticProbeHardSphereHeat b a hw hw₀ (half_pos ht)
  have h := A.isPositive_adjoint_comp_self
  have hAdj : A.adjoint = A := isSelfAdjoint_staticProbeHardSphereHeat b a hw hw₀ (half_pos ht)
  rw [hAdj] at h
  rw [staticProbeHardSphereHeat_square b a hw hw₀ hwC ht]
  exact h

private theorem positive_eigenvector_of_square {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : A.IsPositive)
    (x : H) {q : ℝ} (hQ : 0 ≤ q) (hx : A (A x) = ((q ^ 2 : ℝ) : ℂ) • x) : A x = (q : ℂ) • x := by
  let y := A x - (q : ℂ) • x
  have hy : A y = (-(q : ℂ)) • y := by
    unfold y
    rw [map_sub, map_smul, hx]
    push_cast
    module
  rcases eq_or_lt_of_le hQ with hQ₀ | hQpos
  · subst q
    have hSym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA.isSelfAdjoint
    have hNorm : ⟪A x, A x⟫_ℂ = 0 := by
      have hEq : ⟪A x, A x⟫_ℂ = ⟪x, A (A x)⟫_ℂ := hSym x (A x)
      rw [hEq, hx]
      simp
    have : A x = 0 := inner_self_eq_zero.mp hNorm
    simpa only [Complex.ofReal_zero, zero_smul] using this
  · have h := hA.re_inner_nonneg_right y
    rw [hy, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
    change 0 ≤ (-(q : ℂ) * (‖y‖ : ℂ) ^ 2).re at h
    rw [← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at h
    have hy₀ : y = 0 := by
      apply norm_eq_zero.mp
      have h' : ‖y‖ ^ 2 ≤ 0 := nonpos_of_mul_nonneg_left (by rwa [mul_comm]) (neg_neg_of_pos hQpos)
      nlinarith only [h', norm_nonneg y]
    exact sub_eq_zero.mp hy₀

/-- A positive-time eigenvector evolves with its square-root eigenvalue at
half the duration. -/
theorem staticProbeHardSphereHeat_apply_half_of_apply (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) (x : HardSphereL2 b a.val) {e : ℝ}
    (hx : staticProbeHardSphereHeat b a hw hw₀ ht x = (Real.exp (-t * e) : ℂ) • x) :
    staticProbeHardSphereHeat b a hw hw₀ (half_pos ht) x = (Real.exp (-(t / 2) * e) : ℂ) • x := by
  apply positive_eigenvector_of_square _ (isPositive_staticProbeHardSphereHeat b a hw hw₀ hwC (half_pos ht))
    x (Real.exp_pos _).le
  rw [← ContinuousLinearMap.comp_apply, ← staticProbeHardSphereHeat_square b a hw hw₀ hwC ht, hx]
  congr 1
  rw [sq, ← Real.exp_add]
  congr 2
  ring

private theorem tendsto_dyadicTime (t : ℝ) :
    Tendsto (fun n : ℕ ↦ t * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)).const_mul t

private theorem dyadicTime_pos {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 < t * (1 / 2 : ℝ) ^ n := by positivity

private theorem dyadicTime_succ (t : ℝ) (n : ℕ) : t * (1 / 2 : ℝ) ^ (n + 1) = (t * (1 / 2 : ℝ) ^ n) / 2 := by
  rw [pow_succ]
  ring

theorem staticProbeHardSphereHeat_dyadic_apply_of_apply (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) (x : HardSphereL2 b a.val) {e : ℝ}
    (hx : staticProbeHardSphereHeat b a hw hw₀ ht x = (Real.exp (-t * e) : ℂ) • x) (n : ℕ) :
    let s := t * (1 / 2 : ℝ) ^ n
    staticProbeHardSphereHeat b a hw hw₀ (dyadicTime_pos ht n) x = (Real.exp (-s * e) : ℂ) • x := by
  let A (u : {u : ℝ // 0 < u}) := staticProbeHardSphereHeat b a hw hw₀ u.property
  induction n with
  | zero =>
    change A ⟨t * (1 / 2 : ℝ) ^ 0, dyadicTime_pos ht 0⟩ x = _
    rw [show (⟨t * (1 / 2 : ℝ) ^ 0, dyadicTime_pos ht 0⟩ : {u : ℝ // 0 < u}) = ⟨t, ht⟩ from
      Subtype.ext (by simp)]
    simpa only [pow_zero, mul_one] using hx
  | succ n h =>
    change A ⟨t * (1 / 2 : ℝ) ^ (n + 1), dyadicTime_pos ht (n + 1)⟩ x =
      (Real.exp (-(t * (1 / 2 : ℝ) ^ (n + 1)) * e) : ℂ) • x
    rw [show (⟨t * (1 / 2 : ℝ) ^ (n + 1), dyadicTime_pos ht (n + 1)⟩ : {u : ℝ // 0 < u}) =
      ⟨(t * (1 / 2 : ℝ) ^ n) / 2, half_pos (dyadicTime_pos ht n)⟩ from Subtype.ext (dyadicTime_succ t n)]
    rw [dyadicTime_succ]
    exact staticProbeHardSphereHeat_apply_half_of_apply b a hw hw₀ hwC (dyadicTime_pos ht n) x h

set_option maxHeartbeats 850000 in
private theorem abs_hardSphereDiagonal_sub_tiltedDiagonal_le (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) (x : HardSphereL2 b a.val) :
    |(⟪x, hardSphereHeat b a t ht.le x⟫_ℂ).re - (⟪x, staticProbeHardSphereHeat b a hw hw₀ ht x⟫_ℂ).re| ≤
      t * (b.particles * C) * ‖x‖ ^ 2 := by
  let D := staticProbeHardSphereHeat b a hw hw₀ ht - hardSphereHeat b a t ht.le
  rw [← Complex.sub_re, ← inner_sub_right, ← sub_apply]
  have hNorm : |(⟪x, (hardSphereHeat b a t ht.le - staticProbeHardSphereHeat b a hw hw₀ ht) x⟫_ℂ).re| =
      |(⟪x, D x⟫_ℂ).re| := by
    dsimp only [D]
    simp only [sub_apply, inner_sub_right, Complex.sub_re]
    exact abs_sub_comm _ _
  rw [hNorm]
  calc
    _ ≤ ‖⟪x, D x⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖x‖ * ‖D x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖D‖ * ‖x‖) := mul_le_mul_of_nonneg_left (D.le_opNorm x) (norm_nonneg _)
    _ ≤ ‖x‖ * ((t * (b.particles * C)) * ‖x‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (norm_staticProbeHardSphereHeat_sub_hardSphereHeat_le b a hw hw₀ hwC ht)
        (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- The bounded probe cannot create a positive-time kernel, since dyadic
halving reduces a hypothetical null vector to the unperturbed short-time
heat with a vanishing error. -/
theorem injective_staticProbeHardSphereHeat (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) : Function.Injective (staticProbeHardSphereHeat b a hw hw₀ ht) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let s (n : ℕ) := t * (1 / 2 : ℝ) ^ n
  have hs0 (n : ℕ) : 0 < s n := dyadicTime_pos ht n
  have hz (n : ℕ) : staticProbeHardSphereHeat b a hw hw₀ (hs0 n) x = 0 := by
    induction n with
    | zero =>
      let A (u : {u : ℝ // 0 < u}) := staticProbeHardSphereHeat b a hw hw₀ u.property
      change A ⟨s 0, hs0 0⟩ x = 0
      rwa [show (⟨s 0, hs0 0⟩ : {u : ℝ // 0 < u}) = ⟨t, ht⟩ from Subtype.ext (by simp [s])]
    | succ n ih =>
      have he := positive_eigenvector_of_square (staticProbeHardSphereHeat b a hw hw₀ (half_pos (hs0 n)))
        (isPositive_staticProbeHardSphereHeat b a hw hw₀ hwC (half_pos (hs0 n))) x (q := 0) le_rfl (by
          rw [← ContinuousLinearMap.comp_apply, ← staticProbeHardSphereHeat_square b a hw hw₀ hwC (hs0 n), ih]
          simp)
      let A (u : {u : ℝ // 0 < u}) := staticProbeHardSphereHeat b a hw hw₀ u.property
      change A ⟨s (n + 1), hs0 (n + 1)⟩ x = 0
      rw [show (⟨s (n + 1), hs0 (n + 1)⟩ : {u : ℝ // 0 < u}) =
        ⟨s n / 2, half_pos (hs0 n)⟩ from Subtype.ext (dyadicTime_succ t n)]
      simpa only [Complex.ofReal_zero, zero_smul] using he
  by_contra hx0
  let B := hardSphereEigenbasis b a
  obtain ⟨i, hi⟩ : ∃ i, B.repr x i ≠ 0 := by
    by_contra! h
    apply hx0
    apply B.repr.injective
    ext i
    simpa only [map_zero, lp.coeFn_zero, Pi.zero_apply] using h i
  let E := hardSphereEigenenergy b a i
  let P := ‖B.repr x i‖ ^ 2
  have hP : 0 < P := pow_pos (norm_pos_iff.mpr hi) 2
  have hLower (n : ℕ) : Real.exp (-t * E) * P ≤ (⟪x, hardSphereHeat b a (s n) (hs0 n).le x⟫_ℂ).re := by
    have he := hardSphereHeat_diagonal_hasSum b a (hs0 n).le x
    have hs : s n ≤ t := by
      change t * (1 / 2 : ℝ) ^ n ≤ t
      exact mul_le_of_le_one_right ht.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hExp : Real.exp (-t * E) ≤ Real.exp (-(s n) * E) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hs) (hardSphereEigenenergy_nonneg b a i))
    exact (mul_le_mul_of_nonneg_right hExp hP.le).trans (le_hasSum he i (fun j _ ↦ by positivity))
  have hUpper (n : ℕ) : (⟪x, hardSphereHeat b a (s n) (hs0 n).le x⟫_ℂ).re ≤ s n * (b.particles * C) * ‖x‖ ^ 2 := by
    have h := abs_hardSphereDiagonal_sub_tiltedDiagonal_le b a hw hw₀ hwC (hs0 n) x
    rw [hz n, inner_zero_right, Complex.zero_re, sub_zero] at h
    exact (le_abs_self _).trans h
  have hlim : Tendsto (fun n ↦ s n * (b.particles * C) * ‖x‖ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_mul] using ((tendsto_dyadicTime t).mul_const (b.particles * C)).mul_const (‖x‖ ^ 2)
  exact (not_le_of_gt (mul_pos (Real.exp_pos _) hP)) (ge_of_tendsto hlim
    (Eventually.of_forall (fun n ↦ (hLower n).trans (hUpper n))))

end
end BoseEinstein
