import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.Field

/-!
# Finite quantum measurement and relative entropy

The comparison of the two logarithmic means follows from a comparison of their
resolvents at every nonnegative shift. Completing the square gives the
resolvent comparison from a contractive lift of real measurement observables.
-/

namespace BoseEinstein

open Filter
open scoped BigOperators Topology

private theorem tendsto_log_one_add_div_atTop (a : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.log (1 + a / t)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ ↦ 1 + a / t) atTop (𝓝 1) := by
    simpa only [add_zero, id_eq] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := a)).div_atTop tendsto_id)
  simpa only [Function.comp_def, Real.log_one] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp h

private theorem tendsto_sum_log_one_add_div_atTop {I : Type*} [Fintype I] (c r : I → ℝ) :
    Tendsto (fun t : ℝ ↦ ∑ i, c i * Real.log (1 + r i / t)) atTop (𝓝 0) := by
  simpa only [mul_zero, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i _ ↦
      (tendsto_log_one_add_div_atTop (r i)).const_mul (c i))

private theorem hasDerivAt_sum_log_add {I : Type*} [Fintype I] (c r : I → ℝ)
    (hr : ∀ i, 0 < r i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun u ↦ ∑ i, c i * Real.log (r i + u)) (∑ i, c i / (r i + t)) t := by
  rw [show (fun u ↦ ∑ i, c i * Real.log (r i + u)) =
    ∑ i, fun u ↦ c i * Real.log (r i + u) by
    funext u
    rw [Finset.sum_apply]]
  exact (HasDerivAt.sum (u := Finset.univ) (A := fun i u ↦ c i * Real.log (r i + u))
      (A' := fun i ↦ c i / (r i + t)) (fun i _ ↦ by
        have hpos : 0 < r i + t := add_pos_of_pos_of_nonneg (hr i) ht
        simpa only [div_eq_mul_inv, mul_one, Function.comp_def, id_eq] using
          (((Real.hasDerivAt_log hpos.ne').comp t ((hasDerivAt_id t).const_add (r i))).const_mul (c i))))

/-- When the total weights agree, comparison of the shifted resolvents
implies the reverse comparison of the weighted logarithms. -/
theorem finite_log_mean_ge_of_resolvent_le {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (w : Y → ℝ) (a : X → ℝ) (b : Y → ℝ)
    (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y)
    (hMass : ∑ x, p x = ∑ y, w y)
    (hResolvent : ∀ t : ℝ, 0 ≤ t → (∑ x, p x / (a x + t)) ≤ ∑ y, w y / (b y + t)) :
    (∑ y, w y * Real.log (b y)) ≤ ∑ x, p x * Real.log (a x) := by
  let f (t : ℝ) := (∑ x, p x * Real.log (a x + t)) - ∑ y, w y * Real.log (b y + t)
  have hD (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt f ((∑ x, p x / (a x + t)) - ∑ y, w y / (b y + t)) t := by
    exact (hasDerivAt_sum_log_add p a ha ht).sub (hasDerivAt_sum_log_add w b hb ht)
  have hAnti : AntitoneOn f (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht ↦ (hD t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hD t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' : 0 ≤ t := interior_subset ht
        rw [(hD t ht').deriv]
        exact sub_nonpos.mpr (hResolvent t ht'))
  have hLim : Tendsto f atTop (𝓝 0) := by
    have hSub := (tendsto_sum_log_one_add_div_atTop p a).sub (tendsto_sum_log_one_add_div_atTop w b)
    rw [sub_zero] at hSub
    apply hSub.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hlog (r : ℝ) (hr : 0 < r) :
        Real.log (1 + r / t) = Real.log (r + t) - Real.log t := by
      have he : 1 + r / t = (r + t) / t := by
        field_simp [ht.ne']
        ring
      rw [he, Real.log_div (add_pos hr ht).ne' ht.ne']
    dsimp only [f]
    simp_rw [fun x ↦ hlog (a x) (ha x), fun y ↦ hlog (b y) (hb y), mul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hMass]
    ring
  have hzero : 0 ≤ f 0 := by
    apply le_of_tendsto hLim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hAnti (Set.self_mem_Ici) ht ht
  simpa only [f, add_zero, sub_nonneg] using hzero

private theorem twice_mul_sub_sq_le_div {d : ℝ} (hd : 0 < d) (c z : ℝ) :
    2 * c * z - d * z ^ 2 ≤ c ^ 2 / d := by
  rw [le_div_iff₀ hd]
  nlinarith only [sq_nonneg (d * z - c)]

private theorem finite_measurement_complete_square {r s t : ℝ} (hr : 0 < r)
    (hs : 0 < s) (ht : 0 ≤ t) (u v : ℂ) :
    2 * (r * (star u * v).re) - (s + t * r) * Complex.normSq v ≤
      r * Complex.normSq u / (s / r + t) := by
  let d := s + t * r
  have hd : 0 < d := add_pos_of_pos_of_nonneg hs (mul_nonneg ht hr.le)
  have hden : s / r + t = d / r := by dsimp only [d]; field_simp [hr.ne']
  have he : r * Complex.normSq u / (s / r + t) =
      (r * u.re) ^ 2 / d + (r * u.im) ^ 2 / d := by
    rw [hden]
    simp only [Complex.normSq_apply]
    field_simp [hd.ne', hr.ne']
  rw [he]
  have hre := twice_mul_sub_sq_le_div hd (r * u.re) v.re
  have him := twice_mul_sub_sq_le_div hd (r * u.im) v.im
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  change 2 * (r * (u.re * v.re - -u.im * v.im)) - d * (v.re * v.re + v.im * v.im) ≤ _
  convert add_le_add hre him using 1
  ring

/-- A lift preserving the linear moment and contracting the two quadratic
moments bounds measured relative entropy by the spectral relative entropy.
The weights `r` and `s` are the eigenvalues on the two sides of each overlap
`u`. The lift represents the measurement observable in the two eigenbases. -/
theorem finite_measurement_relativeEntropy_le_of_lift {X Y : Type*} [Fintype X] [Fintype Y]
    (p q : X → ℝ) (r s : Y → ℝ) (u : Y → ℂ) (lift : (X → ℝ) → Y → ℂ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < p x → 0 < q x)
    (hr : ∀ y, 0 ≤ r y) (hs : ∀ y, 0 < s y)
    (hMass : ∑ x, p x = ∑ y, r y * Complex.normSq (u y))
    (hLinear : ∀ z : X → ℝ,
      ∑ x, p x * z x = ∑ y, r y * (star (u y) * lift z y).re)
    (hQuadratic : ∀ (z : X → ℝ) (t : ℝ), 0 ≤ t →
      (∑ y, (s y + t * r y) * Complex.normSq (lift z y)) ≤
        ∑ x, (q x + t * p x) * z x ^ 2) :
    (∑ x, p x * (Real.log (p x) - Real.log (q x))) ≤
      ∑ y, r y * Complex.normSq (u y) * (Real.log (r y) - Real.log (s y)) := by
  classical
  let a x := if 0 < p x then q x / p x else 1
  let b y := if 0 < r y then s y / r y else 1
  have ha x : 0 < a x := by
    dsimp only [a]
    split_ifs with hx
    · exact div_pos (hq x hx) hx
    · exact zero_lt_one
  have hb y : 0 < b y := by
    dsimp only [b]
    split_ifs with hy
    · exact div_pos (hs y) hy
    · exact zero_lt_one
  have hRes (t : ℝ) (ht : 0 ≤ t) :
      (∑ x, p x / (a x + t)) ≤ ∑ y, (r y * Complex.normSq (u y)) / (b y + t) := by
    let z x := p x / (q x + t * p x)
    have hx (x : X) : p x / (a x + t) =
        2 * (p x * z x) - (q x + t * p x) * z x ^ 2 := by
      by_cases hpos : 0 < p x
      · have hd : 0 < q x + t * p x := add_pos_of_pos_of_nonneg (hq x hpos) (mul_nonneg ht hpos.le)
        have he : a x + t = (q x + t * p x) / p x := by
          simp only [a, ite_eq_left hpos]
          field_simp [hpos.ne']
        rw [he]
        dsimp only [z]
        field_simp [hd.ne', hpos.ne']
        ring
      · have hz : p x = 0 := le_antisymm (le_of_not_gt hpos) (hp x)
        simp [z, hz]
    calc
      _ = 2 * (∑ x, p x * z x) - ∑ x, (q x + t * p x) * z x ^ 2 := by
        simp only [hx, Finset.sum_sub_distrib, Finset.mul_sum]
      _ ≤ 2 * (∑ y, r y * (star (u y) * lift z y).re) -
          ∑ y, (s y + t * r y) * Complex.normSq (lift z y) := by
        rw [hLinear]
        exact sub_le_sub_left (hQuadratic z t ht) _
      _ ≤ _ := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum
        intro y _
        by_cases hy : 0 < r y
        · simpa only [b, ite_eq_left hy] using
            finite_measurement_complete_square hy (hs y) ht (u y) (lift z y)
        · have hz : r y = 0 := le_antisymm (le_of_not_gt hy) (hr y)
          simpa only [hz, zero_mul, mul_zero, zero_div, add_zero, zero_sub, neg_nonpos] using
            mul_nonneg (hs y).le (Complex.normSq_nonneg (lift z y))
  have h := neg_le_neg
    (finite_log_mean_ge_of_resolvent_le p (fun y ↦ r y * Complex.normSq (u y)) a b ha hb hMass hRes)
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib] at h
  convert h using 1
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hx : 0 < p x
    · simp only [a, ite_eq_left hx, Real.log_div (hq x hx).ne' hx.ne']
      ring
    · have hz : p x = 0 := le_antisymm (le_of_not_gt hx) (hp x)
      simp [hz]
  · apply Finset.sum_congr rfl
    intro y _
    by_cases hy : 0 < r y
    · simp only [b, ite_eq_left hy, Real.log_div (hs y).ne' hy.ne']
      ring
    · have hz : r y = 0 := le_antisymm (le_of_not_gt hy) (hr y)
      simp [hz]

end BoseEinstein
