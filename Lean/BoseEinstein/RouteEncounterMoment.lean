import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Exponential moments for multiscale route encounters

When refining two parent routes, each color class of encounter counts can be
averaged independently. The color classes themselves can be dependent.
-/

namespace BoseEinstein

open Finset Set
open scoped BigOperators

private theorem route_exp_le {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    Real.exp x ≤ 1 + Real.exp 1 * x := by
  have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (sub_nonneg.mpr hx₁) hx (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
  linarith

section Counts

variable {Ω X Y : Type*} [Fintype Ω] [DecidableEq X]

/-- The number of ordered pairs of children, one on each route, within the
prescribed neighborhoods. -/
def routeEncounterCount (first : Finset X) (second : Finset Y) (near : Y → Finset X) : ℕ :=
  ∑ y ∈ second, ((near y) ∩ first).card

/-- With the second route fixed, a uniform visit bound for the independent
first route bounds the expected number of encounters. -/
theorem routeEncounterCount_mean_le (p : Ω → ℝ) (first : Ω → Finset X)
    (second : Finset Y) (near : Y → Finset X) {B δ : ℝ} (hδ : 0 ≤ δ)
    (hNear : ∀ y ∈ second, ((near y).card : ℝ) ≤ B)
    (hVisit : ∀ x, (∑ ω, if x ∈ first ω then p ω else 0) ≤ δ) :
    (∑ ω, p ω * (routeEncounterCount (first ω) second near : ℝ)) ≤
      (second.card : ℝ) * B * δ := by
  classical
  have hCount (ω : Ω) (y : Y) :
      (((near y) ∩ first ω).card : ℝ) = ∑ x ∈ near y, if x ∈ first ω then (1 : ℝ) else 0 := by
    rw [← sum_filter]
    have hSet : (near y).filter (· ∈ first ω) = (near y) ∩ first ω := by
      ext x
      simp
    rw [hSet, sum_const, nsmul_eq_mul, mul_one]
  have hMean (y : Y) (hy : y ∈ second) :
      (∑ ω, p ω * (((near y) ∩ first ω).card : ℝ)) ≤ B * δ := by
    simp_rw [hCount, mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ x ∈ near y, ∑ ω, if x ∈ first ω then p ω else 0 := by
        refine sum_congr rfl fun x _ ↦ sum_congr rfl fun ω _ ↦ ?_
        split_ifs <;> simp
      _ ≤ ∑ _x ∈ near y, δ := sum_le_sum fun x _ ↦ hVisit x
      _ = ((near y).card : ℝ) * δ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hNear y hy) hδ
  simp_rw [routeEncounterCount, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _y ∈ second, B * δ := sum_le_sum hMean
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]

end Counts

/-- One refinement step, conditional on the parent paths and environment.
The terminal encounters are bounded deterministically. Each color class
factors in the conditional average. Distinct color classes may overlap in
their underlying random choices. -/
theorem routeEncounter_step {Ω ι : Type*} [Fintype Ω] {q : ℕ} (hq : 0 < q)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp₁ : ∑ ω, p ω = 1)
    (R : Fin q → Finset ι) (Y : ι → Ω → ℝ) (terminal : Ω → ℝ)
    {A B μ z : ℝ} (hz : 0 ≤ z) (hzB : (q : ℝ) * z * B ≤ 1)
    (hTerminal : ∀ ω, terminal ω ≤ A)
    (hY : ∀ j i, i ∈ R j → ∀ ω, 0 ≤ Y i ω ∧ Y i ω ≤ B)
    (hMean : ∀ j i, i ∈ R j → (∑ ω, p ω * Y i ω) ≤ μ)
    (hFactor : ∀ j, (∑ ω, p ω * Real.exp ((q : ℝ) * z * ∑ i ∈ R j, Y i ω)) =
      ∏ i ∈ R j, ∑ ω, p ω * Real.exp ((q : ℝ) * z * Y i ω)) :
    (∑ ω, p ω * Real.exp (z * (terminal ω + ∑ j, ∑ i ∈ R j, Y i ω))) ≤
      Real.exp (z * A + Real.exp 1 * μ * z * (∑ j, ((R j).card : ℝ))) := by
  classical
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqz : 0 ≤ (q : ℝ) * z := mul_nonneg hqR.le hz
  let C := Real.exp 1 * μ * z
  let g (j : Fin q) (ω : Ω) := (q : ℝ) * (z * ∑ i ∈ R j, Y i ω - C * (R j).card)
  have hSingle (j : Fin q) (i : ι) (hi : i ∈ R j) :
      (∑ ω, p ω * Real.exp ((q : ℝ) * z * Y i ω)) ≤ Real.exp ((q : ℝ) * C) := by
    calc
      _ ≤ ∑ ω, p ω * (1 + Real.exp 1 * ((q : ℝ) * z * Y i ω)) := by
        refine sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (route_exp_le ?_ ?_) (hp ω)
        · exact mul_nonneg hqz (hY j i hi ω).1
        · exact (mul_le_mul_of_nonneg_left (hY j i hi ω).2 hqz).trans hzB
      _ = 1 + (Real.exp 1 * ((q : ℝ) * z)) * ∑ ω, p ω * Y i ω := by
        simp_rw [← mul_assoc (Real.exp 1), mul_add, mul_one, sum_add_distrib, hp₁]
        rw [mul_sum]
        congr 1
        exact sum_congr rfl (fun ω _ ↦ mul_left_comm (p ω) _ _)
      _ ≤ 1 + (Real.exp 1 * ((q : ℝ) * z)) * μ :=
        add_le_add_right (mul_le_mul_of_nonneg_left (hMean j i hi)
          (mul_nonneg (Real.exp_pos 1).le hqz)) 1
      _ = 1 + (q : ℝ) * C := by dsimp only [C]; ring
      _ ≤ Real.exp ((q : ℝ) * C) := by
        simpa only [add_comm] using Real.add_one_le_exp ((q : ℝ) * C)
  have hClass (j : Fin q) : (∑ ω, p ω * Real.exp (g j ω)) ≤ 1 := by
    let d : ℝ := (q : ℝ) * C * (R j).card
    have hExp (ω : Ω) : Real.exp (g j ω) =
        Real.exp ((q : ℝ) * z * ∑ i ∈ R j, Y i ω) * Real.exp (-d) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [g, d]
      ring
    have hProd :
        (∏ i ∈ R j, ∑ ω, p ω * Real.exp ((q : ℝ) * z * Y i ω)) ≤ Real.exp d := by
      calc
        _ ≤ ∏ _i ∈ R j, Real.exp ((q : ℝ) * C) :=
          Finset.prod_le_prod₀ (fun i _ ↦ sum_nonneg (fun ω _ ↦ mul_nonneg (hp ω) (Real.exp_pos _).le))
            (hSingle j)
        _ = Real.exp d := by rw [← Real.exp_sum, sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [hExp, ← mul_assoc, ← sum_mul, hFactor]
    exact (mul_le_mul_of_nonneg_right hProd (Real.exp_pos _).le).trans
      (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have hPoint (ω : Ω) :
      Real.exp (z * (∑ j, ∑ i ∈ R j, Y i ω) - C * (∑ j, ((R j).card : ℝ))) ≤
        (q : ℝ)⁻¹ * ∑ j, Real.exp (g j ω) := by
    have hJ := convexOn_exp.map_sum_le (t := (univ : Finset (Fin q)))
      (w := fun _ ↦ (q : ℝ)⁻¹) (p := fun j ↦ g j ω)
      (fun _ _ ↦ inv_nonneg.mpr hqR.le)
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hqR.ne'])
      (fun _ _ ↦ mem_univ _)
    simp only [smul_eq_mul, ← mul_sum] at hJ
    convert hJ using 2
    dsimp only [g]
    simp_rw [← mul_sum, sum_sub_distrib]
    rw [← mul_assoc, inv_mul_cancel₀ hqR.ne', one_mul]
    rw [mul_sum, mul_sum]
  have hCentered :
      (∑ ω, p ω * Real.exp (z * (∑ j, ∑ i ∈ R j, Y i ω) -
        C * (∑ j, ((R j).card : ℝ)))) ≤ 1 := by
    calc
      _ ≤ ∑ ω, p ω * ((q : ℝ)⁻¹ * ∑ j, Real.exp (g j ω)) :=
        sum_le_sum (fun ω _ ↦ mul_le_mul_of_nonneg_left (hPoint ω) (hp ω))
      _ = (q : ℝ)⁻¹ * ∑ j, ∑ ω, p ω * Real.exp (g j ω) := by
        simp_rw [mul_left_comm (_ : ℝ) ((q : ℝ)⁻¹), ← mul_sum]
        congr 1
        simp_rw [mul_sum]
        exact sum_comm
      _ ≤ (q : ℝ)⁻¹ * ∑ _j : Fin q, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ ↦ hClass j)) (inv_nonneg.mpr hqR.le)
      _ = 1 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hqR.ne']
  let K := Real.exp (z * A + C * (∑ j, ((R j).card : ℝ)))
  calc
    _ ≤ ∑ ω, p ω * (K * Real.exp (z * (∑ j, ∑ i ∈ R j, Y i ω) -
        C * (∑ j, ((R j).card : ℝ)))) := by
      refine sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ (hp ω)
      rw [show K = Real.exp _ from rfl, ← Real.exp_add, Real.exp_le_exp, mul_add]
      linarith [mul_le_mul_of_nonneg_left (hTerminal ω) hz]
    _ = K * (∑ ω, p ω * Real.exp (z * (∑ j, ∑ i ∈ R j, Y i ω) -
        C * (∑ j, ((R j).card : ℝ)))) := by
      rw [mul_sum univ _ K]
      exact sum_congr rfl (fun ω _ ↦ mul_left_comm (p ω) K _)
    _ ≤ K * 1 := mul_le_mul_of_nonneg_left hCentered (Real.exp_pos _).le
    _ = _ := mul_one K

/-- Averaging the conditional estimate gives the recurrence for the joint
path law. The parent weights can already incorporate rejection and averaging
over the environment. -/
theorem routeEncounter_transition_le {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (transition : X → Y → ℝ)
    (parentCount : X → ℝ) (childCount : Y → ℝ) {A q z : ℝ}
    (hStep : ∀ x, (∑ y, transition x y * Real.exp (z * childCount y)) ≤
      Real.exp (A * z + q * z * parentCount x)) :
    (∑ y, (∑ x, p x * transition x y) * Real.exp (z * childCount y)) ≤
      Real.exp (A * z) * ∑ x, p x * Real.exp ((q * z) * parentCount x) := by
  calc
    _ = ∑ x, p x * ∑ y, transition x y * Real.exp (z * childCount y) := by
      simp_rw [sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    _ ≤ ∑ x, p x * Real.exp (A * z + q * z * parentCount x) :=
      sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hStep x) (hp x)
    _ = _ := by
      simp_rw [Real.exp_add, mul_left_comm (p _) (Real.exp (A * z)), ← mul_sum]

/-- A uniform bound follows by iterating the encounter recurrence from the
top block down through any number of levels. The moments can include the
indicator that both routes were accepted. -/
theorem routeEncounterMoment_le (M : ℕ → ℝ → ℝ) {A D q zmax : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hTop : ∀ z, 0 ≤ z → z ≤ zmax → M 0 z ≤ Real.exp (D * z))
    (hStep : ∀ n z, 0 ≤ z → z ≤ zmax →
      M (n + 1) z ≤ Real.exp (A * z) * M n (q * z)) :
    ∀ n z, 0 ≤ z → z ≤ zmax → M n z ≤ Real.exp ((A / (1 - q) + D) * z) := by
  have hq : 0 < 1 - q := sub_pos.mpr hq₁
  intro n
  induction n with
  | zero =>
    intro z hz hmax
    exact (hTop z hz hmax).trans (Real.exp_le_exp.mpr
      (by nlinarith [mul_nonneg (div_nonneg hA hq.le) hz]))
  | succ n ih =>
    intro z hz hmax
    have hqz : q * z ≤ z := mul_le_of_le_one_left hz hq₁.le
    calc
      _ ≤ Real.exp (A * z) * M n (q * z) := hStep n z hz hmax
      _ ≤ Real.exp (A * z) * Real.exp ((A / (1 - q) + D) * (q * z)) :=
        mul_le_mul_of_nonneg_left (ih _ (mul_nonneg hq₀ hz) (hqz.trans hmax)) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have hIdentity : A * z + (A / (1 - q)) * (q * z) = (A / (1 - q)) * z := by
          field_simp
          ring
        linarith [mul_le_mul_of_nonneg_left hqz hD]

end BoseEinstein
