import BoseEinstein.GoodSiteRouteAcceptedMoment
import BoseEinstein.DeletionTransportSecondMoment

/-! # Centered second moment under the actual accepted route mixture -/

namespace BoseEinstein.GoodSiteRouting

open Finset MeasureTheory

noncomputable section

variable {b depth : ℕ} {Good : (j : ℕ) → Child (b ^ j) → Prop}
  {O : (j : ℕ) → Child (b ^ j) → Option (Obstacle b)} {x y : ℕ → Child b}
  (hb : 4 ≤ b) (hAccept : Accepted depth Good O x y)
  (hChild : ∀ j < depth, ∀ (v : Child (b ^ j)) (u : Child b), Good j v → Safe (O j v) u →
    Good (j + 1) (nextPoint b j (v, u)))

/-- The probability of each single route in the accepted environment. -/
def acceptedRouteMass (j : ℕ) (p : GoodRoutePath Good x y j) : ℝ :=
  routeRefinementPairMass (fun r ↦ if r = acceptedTopRoute hAccept then 1 else 0)
    (acceptedRouteTransition hb hAccept hChild) j p

theorem acceptedRouteMass_nonneg (j : ℕ) (p : GoodRoutePath Good x y j) :
    0 ≤ acceptedRouteMass hb hAccept hChild j p := by
  induction j with
  | zero =>
    change 0 ≤ if p = acceptedTopRoute hAccept then 1 else 0
    split <;> norm_num
  | succ j ih =>
    exact sum_nonneg fun r _ ↦ mul_nonneg (ih r)
      (acceptedRouteTransition_nonneg hb hAccept hChild j r p)

theorem sum_acceptedRouteMass (j : ℕ) (hj : j ≤ depth) :
    ∑ p, acceptedRouteMass hb hAccept hChild j p = 1 := by
  induction j with
  | zero => simp [acceptedRouteMass, routeRefinementPairMass]
  | succ j ih =>
    have hj' := Nat.lt_of_succ_le hj
    change (∑ p, ∑ r, acceptedRouteMass hb hAccept hChild j r *
      acceptedRouteTransition hb hAccept hChild j r p) = 1
    rw [sum_comm]
    simp only [← mul_sum, sum_acceptedRouteTransition hb hAccept hChild hj', mul_one]
    exact ih hj'.le

/-- The actual joint route law used for encounter moments is the product
of the two single-route laws. -/
theorem acceptedRoutePairMass_eq_mul (j : ℕ) (p q : GoodRoutePath Good x y j) :
    acceptedRoutePairMass hb hAccept hChild j (p, q) =
      acceptedRouteMass hb hAccept hChild j p * acceptedRouteMass hb hAccept hChild j q := by
  induction j with
  | zero =>
    change (if (p, q) = (acceptedTopRoute hAccept, acceptedTopRoute hAccept) then 1 else 0) =
      (if p = acceptedTopRoute hAccept then 1 else 0) * (if q = acceptedTopRoute hAccept then 1 else 0)
    by_cases hp : p = acceptedTopRoute hAccept <;>
      by_cases hq : q = acceptedTopRoute hAccept <;> simp [hp, hq]
  | succ j ih =>
    change (∑ r : GoodRoutePairState Good x y j,
      acceptedRoutePairMass hb hAccept hChild j r * acceptedRoutePairTransition hb hAccept hChild j r (p, q)) =
      (∑ r, acceptedRouteMass hb hAccept hChild j r * acceptedRouteTransition hb hAccept hChild j r p) *
        ∑ r, acceptedRouteMass hb hAccept hChild j r * acceptedRouteTransition hb hAccept hChild j r q
    rw [Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro p' _
    rw [mul_sum]
    exact sum_congr rfl fun q' _ ↦ by rw [ih, acceptedRoutePairTransition]; ring

/-- A route-indexed family of label-averaged likelihoods of mean one has a
depth-independent centered second moment under the actual accepted sampler. -/
theorem acceptedRouteMixture_secondMoment_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {j : ℕ} (hj : j < depth) (hb30 : 30 < b)
    (hContract : Real.exp 1 * (12279600 / (b : ℝ)) < 1)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hSmall : κ * (379 * (b : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (b : ℝ)))⁻¹)
    (R : GoodRoutePath Good x y (j + 1) → Ω → ℝ)
    (hInt : ∀ p, Integrable (R p) μ)
    (hMean : ∀ p, ∫ u, R p u ∂μ = 1)
    (hPair : ∀ p q, Integrable (fun u ↦ R p u * R q u) μ)
    (hOverlap : ∀ p q, (∫ u, R p u * R q u ∂μ) ≤
      Real.exp (κ * routePairEncounters 30 (p, q))) :
    (∫ u, (averagedDeletionLikelihood Finset.univ (acceptedRouteMass hb hAccept hChild (j + 1)) R u - 1) ^ 2 ∂μ) ≤
      Real.exp ((54 * (10233 * (b : ℝ)) / (1 - Real.exp 1 * (12279600 / (b : ℝ))) + 1) *
        (κ * (379 * (b : ℝ) * 61 ^ 3))) - 1 := by
  let w := acceptedRouteMass hb hAccept hChild (j + 1)
  have hMass : ∑ p, w p = 1 := sum_acceptedRouteMass hb hAccept hChild (j + 1) (Nat.succ_le_of_lt hj)
  have hMixture := averagedDeletionLikelihood_secondMoment_le (μ := μ) Finset.univ w R
    (fun p _ ↦ acceptedRouteMass_nonneg hb hAccept hChild (j + 1) p)
    (fun p _ ↦ hInt p) (fun p _ ↦ hMean p) (fun p _ q _ ↦ hPair p q)
    (fun p q ↦ routePairEncounters 30 (p, q)) (fun p _ q _ ↦ hOverlap p q)
  rw [hMass] at hMixture
  refine hMixture.trans ?_
  have hExp := acceptedRoutePairMass_exp30_le hb hAccept hChild hj hb30 hContract hκ hSmall
  rw [← Fintype.sum_prod_type (fun p : GoodRoutePairState Good x y (j + 1) ↦
    w p.1 * w p.2 * (Real.exp (κ * routePairEncounters 30 p) - 1))]
  have hTerm (p : GoodRoutePairState Good x y (j + 1)) :
      w p.1 * w p.2 = acceptedRoutePairMass hb hAccept hChild (j + 1) p :=
    (acceptedRoutePairMass_eq_mul hb hAccept hChild (j + 1) p.1 p.2).symm
  simp only [hTerm, mul_sub, mul_one, sum_sub_distrib,
    sum_acceptedRoutePairMass hb hAccept hChild (j + 1) (Nat.succ_le_of_lt hj)]
  exact sub_le_sub_right hExp _

end
end BoseEinstein.GoodSiteRouting
