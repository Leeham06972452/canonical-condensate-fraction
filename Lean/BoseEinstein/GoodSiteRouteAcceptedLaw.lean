import BoseEinstein.GoodSiteRouteSampledTransition
import BoseEinstein.RouteRefinementIteratedMoment

/-! # Independent route sampling conditional on an accepted environment -/

namespace BoseEinstein.GoodSiteRouting

open Finset

noncomputable section

variable {b depth : ℕ} {Good : (j : ℕ) → Child (b ^ j) → Prop}
variable {O : (j : ℕ) → Child (b ^ j) → Option (Obstacle b)} {x y : ℕ → Child b}

variable (hb : 4 ≤ b) (hAccept : Accepted depth Good O x y)
variable (hChild : ∀ j < depth, ∀ (v : Child (b ^ j)) (u : Child b), Good j v → Safe (O j v) u →
    Good (j + 1) (nextPoint b j (v, u)))

/-- The next path is the pushforward of the independent uniform safe
portal and waypoint draws. There is no additional rejection after exposure. -/
def acceptedRouteTransition (j : ℕ) (p : GoodRoutePath Good x y j) (q : GoodRoutePath Good x y (j + 1)) : ℝ :=
  if hj : j < depth then
    ∑ ω : (p.refinementData hb O).Sample,
      if p.sampledChildRoute hb hAccept hj (hChild j hj) ω = q then routeDrawMass ω else 0
  else 0

theorem acceptedRouteTransition_nonneg (j : ℕ) (p : GoodRoutePath Good x y j)
    (q : GoodRoutePath Good x y (j + 1)) : 0 ≤ acceptedRouteTransition hb hAccept hChild j p q := by
  unfold acceptedRouteTransition
  split
  · exact sum_nonneg fun ω _ ↦ by split; exact routeDrawMass_nonneg ω; exact le_rfl
  · exact le_rfl

theorem sum_acceptedRouteTransition {j : ℕ} (hj : j < depth) (p : GoodRoutePath Good x y j) :
    ∑ q, acceptedRouteTransition hb hAccept hChild j p q = 1 := by
  simp only [acceptedRouteTransition, dite_eq_left hj]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  exact (p.refinementData hb O).sum_sample_mass hb

abbrev GoodRoutePairState (Good : (j : ℕ) → Child (b ^ j) → Prop) (x y : ℕ → Child b) (j : ℕ) :=
  GoodRoutePath Good x y j × GoodRoutePath Good x y j

/-- The two routes draw their local choices independently in the same environment. -/
def acceptedRoutePairTransition (j : ℕ) (p : GoodRoutePairState Good x y j)
    (q : GoodRoutePairState Good x y (j + 1)) : ℝ :=
  acceptedRouteTransition hb hAccept hChild j p.1 q.1 * acceptedRouteTransition hb hAccept hChild j p.2 q.2

theorem acceptedRoutePairTransition_nonneg (j : ℕ) (p : GoodRoutePairState Good x y j)
    (q : GoodRoutePairState Good x y (j + 1)) :
    0 ≤ acceptedRoutePairTransition hb hAccept hChild j p q :=
  mul_nonneg (acceptedRouteTransition_nonneg hb hAccept hChild j p.1 q.1)
    (acceptedRouteTransition_nonneg hb hAccept hChild j p.2 q.2)

theorem sum_acceptedRoutePairTransition {j : ℕ} (hj : j < depth) (p : GoodRoutePairState Good x y j) :
    ∑ q, acceptedRoutePairTransition hb hAccept hChild j p q = 1 := by
  simp only [Fintype.sum_prod_type, acceptedRoutePairTransition, ← mul_sum,
    sum_acceptedRouteTransition hb hAccept hChild hj, mul_one]

namespace GoodRoutePairState

variable {j : ℕ} (p : GoodRoutePairState Good x y j)

/-- The encounter-refinement data conditional on the actual parent-path pair. -/
def encounterData (hj : j < depth) :
    EncounterRefinement (b ^ j) b p.1.val.val.length p.2.val.val.length where
  first := p.1.refinementData hb O
  second := p.2.refinementData hb O
  hb := hb
  a₁ := p.1.firstChild hb hAccept hj
  z₁ := p.1.lastChild hb hAccept hj
  a₂ := p.2.firstChild hb hAccept hj
  z₂ := p.2.lastChild hb hAccept hj

/-- Simultaneously carry out both independent sampled refinements. -/
def sampledChildren (hj : j < depth) (ω : (p.encounterData hb hAccept hj).Sample) :
    GoodRoutePairState Good x y (j + 1) :=
  (p.1.sampledChildRoute hb hAccept hj (hChild j hj) (fun d ↦ ω (.inl d)),
    p.2.sampledChildRoute hb hAccept hj (hChild j hj) (fun d ↦ ω (.inr d)))

/-- Conditional on the actual pair of parents, the pair transition is
exactly the pushforward of the independent refinement sample. -/
theorem acceptedRoutePairTransition_eq_sampled (hj : j < depth) (q : GoodRoutePairState Good x y (j + 1)) :
    acceptedRoutePairTransition hb hAccept hChild j p q =
      ∑ ω : (p.encounterData hb hAccept hj).Sample,
        if p.sampledChildren hb hAccept hChild hj ω = q then routeDrawMass ω else 0 := by
  let R := p.1.refinementData hb O
  let S := p.2.refinementData hb O
  let f (ω₁ : R.Sample) (ω₂ : S.Sample) : ℝ :=
    if (p.1.sampledChildRoute hb hAccept hj (hChild j hj) ω₁,
        p.2.sampledChildRoute hb hAccept hj (hChild j hj) ω₂) = q then 1 else 0
  have hMass := routeDrawMass_sum_expect f
  have hMass' : _ = _ := hMass
  simp only [f, mul_ite, mul_one, mul_zero] at hMass'
  unfold acceptedRoutePairTransition acceptedRouteTransition
  rw [dite_eq_left hj, dite_eq_left hj]
  calc
    _ = ∑ ω₁ : R.Sample, ∑ ω₂ : S.Sample, if
        (p.1.sampledChildRoute hb hAccept hj (hChild j hj) ω₁,
          p.2.sampledChildRoute hb hAccept hj (hChild j hj) ω₂) = q then
        routeDrawMass ω₁ * routeDrawMass ω₂ else 0 := by
      rw [sum_mul]
      apply sum_congr rfl
      intro ω₁ _
      rw [mul_sum]
      apply sum_congr rfl
      intro ω₂ _
      by_cases h₁ : p.1.sampledChildRoute hb hAccept hj (hChild j hj) ω₁ = q.1 <;>
        by_cases h₂ : p.2.sampledChildRoute hb hAccept hj (hChild j hj) ω₂ = q.2 <;>
        simp [Prod.ext_iff, h₁, h₂]
    _ = _ := hMass'.symm

/-- The conditional expectation can be computed directly on the sampled
coordinate product rather than on the output path states. -/
theorem sum_acceptedRoutePairTransition_mul (hj : j < depth) (F : GoodRoutePairState Good x y (j + 1) → ℝ) :
    (∑ q, acceptedRoutePairTransition hb hAccept hChild j p q * F q) =
      ∑ ω : (p.encounterData hb hAccept hj).Sample, routeDrawMass ω * F (p.sampledChildren hb hAccept hChild hj ω) := by
  simp_rw [p.acceptedRoutePairTransition_eq_sampled hb hAccept hChild hj, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun ω _ ↦ by simp [ite_mul]

end GoodRoutePairState

end
end BoseEinstein.GoodSiteRouting
