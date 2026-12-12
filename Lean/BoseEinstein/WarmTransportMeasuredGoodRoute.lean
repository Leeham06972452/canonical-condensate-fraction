import BoseEinstein.GoodSiteRouteAcceptedMixture
import BoseEinstein.WarmTransportRouteDrawAssembly

/-! The accepted refinement law as a measurable kernel over a finite
pattern of physical good-site tests. -/
namespace BoseEinstein.GoodSiteRouting

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false

/-- The good-site tests at the levels used in the proposed route. -/
abbrev WarmRoutePattern (b depth : ℕ) :=
  (j : Fin (depth + 1)) → Child (b ^ j.val) → Bool

/-- Extend the finite pattern outside the levels touched by the sampler. -/
def WarmRoutePattern.good {b depth : ℕ} (P : WarmRoutePattern b depth)
    (j : ℕ) (v : Child (b ^ j)) : Prop :=
  if hj : j ≤ depth then P ⟨j, Nat.lt_succ_of_le hj⟩ v = true else False

def warmRoutePattern {Ω : Type*} {b depth : ℕ} (Good : Ω → (j : ℕ) → Child (b ^ j) → Prop)
    (ω : Ω) : WarmRoutePattern b depth :=
  fun j v ↦ if Good ω j.val v then true else false

theorem warmRoutePattern_good_iff {Ω : Type*} {b depth : ℕ}
    (Good : Ω → (j : ℕ) → Child (b ^ j) → Prop) (ω : Ω) {j : ℕ} (hj : j ≤ depth)
    (v : Child (b ^ j)) :
    (warmRoutePattern (depth := depth) Good ω).good j v ↔ Good ω j v := by
  by_cases h : Good ω j v <;> simp [WarmRoutePattern.good, warmRoutePattern, hj, h]

theorem measurable_warmRoutePattern {Ω : Type*} [MeasurableSpace Ω] {b depth : ℕ}
    (Good : Ω → (j : ℕ) → Child (b ^ j) → Prop)
    (hGood : ∀ j (v : Child (b ^ j)), MeasurableSet {ω | Good ω j v}) :
    Measurable (warmRoutePattern (depth := depth) Good) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro v
  exact measurable_const.piecewise (hGood j.val v) measurable_const

theorem warmRoutePattern_badChildren_eq {Ω : Type*} {b depth : ℕ}
    (Good : Ω → (j : ℕ) → Child (b ^ j) → Prop) (ω : Ω) {j : ℕ} (hj : j < depth)
    (v : Child (b ^ j)) :
    badChildren (warmRoutePattern (depth := depth) Good ω).good j v =
      badChildren (Good ω) j v := by
  ext u
  simp only [mem_badChildren]
  exact not_congr (warmRoutePattern_good_iff Good ω (Nat.succ_le_of_lt hj) (nextPoint b j (v, u)))

theorem accepted_warmRoutePattern_iff {Ω : Type*} {b depth : ℕ}
    (Good : Ω → (j : ℕ) → Child (b ^ j) → Prop) (ω : Ω)
    (obstacle : Finset (Child b) → Option (Obstacle b)) (x y : ℕ → Child b) :
    Accepted depth (warmRoutePattern (depth := depth) Good ω).good
        (fun j v ↦ obstacle (badChildren (warmRoutePattern (depth := depth) Good ω).good j v)) x y ↔
      Accepted depth (Good ω) (fun j v ↦ obstacle (badChildren (Good ω) j v)) x y := by
  unfold Accepted
  rw [warmRoutePattern_good_iff Good ω (Nat.zero_le depth)]
  constructor <;> rintro ⟨hTop, hX, hY⟩ <;> refine ⟨hTop, ?_, ?_⟩
  · intro j hj
    simpa only [warmRoutePattern_badChildren_eq Good ω hj] using hX j hj
  · intro j hj
    simpa only [warmRoutePattern_badChildren_eq Good ω hj] using hY j hj
  · intro j hj
    simpa only [warmRoutePattern_badChildren_eq Good ω hj] using hX j hj
  · intro j hj
    simpa only [warmRoutePattern_badChildren_eq Good ω hj] using hY j hj

/-- Ordinary grid paths, with one extra value for rejection. -/
inductive WarmRouteOutput (b depth : ℕ) (x y : ℕ → Child b) where
  | rejected
  | route (p : (periodicGrid (b ^ depth)).Path (ancestor x depth) (ancestor y depth))

instance {b depth : ℕ} {x y : ℕ → Child b} : MeasurableSpace (WarmRouteOutput b depth x y) := ⊤

instance {b depth : ℕ} {x y : ℕ → Child b} : DiscreteMeasurableSpace (WarmRouteOutput b depth x y) :=
  ⟨fun _ ↦ trivial⟩

variable {b depth : ℕ} (hb : 4 ≤ b) (obstacle : Finset (Child b) → Option (Obstacle b))
  (hObstacle : ∀ D u, Safe (obstacle D) u → u ∉ D) (x y : ℕ → Child b)

local notation "Patt" => WarmRoutePattern b depth
local notation "Output" => WarmRouteOutput b depth x y
local notation "O" => fun (P : Patt) j v ↦ obstacle (badChildren P.good j v)

include hObstacle in
private theorem warmRoutePattern_goodChild (P : Patt) :
    ∀ j < depth, ∀ (v : Child (b ^ j)) (u : Child b), P.good j v → Safe (O P j v) u →
      P.good (j + 1) (nextPoint b j (v, u)) := by
  intro j _ v u _ hSafe
  by_contra hBad
  exact hObstacle _ _ hSafe ((mem_badChildren _ _ _ _).mpr hBad)

local notation "mass" => fun (P : Patt) (hP : Accepted depth P.good (O P) x y) ↦
  acceptedRouteMass hb hP (warmRoutePattern_goodChild obstacle hObstacle P) depth

/-- The realized refinement route in a fixed good-site pattern. -/
def warmRoutePatternLaw (P : Patt) : Measure Output :=
  if hP : Accepted depth P.good (O P) x y then
    ∑ p : GoodRoutePath P.good x y depth, ENNReal.ofReal (mass P hP p) •
      Measure.dirac (WarmRouteOutput.route p.val : Output)
  else Measure.dirac (WarmRouteOutput.rejected : Output)

theorem isProbabilityMeasure_warmRoutePatternLaw (P : Patt) :
    IsProbabilityMeasure (warmRoutePatternLaw hb obstacle hObstacle x y P) := by
  constructor
  unfold warmRoutePatternLaw
  split_ifs with hP
  · rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · rw [sum_acceptedRouteMass hb hP (warmRoutePattern_goodChild obstacle hObstacle P) depth le_rfl,
        ENNReal.ofReal_one]
    · exact fun p _ ↦ acceptedRouteMass_nonneg hb hP (warmRoutePattern_goodChild obstacle hObstacle P) depth p
  · exact Measure.dirac_apply_of_mem (mem_univ _)

/-- A measured canonical environment can choose the actual finite
refinement path, with an explicit rejection outcome. -/
def warmMeasuredGoodRoute {Ω : Type*} [MeasurableSpace Ω]
    (Good : Ω → (j : ℕ) → Child (b ^ j) → Prop)
    (hGood : ∀ j (v : Child (b ^ j)), MeasurableSet {ω | Good ω j v}) : Kernel Ω Output where
  toFun ω := warmRoutePatternLaw hb obstacle hObstacle x y (warmRoutePattern Good ω)
  measurable' := (measurable_of_countable (warmRoutePatternLaw hb obstacle hObstacle x y)).comp
    (measurable_warmRoutePattern Good hGood)

theorem isMarkovKernel_warmMeasuredGoodRoute {Ω : Type*} [MeasurableSpace Ω]
    (Good : Ω → (j : ℕ) → Child (b ^ j) → Prop)
    (hGood : ∀ j (v : Child (b ^ j)), MeasurableSet {ω | Good ω j v}) :
    IsMarkovKernel (warmMeasuredGoodRoute (depth := depth) hb obstacle hObstacle x y Good hGood) :=
  ⟨fun ω ↦ isProbabilityMeasure_warmRoutePatternLaw hb obstacle hObstacle x y (warmRoutePattern (depth := depth) Good ω)⟩


/-- The measurable rejection flag is exactly the physical endpoint-chain test. -/
theorem warmMeasuredGoodRoute_rejected {Ω : Type*} [MeasurableSpace Ω]
    (Good : Ω → (j : ℕ) → Child (b ^ j) → Prop)
    (hGood : ∀ j (v : Child (b ^ j)), MeasurableSet {ω | Good ω j v}) (ω : Ω) :
    warmMeasuredGoodRoute (depth := depth) hb obstacle hObstacle x y Good hGood ω
        {WarmRouteOutput.rejected} =
      if Accepted depth (Good ω) (fun j v ↦ obstacle (badChildren (Good ω) j v)) x y then 0 else 1 := by
  let P := warmRoutePattern (depth := depth) Good ω
  change warmRoutePatternLaw hb obstacle hObstacle x y P {WarmRouteOutput.rejected} = _
  unfold warmRoutePatternLaw
  by_cases hP : Accepted depth P.good (O P) x y
  · rw [dite_eq_left hP, ite_eq_left ((accepted_warmRoutePattern_iff Good ω obstacle x y).mp hP),
      Measure.finsetSum_apply]
    simp [Measure.dirac_apply' _ (measurableSet_singleton WarmRouteOutput.rejected)]
  · rw [dite_eq_right hP, ite_eq_right (fun h ↦ hP ((accepted_warmRoutePattern_iff Good ω obstacle x y).mpr h))]
    exact Measure.dirac_apply_of_mem (mem_singleton _)

/-- At an accepted pattern the atom at each proposed route is the
existing recursive refinement probability. -/
theorem warmMeasuredGoodRoute_route {Ω : Type*} [MeasurableSpace Ω]
    (Good : Ω → (j : ℕ) → Child (b ^ j) → Prop)
    (hGood : ∀ j (v : Child (b ^ j)), MeasurableSet {ω | Good ω j v}) (ω : Ω)
    (h : Accepted depth (Good ω) (fun j v ↦ obstacle (badChildren (Good ω) j v)) x y)
    (p : GoodRoutePath (warmRoutePattern (depth := depth) Good ω).good x y depth) :
    warmMeasuredGoodRoute (depth := depth) hb obstacle hObstacle x y Good hGood ω
        {WarmRouteOutput.route p.val} =
      ENNReal.ofReal (mass (warmRoutePattern Good ω)
        ((accepted_warmRoutePattern_iff Good ω obstacle x y).mpr h) p) := by
  let P := warmRoutePattern (depth := depth) Good ω
  have hP := (accepted_warmRoutePattern_iff Good ω obstacle x y).mpr h
  change warmRoutePatternLaw hb obstacle hObstacle x y P {WarmRouteOutput.route p.val} = _
  rw [warmRoutePatternLaw, dite_eq_left hP, Measure.finsetSum_apply]
  rw [Finset.sum_eq_single p]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton (WarmRouteOutput.route p.val : Output))]
  · intro q _ hq
    have hne : (WarmRouteOutput.route q.val : Output) ≠ WarmRouteOutput.route p.val := by
      intro he
      exact hq (Subtype.ext (WarmRouteOutput.route.inj he))
    simp [Measure.dirac_apply' _ (measurableSet_singleton (WarmRouteOutput.route p.val : Output)), hne]
  · exact fun hp ↦ (hp (Finset.mem_univ _)).elim

/-- Every path drawn after acceptance stays on physically good sites. -/
theorem warmMeasuredGoodRoute_good {Ω : Type*} [MeasurableSpace Ω]
    (Good : Ω → (j : ℕ) → Child (b ^ j) → Prop)
    (hGood : ∀ j (v : Child (b ^ j)), MeasurableSet {ω | Good ω j v}) (ω : Ω) :
    ∀ᵐ p ∂warmMeasuredGoodRoute (depth := depth) hb obstacle hObstacle x y Good hGood ω,
      match p with
      | .rejected => True
      | .route q => ∀ j ∈ q.val.support, Good ω depth j := by
  let P := warmRoutePattern (depth := depth) Good ω
  change ∀ᵐ p ∂warmRoutePatternLaw hb obstacle hObstacle x y P, _
  unfold warmRoutePatternLaw
  split_ifs with hP
  · rw [ae_iff, Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro p _
    have hp : ∀ j ∈ p.val.val.support, Good ω depth j :=
      fun j hj ↦ (warmRoutePattern_good_iff Good ω le_rfl j).mp (p.property j hj)
    rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp
    exact Or.inr hp
  · rw [ae_dirac_iff MeasurableSet.of_discrete]
    trivial

end
end BoseEinstein.GoodSiteRouting
