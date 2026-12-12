import BoseEinstein.GoodSiteRouteAcceptedLaw

/-! # Encounter moments of the actual accepted-route law -/

namespace BoseEinstein.GoodSiteRouting

open Finset

noncomputable section

variable {b depth : ℕ} {Good : (j : ℕ) → Child (b ^ j) → Prop}
variable {O : (j : ℕ) → Child (b ^ j) → Option (Obstacle b)} {x y : ℕ → Child b}

/-- The periodic encounter count of the two actual paths in a route state. -/
def routePairEncounters (r : ℕ) {j : ℕ} (p : GoodRoutePairState Good x y j) : ℕ :=
  routeEncounterCount p.1.val.val.support.toFinset p.2.val.val.support.toFinset (deletionTorusNearSites r)

private theorem routeEncounterCount_resize {n m : ℕ} (h : n = m) (r : ℕ)
    (S T : Finset (Child n)) :
    routeEncounterCount (S.image (Equiv.cast (congrArg Child h)))
      (T.image (Equiv.cast (congrArg Child h))) (deletionTorusNearSites r) =
        routeEncounterCount S T (deletionTorusNearSites r) := by
  subst m
  change routeEncounterCount (S.image id) (T.image id) (deletionTorusNearSites r) = _
  simp

private theorem list_nextPoint_toFinset (j : ℕ) (s : List (Child (b ^ j) × Child b)) :
    (s.map (nextPoint b j)).toFinset =
      (s.toFinset.image finePoint).image (Equiv.cast (congrArg Child (Nat.pow_succ b j).symm)) := by
  rw [image_image]
  ext u
  simp only [List.mem_toFinset, List.mem_map, mem_image, Function.comp_apply]
  rfl

variable (hb : 4 ≤ b) (hAccept : Accepted depth Good O x y)
variable (hChild : ∀ j < depth, ∀ (v : Child (b ^ j)) (u : Child b), Good j v → Safe (O j v) u →
    Good (j + 1) (nextPoint b j (v, u)))

namespace GoodRoutePairState

variable {j : ℕ} (p : GoodRoutePairState Good x y j)

theorem encounterData_parentPairs_card (hj : j < depth) :
    (p.encounterData hb hAccept hj).parentPairs.card = routePairEncounters 1 p := by
  rw [EncounterRefinement.parentPairs_card_eq_encounterCount]
  unfold routePairEncounters encounterData
  rw [p.1.refinementData_parents_eq_support, p.2.refinementData_parents_eq_support]

theorem sampledChildren_encounters (hj : j < depth) (r : ℕ)
    (ω : (p.encounterData hb hAccept hj).Sample) :
    routePairEncounters r (p.sampledChildren hb hAccept hChild hj ω) =
      routeEncounterCount ((p.encounterData hb hAccept hj).firstFineSites ω)
        ((p.encounterData hb hAccept hj).secondFineSites ω) (deletionTorusNearSites r) := by
  let D := p.encounterData hb hAccept hj
  let e := Equiv.cast (congrArg Child (Nat.pow_succ b j).symm)
  let ω₁ : (p.1.refinementData hb O).Sample := fun d ↦ ω (.inl d)
  let ω₂ : (p.2.refinementData hb O).Sample := fun d ↦ ω (.inr d)
  have hS : (p.1.sampledChildRoute hb hAccept hj (hChild j hj) ω₁).val.val.support.toFinset =
      (D.firstFineSites ω).image e := by
    rw [GoodRoutePath.sampledChildRoute_support, list_nextPoint_toFinset]
    rfl
  have hT : (p.2.sampledChildRoute hb hAccept hj (hChild j hj) ω₂).val.val.support.toFinset =
      (D.secondFineSites ω).image e := by
    rw [GoodRoutePath.sampledChildRoute_support, list_nextPoint_toFinset]
    rfl
  change routeEncounterCount
    (p.1.sampledChildRoute hb hAccept hj (hChild j hj) ω₁).val.val.support.toFinset
    (p.2.sampledChildRoute hb hAccept hj (hChild j hj) ω₂).val.val.support.toFinset
    (deletionTorusNearSites r) = routeEncounterCount (D.firstFineSites ω) (D.secondFineSites ω) (deletionTorusNearSites r)
  rw [hS, hT]
  exact routeEncounterCount_resize (Nat.pow_succ b j).symm r (D.firstFineSites ω) (D.secondFineSites ω)

/-- The radius-one bound conditional on the actual accepted parent pair. -/
theorem acceptedRoutePairTransition_exp_le (hj : j < depth) {z : ℝ} (hz : 0 ≤ z)
    (hzB : (319 : ℝ) * z * (10233 * (b : ℝ)) ≤ 1) :
    (∑ q, acceptedRoutePairTransition hb hAccept hChild j p q *
      Real.exp (z * routePairEncounters 1 q)) ≤
      Real.exp (z * (54 * (10233 * (b : ℝ))) +
        Real.exp 1 * (12279600 / (b : ℝ)) * z * routePairEncounters 1 p) := by
  rw [p.sum_acceptedRoutePairTransition_mul hb hAccept hChild hj]
  simp_rw [p.sampledChildren_encounters hb hAccept hChild hj]
  rw [← p.encounterData_parentPairs_card hb hAccept hj]
  exact (p.encounterData hb hAccept hj).fineEncounter_exp_le hz hzB

/-- At the last transition use the physical radius of 30 fine sites. -/
theorem acceptedRoutePairTransition_exp30_le (hj : j < depth) (hb30 : 30 < b) {κ : ℝ} (hκ : 0 ≤ κ) :
    (∑ q, acceptedRoutePairTransition hb hAccept hChild j p q * Real.exp (κ * routePairEncounters 30 q)) ≤
      Real.exp ((κ * (379 * (b : ℝ) * 61 ^ 3)) * routePairEncounters 1 p) := by
  rw [p.sum_acceptedRoutePairTransition_mul hb hAccept hChild hj]
  simp_rw [p.sampledChildren_encounters hb hAccept hChild hj]
  rw [← p.encounterData_parentPairs_card hb hAccept hj]
  exact (p.encounterData hb hAccept hj).fineEncounter30_exp_le hb30 hκ

end GoodRoutePairState

private def topPairMass (p : GoodRoutePairState Good x y 0) : ℝ :=
  if p = (acceptedTopRoute hAccept, acceptedTopRoute hAccept) then 1 else 0

/-- The exact finite mass of the pair of independent routes conditional on
this accepted environment, starting from the point mass at the top pair. -/
def acceptedRoutePairMass (j : ℕ) (p : GoodRoutePairState Good x y j) : ℝ :=
  routeRefinementPairMass (topPairMass hAccept) (acceptedRoutePairTransition hb hAccept hChild) j p

theorem acceptedRoutePairMass_nonneg (j : ℕ) (p : GoodRoutePairState Good x y j) :
    0 ≤ acceptedRoutePairMass hb hAccept hChild j p := by
  induction j with
  | zero =>
    change 0 ≤ topPairMass hAccept p
    unfold topPairMass
    split <;> norm_num
  | succ j ih =>
    exact sum_nonneg fun q _ ↦ mul_nonneg (ih q) (acceptedRoutePairTransition_nonneg hb hAccept hChild j q p)

theorem sum_acceptedRoutePairMass (j : ℕ) (hj : j ≤ depth) :
    ∑ p, acceptedRoutePairMass hb hAccept hChild j p = 1 := by
  induction j with
  | zero =>
    change (∑ p, topPairMass hAccept p) = 1
    simp [topPairMass]
  | succ j ih =>
    have hlt : j < depth := Nat.lt_of_succ_le hj
    change (∑ p, ∑ q, acceptedRoutePairMass hb hAccept hChild j q *
      acceptedRoutePairTransition hb hAccept hChild j q p) = 1
    rw [sum_comm]
    simp only [← mul_sum, sum_acceptedRoutePairTransition hb hAccept hChild hlt, mul_one]
    exact ih hlt.le

private theorem routePairEncounters_top :
    routePairEncounters 1 (acceptedTopRoute hAccept, acceptedTopRoute hAccept) = 1 := by
  let v := ancestor x 0
  change routeEncounterCount ({v} : Finset (Child (b ^ 0))) {v} (deletionTorusNearSites 1) = 1
  have hNear : v ∈ deletionTorusNearSites 1 v :=
    (mem_deletionTorusNearSites 1 v v).2 fun i ↦ Or.inl (by simp)
  rw [routeEncounterCount, sum_singleton, inter_singleton_of_mem hNear, card_singleton]

/-- Iterating the actual accepted-route transition gives a uniform
radius-one moment at every level. -/
theorem acceptedRoutePairMass_exp_le (hContract : Real.exp 1 * (12279600 / (b : ℝ)) < 1) :
    let A := 54 * (10233 * (b : ℝ))
    let q := Real.exp 1 * (12279600 / (b : ℝ))
    let zmax := (319 * (10233 * (b : ℝ)))⁻¹
    ∀ j z, 0 ≤ z → z ≤ zmax →
      (∑ p, acceptedRoutePairMass hb hAccept hChild j p * Real.exp (z * routePairEncounters 1 p)) ≤
        Real.exp ((A / (1 - q) + 1) * z) := by
  intro A q zmax
  let M (j : ℕ) (z : ℝ) :=
    ∑ p, acceptedRoutePairMass hb hAccept hChild j p * Real.exp (z * routePairEncounters 1 p)
  have hBase : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  change ∀ j z, 0 ≤ z → z ≤ zmax → M j z ≤ Real.exp ((A / (1 - q) + 1) * z)
  apply routeEncounterMoment_le M (A := A) (D := 1) (q := q) (zmax := zmax)
    (by dsimp [A]; positivity) (by norm_num)
    (by dsimp [q]; positivity) hContract
  · intro z _ _
    change (∑ p, topPairMass hAccept p * Real.exp (z * routePairEncounters 1 p)) ≤ _
    simp [topPairMass, ite_mul, routePairEncounters_top hAccept]
  · intro j z hz hZ
    have hBudget : (319 : ℝ) * z * (10233 * (b : ℝ)) ≤ 1 := by
      have hPos : 0 < 319 * (10233 * (b : ℝ)) := by positivity
      calc
        _ = z * (319 * (10233 * (b : ℝ))) := by ring
        _ ≤ zmax * (319 * (10233 * (b : ℝ))) := mul_le_mul_of_nonneg_right hZ hPos.le
        _ = 1 := inv_mul_cancel₀ hPos.ne'
    apply routeEncounter_transition_le (acceptedRoutePairMass hb hAccept hChild j)
      (acceptedRoutePairMass_nonneg hb hAccept hChild j) (acceptedRoutePairTransition hb hAccept hChild j)
      (fun p ↦ routePairEncounters 1 p) (fun p ↦ routePairEncounters 1 p)
    intro p
    by_cases hj : j < depth
    · simpa only [A, q, mul_comm z] using p.acceptedRoutePairTransition_exp_le hb hAccept hChild hj hz hBudget
    · simp [acceptedRoutePairTransition, acceptedRouteTransition, hj, (Real.exp_pos _).le]

/-- At positive depth the actual accepted path pair has a uniform
physical-radius encounter moment. No bound depends on the hierarchy depth. -/
theorem acceptedRoutePairMass_exp30_le {j : ℕ} (hj : j < depth) (hb30 : 30 < b)
    (hContract : Real.exp 1 * (12279600 / (b : ℝ)) < 1) {κ : ℝ} (hκ : 0 ≤ κ)
    (hSmall : κ * (379 * (b : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (b : ℝ)))⁻¹) :
    (∑ p, acceptedRoutePairMass hb hAccept hChild (j + 1) p * Real.exp (κ * routePairEncounters 30 p)) ≤
      Real.exp ((54 * (10233 * (b : ℝ)) / (1 - Real.exp 1 * (12279600 / (b : ℝ))) + 1) *
        (κ * (379 * (b : ℝ) * 61 ^ 3))) := by
  let z := κ * (379 * (b : ℝ) * 61 ^ 3)
  have hTransition := routeEncounter_transition_le (acceptedRoutePairMass hb hAccept hChild j)
    (acceptedRoutePairMass_nonneg hb hAccept hChild j) (acceptedRoutePairTransition hb hAccept hChild j)
    (fun p ↦ (routePairEncounters 1 p : ℝ)) (fun p ↦ (routePairEncounters 30 p : ℝ))
    (A := 0) (q := (379 * (b : ℝ) * 61 ^ 3)) (z := κ)
    (fun p ↦ by simpa only [zero_mul, zero_add, mul_comm κ] using
      p.acceptedRoutePairTransition_exp30_le hb hAccept hChild hj hb30 hκ)
  rw [zero_mul, Real.exp_zero, one_mul, mul_comm _ κ] at hTransition
  exact hTransition.trans (acceptedRoutePairMass_exp_le hb hAccept hChild hContract j z (by positivity) hSmall)

end
end BoseEinstein.GoodSiteRouting
