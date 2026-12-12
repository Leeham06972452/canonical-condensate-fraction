import BoseEinstein.RouteRefinementGlobalEncounters

/-! # Iterating the encounter bound for sampled refinement transitions -/

namespace BoseEinstein.GoodSiteRouting

open Finset

noncomputable section

variable {State : ℕ → Type*} [∀ j, Fintype (State j)]

/-- The accepted pair mass propagated down the hierarchy. The initial mass
can already include the indicator of acceptance. -/
def routeRefinementPairMass (top : State 0 → ℝ)
    (step : (j : ℕ) → State j → State (j + 1) → ℝ) : (j : ℕ) → State j → ℝ
  | 0 => top
  | j + 1 => fun y ↦ ∑ x, routeRefinementPairMass top step j x * step j x y

/-- If each conditional transition samples the portals and waypoints of the
two parents independently, then the radius-one encounter moment is uniformly
bounded through all depths. The depth-independent upper bound uses the
concrete one-level constants of the stitched refinement law. -/
theorem routeRefinementPairMoment_le (top : State 0 → ℝ)
    (step : (j : ℕ) → State j → State (j + 1) → ℝ)
    (encounters : (j : ℕ) → State j → ℕ) [∀ j, DecidableEq (State j)] {b : ℕ}
    (hb : 0 < b) (hContract : Real.exp 1 * 12279600 / (b : ℝ) < 1)
    (hTop₀ : ∀ x, 0 ≤ top x) (hTop₁ : ∑ x, top x ≤ 1) (hI₀ : ∀ x, encounters 0 x ≤ 1)
    (hLocal : ∀ j x, ∃ (a m k : ℕ) (D : EncounterRefinement a b m k) (next : D.Sample → State (j + 1)),
      (∀ y, step j x y = ∑ ω, if next ω = y then routeDrawMass ω else 0) ∧
      (∀ ω, encounters (j + 1) (next ω) ≤ routeEncounterCount (D.firstFineSites ω)
        (D.secondFineSites ω) (deletionTorusNearSites 1)) ∧
      encounters j x = D.parentPairs.card) :
    let A := 54 * (10233 * (b : ℝ))
    let q := Real.exp 1 * (12279600 / (b : ℝ))
    let zmax := (319 * (10233 * (b : ℝ)))⁻¹
    ∀ j z, 0 ≤ z → z ≤ zmax →
      (∑ x, routeRefinementPairMass top step j x * Real.exp (z * encounters j x)) ≤
        Real.exp ((A / (1 - q) + 1) * z) := by
  classical
  intro A q zmax
  let M (j : ℕ) (z : ℝ) :=
    ∑ x, routeRefinementPairMass top step j x * Real.exp (z * encounters j x)
  have hStep₀ (j) (x : State j) (y : State (j + 1)) : 0 ≤ step j x y := by
    obtain ⟨_, _, _, D, next, hStep, _, _⟩ := hLocal j x
    rw [hStep]
    exact sum_nonneg fun ω _ ↦ by split; exact routeDrawMass_nonneg ω; exact le_rfl
  have hMass (j) (x : State j) : 0 ≤ routeRefinementPairMass top step j x := by
    induction j with
    | zero => exact hTop₀ x
    | succ j ih => exact sum_nonneg fun y _ ↦ mul_nonneg (ih y) (hStep₀ j y x)
  have hLocalMoment (j : ℕ) (x : State j) {z : ℝ} (hz : 0 ≤ z) (hZ : z ≤ zmax) :
      (∑ y, step j x y * Real.exp (z * encounters (j + 1) y)) ≤
        Real.exp (A * z + q * z * encounters j x) := by
    obtain ⟨_, _, _, D, next, hStep, hCount, hParent⟩ := hLocal j x
    have hBudget : (319 : ℝ) * z * (10233 * (b : ℝ)) ≤ 1 := by
      have hPos : 0 < 319 * (10233 * (b : ℝ)) := by positivity
      have hBound := mul_le_mul_of_nonneg_right hZ hPos.le
      have hInv : zmax * (319 * (10233 * (b : ℝ))) = 1 := inv_mul_cancel₀ hPos.ne'
      calc
        _ = z * (319 * (10233 * (b : ℝ))) := by ring
        _ ≤ _ := hBound.trans_eq hInv
    calc
      _ = ∑ ω : D.Sample, routeDrawMass ω * Real.exp (z * encounters (j + 1) (next ω)) := by
        simp_rw [hStep, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun ω _ ↦ by simp [ite_mul]
      _ ≤ ∑ ω : D.Sample, routeDrawMass ω * Real.exp (z *
          routeEncounterCount (D.firstFineSites ω) (D.secondFineSites ω) (deletionTorusNearSites 1)) :=
        sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hCount ω) hz)) (routeDrawMass_nonneg ω)
      _ ≤ _ := by simpa only [A, q, hParent, mul_comm z] using D.fineEncounter_exp_le hz hBudget
  change ∀ j z, 0 ≤ z → z ≤ zmax → M j z ≤ Real.exp ((A / (1 - q) + 1) * z)
  apply routeEncounterMoment_le M (by dsimp [A]; positivity) (by norm_num)
    (by dsimp [q]; positivity) (by simpa [q, mul_div_assoc] using hContract)
  · intro z hz _
    change (∑ x, top x * Real.exp (z * (encounters 0 x : ℝ))) ≤ _
    calc
      _ ≤ ∑ x, top x * Real.exp z := sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_of_le_one_right hz (by exact_mod_cast hI₀ x))) (hTop₀ x)
      _ ≤ _ := by
        rw [← sum_mul, one_mul]
        exact mul_le_of_le_one_left (Real.exp_pos _).le hTop₁
  · intro j z hz hZ
    exact routeEncounter_transition_le (routeRefinementPairMass top step j) (hMass j) (step j)
      (fun x ↦ encounters j x) (fun x ↦ encounters (j + 1) x) (fun x ↦ hLocalMoment j x hz hZ)

end
end BoseEinstein.GoodSiteRouting
