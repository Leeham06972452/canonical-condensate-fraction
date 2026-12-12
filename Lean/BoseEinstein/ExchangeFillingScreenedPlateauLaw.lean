import BoseEinstein.ExchangeFillingScreeningCountsWave

/-! Simultaneous subcell count observables for a screened exchange plateau. -/

namespace BoseEinstein

open scoped Classical

noncomputable section

variable {ι C : Type*} [Fintype ι] [DecidableEq ι]

/-- The joint vector of physical input counts in the selected subcells. -/
def exchangePlateauInputCounts (inCell : C → ι → Prop) (s : ι → Bool) (c : C) : ℕ :=
  ∑ i : ι, if inCell c i ∧ s i = false then 1 else 0

/-- The joint vector of undiscarded auxiliary output counts in the selected subcells. -/
def exchangePlateauOutputCounts (inCell : C → ι → Prop) (d r : ι → Bool) (c : C) : ℕ :=
  ∑ i : ι, if inCell c i ∧ d i = false ∧ r i = true then 1 else 0

private def exchangePlateauRetainedInputCounts (inCell : C → ι → Prop) (d s : ι → Bool) (c : C) : ℕ :=
  ∑ i : ι, if inCell c i ∧ d i = false ∧ s i = false then 1 else 0

/-- Applying any test jointly to the plateau subcell counts gives the original physical
expectation. This includes simultaneous multiple-occupancy tests and arbitrary nonlinear tests. -/
theorem sum_localExchangeScreenedRotation_plateauCountTest
    (φ : ι → ℝ) (θ : (ι → Bool) → ι → ℝ) (ψ : (ι → Bool) → ℂ)
    (inCell : C → ι → Prop) (test : (C → ℕ) → ℝ)
    (hφ : ∀ c i, inCell c i → φ i = Real.pi / 2)
    (hθ : ∀ s i, s i = false → θ s i = 0) :
    (∑ d : ι → Bool, ∑ r : ι → Bool, test (exchangePlateauOutputCounts inCell d r) *
      ‖localExchangeScreenedRotation φ θ ψ d r‖ ^ 2) =
      ∑ s : ι → Bool, test (exchangePlateauInputCounts inCell s) * ‖ψ s‖ ^ 2 := by
  let ang (d : ι → Bool) (i : ι) := if d i then 0 else φ i
  let keep := exchangePlateauRetainedInputCounts inCell
  let output := exchangePlateauOutputCounts inCell
  let input := exchangePlateauInputCounts inCell
  have hCounts (d r s : ι → Bool) (h : localExchangeTensor (ang d) r s ≠ 0) : output d r = keep d s := by
    funext c
    unfold output keep exchangePlateauOutputCounts exchangePlateauRetainedInputCounts
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : inCell c i ∧ d i = false
    · have hAng : ang d i = Real.pi / 2 := by rw [show ang d i = φ i by simp [ang, hi.2], hφ c i hi.1]
      have hFlip : r i ≠ s i := fun hEq ↦ h (localExchangeTensor_eq_zero_of_plateau (ang d) r s i hAng hEq)
      have hFlip' : (r i = true) = (s i = false) := by revert hFlip; cases r i <;> cases s i <;> simp
      simp [hi.1, hi.2, hFlip']
    · have hR : ¬ (inCell c i ∧ d i = false ∧ r i = true) := fun h' ↦ hi ⟨h'.1, h'.2.1⟩
      have hS : ¬ (inCell c i ∧ d i = false ∧ s i = false) := fun h' ↦ hi ⟨h'.1, h'.2.1⟩
      simp only [hR, hS, ite_false]
  have hRetained (d s : ι → Bool) (h : exchangeScreenAssignmentAmplitude (θ s) d ≠ 0) : keep d s = input s := by
    funext c
    unfold keep input exchangePlateauRetainedInputCounts exchangePlateauInputCounts
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : s i = false
    · have hDisc : d i = false := by
        cases hD : d i
        · rfl
        · exfalso
          exact h (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hD, hθ s i hi]))
      simp [hDisc]
    · simp [hi]
  have hBranch (d : ι → Bool) : (∑ r : ι → Bool, test (output d r) *
        ‖localExchangeScreenedRotation φ θ ψ d r‖ ^ 2) =
      ∑ s : ι → Bool, test (input s) * (exchangeScreenAssignmentAmplitude (θ s) d ^ 2 * ‖ψ s‖ ^ 2) := by
    have h := sum_localExchangeAmplitude_weighted_norm_sq (ang d) (localExchangeScreenedWave θ ψ d)
      (fun s ↦ test (keep d s)) (fun r ↦ test (output d r))
      (fun r s hrs ↦ congrArg test (hCounts d r s hrs))
    change _ = _ at h
    calc
      _ = ∑ s : ι → Bool, test (keep d s) * (exchangeScreenAssignmentAmplitude (θ s) d ^ 2 * ‖ψ s‖ ^ 2) := by
        simpa only [localExchangeScreenedRotation, localExchangeScreenedWave, ang, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs] using h
      _ = _ := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hA : exchangeScreenAssignmentAmplitude (θ s) d = 0
        · simp [hA]
        · rw [hRetained d s hA]
  change (∑ d : ι → Bool, ∑ r : ι → Bool, test (output d r) *
    ‖localExchangeScreenedRotation φ θ ψ d r‖ ^ 2) = ∑ s : ι → Bool, test (input s) * ‖ψ s‖ ^ 2
  simp_rw [hBranch]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  calc
    _ = test (input s) * ((∑ d : ι → Bool, exchangeScreenAssignmentAmplitude (θ s) d ^ 2) * ‖ψ s‖ ^ 2) := by
      rw [Finset.sum_mul, Finset.mul_sum]
    _ = _ := by rw [sum_exchangeScreenAssignmentAmplitude_sq, one_mul]

end
end BoseEinstein
