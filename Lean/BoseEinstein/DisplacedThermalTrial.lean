import BoseEinstein.LocalFockRestriction
import BoseEinstein.IdealPartitionBound

/-!
# Occupation amplitudes after a zero-mode displacement

The zero Fourier mode is an oscillator factor in occupation coordinates.
A unitary on this factor preserves every marginal on the excited modes,
including the kinetic energy as a nonnegative quadratic form.
-/

namespace BoseEinstein

open scoped ENNReal InnerProductSpace

noncomputable section

variable {I J : Type*}

@[simp] theorem occupationWaveSlice_observableLift
    (A : OccupationAmplitudes I →L[ℂ] OccupationAmplitudes I)
    (u : OccupationAmplitudes (I × J)) (j : J) :
    occupationWaveSlice (occupationObservableLift A u) j = A (occupationWaveSlice u j) := by
  apply Subtype.ext
  funext i
  simp

/-- Apply a unitary to the first oscillator factor of a joint occupation space. -/
def occupationUnitaryLift (U : OccupationAmplitudes I ≃ₗᵢ[ℂ] OccupationAmplitudes I) :
    OccupationAmplitudes (I × J) ≃ₗᵢ[ℂ] OccupationAmplitudes (I × J) where
  toLinearEquiv :=
    { (occupationObservableLift (J := J) U.toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap with
      invFun := occupationObservableLift U.symm.toContinuousLinearEquiv.toContinuousLinearMap
      left_inv := by
        intro u
        apply Subtype.ext
        funext q
        change occupationObservableLift U.symm.toContinuousLinearEquiv.toContinuousLinearMap
          (occupationObservableLift U.toContinuousLinearEquiv.toContinuousLinearMap u) q = u q
        rw [occupationObservableLift_apply, occupationWaveSlice_observableLift]
        change U.symm (U (occupationWaveSlice u q.2)) q.1 = u q
        rw [U.symm_apply_apply]
        rfl
      right_inv := by
        intro u
        apply Subtype.ext
        funext q
        change occupationObservableLift U.toContinuousLinearEquiv.toContinuousLinearMap
          (occupationObservableLift U.symm.toContinuousLinearEquiv.toContinuousLinearMap u) q = u q
        rw [occupationObservableLift_apply, occupationWaveSlice_observableLift]
        change U (U.symm (occupationWaveSlice u q.2)) q.1 = u q
        rw [U.apply_symm_apply]
        rfl }
  norm_map' := by
    intro u
    have h := hasSum_occupationWaveSliceWeight
      (occupationObservableLift (J := J) U.toContinuousLinearEquiv.toContinuousLinearMap u)
    have hWeight (j : J) : occupationWaveSliceWeight
        (occupationObservableLift U.toContinuousLinearEquiv.toContinuousLinearMap u) j =
        occupationWaveSliceWeight u j := by
      unfold occupationWaveSliceWeight
      rw [occupationWaveSlice_observableLift]
      exact congrArg (· ^ 2) (U.norm_map _)
    have hsq := (h.congr_fun (fun j ↦ (hWeight j).symm)).unique (hasSum_occupationWaveSliceWeight u)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

@[simp] theorem occupationWaveSlice_unitaryLift
    (U : OccupationAmplitudes I ≃ₗᵢ[ℂ] OccupationAmplitudes I)
    (u : OccupationAmplitudes (I × J)) (j : J) :
    occupationWaveSlice (occupationUnitaryLift U u) j = U (occupationWaveSlice u j) :=
  occupationWaveSlice_observableLift _ _ _

@[simp] theorem occupationWaveSliceWeight_unitaryLift
    (U : OccupationAmplitudes I ≃ₗᵢ[ℂ] OccupationAmplitudes I)
    (u : OccupationAmplitudes (I × J)) (j : J) :
    occupationWaveSliceWeight (occupationUnitaryLift U u) j = occupationWaveSliceWeight u j := by
  simp [occupationWaveSliceWeight]

/-- The expectation of an observable diagonal in the exterior occupation. -/
def occupationExteriorExpectation (e : J → ℝ≥0∞) (u : OccupationAmplitudes (I × J)) : ℝ≥0∞ :=
  ∑' j, e j * ENNReal.ofReal (occupationWaveSliceWeight u j)

@[simp] theorem occupationExteriorExpectation_unitaryLift (e : J → ℝ≥0∞)
    (U : OccupationAmplitudes I ≃ₗᵢ[ℂ] OccupationAmplitudes I)
    (u : OccupationAmplitudes (I × J)) :
    occupationExteriorExpectation e (occupationUnitaryLift U u) = occupationExteriorExpectation e u := by
  simp [occupationExteriorExpectation]

/-- Coordinates of the nonzero Fourier modes, with finite occupation support. -/
abbrev ExcitedOccupation := {k : Mode // k ≠ 0} →₀ ℕ

/-- Reassemble a mode configuration from its zero-mode occupation and its
excited occupations. -/
def joinZeroModeCounts (n : ℕ) (a : ExcitedOccupation) : Mode →₀ ℕ := by
  classical
  exact Finsupp.single 0 n + a.extendDomain

@[simp] theorem joinZeroModeCounts_zero (n : ℕ) (a : ExcitedOccupation) :
    joinZeroModeCounts n a 0 = n := by
  classical
  simp [joinZeroModeCounts, Finsupp.extendDomain_apply]

@[simp] theorem joinZeroModeCounts_excited (n : ℕ) (a : ExcitedOccupation)
    (k : {k : Mode // k ≠ 0}) : joinZeroModeCounts n a k.val = a k := by
  classical
  simp [joinZeroModeCounts, Finsupp.extendDomain_apply, k.property]

/-- Physical Fock occupations split into the zero-mode oscillator and all
remaining Fourier occupations. -/
def grandOccupationZeroModeEquiv : (Σ n : ℕ, Occupation n) ≃ ℕ × ExcitedOccupation where
  toFun x := (x.2.counts 0, x.2.counts.subtypeDomain (· ≠ 0))
  invFun x := ⟨(joinZeroModeCounts x.1 x.2).sum (fun _ n ↦ n),
    ⟨joinZeroModeCounts x.1 x.2, rfl⟩⟩
  left_inv x := by
    obtain ⟨n, a⟩ := x
    have h : joinZeroModeCounts (a.counts 0) (a.counts.subtypeDomain (· ≠ 0)) = a.counts := by
      ext k
      by_cases hk : k = 0
      · subst k
        exact joinZeroModeCounts_zero _ _
      · exact joinZeroModeCounts_excited _ _ ⟨k, hk⟩
    change (fun c : Mode →₀ ℕ ↦ (⟨c.sum (fun _ j ↦ j), ⟨c, rfl⟩⟩ : Σ n : ℕ, Occupation n))
      (joinZeroModeCounts (a.counts 0) (a.counts.subtypeDomain (· ≠ 0))) = ⟨n, a⟩
    rw [h]
    obtain ⟨c, hc⟩ := a
    subst n
    rfl
  right_inv x := by
    apply Prod.ext
    · exact joinZeroModeCounts_zero _ _
    · change (joinZeroModeCounts x.1 x.2).subtypeDomain (· ≠ 0) = x.2
      ext k
      exact joinZeroModeCounts_excited _ _ k

@[simp] theorem grandOccupationZeroModeEquiv_symm_counts (x : ℕ × ExcitedOccupation) :
    (grandOccupationZeroModeEquiv.symm x).2.counts = joinZeroModeCounts x.1 x.2 := rfl

/-- The kinetic energy in the excited occupations. -/
def excitedOccupationKineticEnergy (L : SideLength) (a : ExcitedOccupation) : ℝ :=
  a.sum (fun k n ↦ (n : ℝ) * momentumNorm L k.val ^ 2)

theorem excitedOccupationKineticEnergy_nonneg (L : SideLength) (a : ExcitedOccupation) :
    0 ≤ excitedOccupationKineticEnergy L a :=
  Finset.sum_nonneg (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

theorem occupationKineticEnergy_zeroModeEquiv (L : SideLength) (x : ℕ × ExcitedOccupation) :
    occupationKineticEnergy L (grandOccupationZeroModeEquiv.symm x).2 =
      excitedOccupationKineticEnergy L x.2 := by
  classical
  rw [occupationKineticEnergy_eq_sum]
  change (joinZeroModeCounts x.1 x.2).sum (fun k n ↦ (n : ℝ) * momentumNorm L k ^ 2) = _
  rw [joinZeroModeCounts, Finsupp.sum_add_index]
  · rw [Finsupp.sum_single_index (by simp), momentumNorm_zero, zero_pow (by decide), mul_zero,
      zero_add, Finsupp.extendDomain_eq_embDomain_subtype, Finsupp.sum_embDomain]
    rfl
  · simp
  · intro k _ a b
    push_cast
    ring

/-- Kinetic expectation of a Fock wave, in split occupation coordinates. -/
def splitOccupationKineticExpectation (L : SideLength)
    (u : OccupationAmplitudes (ℕ × ExcitedOccupation)) : ℝ≥0∞ :=
  occupationExteriorExpectation (fun a ↦ ENNReal.ofReal (excitedOccupationKineticEnergy L a)) u

/-- In particular, the Weyl unitary on the constant orbital leaves the
kinetic quadratic form unchanged, including its finiteness domain. -/
@[simp] theorem splitOccupationKineticExpectation_unitaryLift (L : SideLength)
    (U : OccupationAmplitudes ℕ ≃ₗᵢ[ℂ] OccupationAmplitudes ℕ)
    (u : OccupationAmplitudes (ℕ × ExcitedOccupation)) :
    splitOccupationKineticExpectation L (occupationUnitaryLift U u) =
      splitOccupationKineticExpectation L u :=
  occupationExteriorExpectation_unitaryLift _ _ _

end

end BoseEinstein
