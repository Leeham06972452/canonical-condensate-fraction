import BoseEinstein.FourierAffineDerivative

/-!
# Coordinate slices of normalized physical Fourier waves
-/

namespace BoseEinstein

open Filter Function
open scoped ContDiff

noncomputable section

/-- The phase variation in one particle coordinate. -/
def localFourierCoordinatePhase (b : Box) (k : ModeAssignment b.particles) (i : Fin b.particles) :
    (Fin 3 → ℝ) →L[ℝ] ℂ :=
  ∑ j : Fin 3, kineticFactor b k (i, j) •
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ)

theorem localFourierCoordinatePhase_apply (b : Box) (k : ModeAssignment b.particles)
    (i : Fin b.particles) (x : Fin 3 → ℝ) :
    localFourierCoordinatePhase b k i x =
      ∑ j : Fin 3, kineticFactor b k (i, j) * (x j : ℂ) := by
  simp only [localFourierCoordinatePhase, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul]

theorem localFourierCoordinatePhase_single (b : Box) (k : ModeAssignment b.particles)
    (i : Fin b.particles) (j : Fin 3) :
    localFourierCoordinatePhase b k i (Pi.single j (1 : ℝ)) = kineticFactor b k (i, j) := by
  rw [localFourierCoordinatePhase_apply, Finset.sum_eq_single j]
  · simp
  · intro q _ hq
    simp [Pi.single_eq_of_ne hq]
  · simp

private theorem liftedFourierPhase_singlePosition (b : Box) (k : ModeAssignment b.particles)
    (i : Fin b.particles) (x : Fin 3 → ℝ) :
    liftedFourierPhase b k (Pi.single i x) = localFourierCoordinatePhase b k i x := by
  rw [liftedFourierPhase_apply, Fintype.sum_prod_type, localFourierCoordinatePhase_apply,
    Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem liftedFourierPhase_update (b : Box) (k : ModeAssignment b.particles)
    (Z : LiftedConfiguration b) (i : Fin b.particles) (x : Fin 3 → ℝ) :
    liftedFourierPhase b k (update Z i x) =
      localFourierCoordinatePhase b k i x + liftedFourierPhase b k (update Z i 0) := by
  have hEq : update Z i x = Pi.single i x + update Z i 0 := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [update_of_ne hj, Pi.single_eq_of_ne hj]
  rw [hEq, map_add, liftedFourierPhase_singlePosition]

theorem contDiff_configurationWave_lift (b : Box) (k : ModeAssignment b.particles) :
    ContDiff ℝ ∞ (fun Z : LiftedConfiguration b ↦ configurationWave b k (projectConfiguration b Z)) := by
  simp_rw [configurationWave_projectConfiguration]
  exact contDiff_const.mul ((liftedFourierPhase b k).contDiff.cexp)

theorem contDiff_configurationWave_slice (b : Box) (k : ModeAssignment b.particles)
    (Z : LiftedConfiguration b) (i : Fin b.particles) :
    ContDiff ℝ ∞ (fun x ↦ configurationWave b k (projectConfiguration b (update Z i x))) :=
  (contDiff_configurationWave_lift b k).comp (contDiff_update ∞ Z i)

/-- An iterated one-position derivative of a normalized Fourier wave
multiplies the wave by the phase in every derivative direction. -/
theorem iteratedFDeriv_configurationWave_slice (b : Box) (k : ModeAssignment b.particles)
    (Z : LiftedConfiguration b) (i : Fin b.particles) (m : ℕ) (x : Fin 3 → ℝ) (v : Fin m → Fin 3 → ℝ) :
    iteratedFDeriv ℝ m (fun y ↦ configurationWave b k (projectConfiguration b (update Z i y))) x
      v = (∏ t, localFourierCoordinatePhase b k i (v t)) *
        configurationWave b k (projectConfiguration b (update Z i x)) := by
  let c : ℂ := ((Real.sqrt (b.volume ^ b.particles))⁻¹ : ℝ)
  let L := localFourierCoordinatePhase b k i
  let a := liftedFourierPhase b k (update Z i 0)
  let ψ (y : Fin 3 → ℝ) := Complex.exp (L y + a)
  have hWave (y : Fin 3 → ℝ) : configurationWave b k (projectConfiguration b (update Z i y)) =
      c • ψ y := by
    rw [configurationWave_projectConfiguration, liftedFourierPhase_update]
    rfl
  have hψ : ContDiff ℝ ∞ ψ := (L.contDiff.add contDiff_const).cexp
  simp_rw [hWave]
  rw [iteratedFDeriv_const_smul_apply' ((hψ.of_le (by simp)).contDiffAt), smul_apply]
  change c * (iteratedFDeriv ℝ m (fun y ↦ Complex.exp (L y + a)) x v) =
    (∏ t, L (v t)) * (c * ψ x)
  rw [iteratedFDeriv_complex_affine_phase]
  dsimp only [ψ]
  ring

/-- Each Cartesian direction contributes its physical momentum multiplier. -/
theorem iteratedFDeriv_configurationWave_slice_coordinates (b : Box) (k : ModeAssignment b.particles)
    (Z : LiftedConfiguration b) (i : Fin b.particles) (m : ℕ) (x : Fin 3 → ℝ) (j : Fin m → Fin 3) :
    iteratedFDeriv ℝ m (fun y ↦ configurationWave b k (projectConfiguration b (update Z i y))) x
      (fun t ↦ Pi.single (j t) (1 : ℝ)) =
      (∏ t, kineticFactor b k (i, j t)) * configurationWave b k (projectConfiguration b (update Z i x)) := by
  rw [iteratedFDeriv_configurationWave_slice]
  simp only [localFourierCoordinatePhase_single]

end
end BoseEinstein
