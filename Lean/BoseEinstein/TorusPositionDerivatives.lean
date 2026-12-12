import BoseEinstein.LocalTorusPositionChart
import BoseEinstein.Fourier

/-!
# Chart-independent one-position derivatives of physical waves
-/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped ContDiff

noncomputable section

/-- The multilinear derivative in one particle position on the physical torus. -/
def configurationPositionIteratedDerivative (b : Box) (i : Fin b.particles) (m : ℕ)
    (ψ : Configuration b → ℂ) (X : Configuration b) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ Fin 3 → ℝ) ℂ :=
  iteratedFDeriv ℝ m (fun y ↦ ψ (projectConfiguration b (update (liftConfiguration b X) i y)))
    (liftConfiguration b X i)

theorem projectConfiguration_update (b : Box) (Z : LiftedConfiguration b)
    (i : Fin b.particles) (x : Fin 3 → ℝ) :
    projectConfiguration b (update Z i x) =
      update (projectConfiguration b Z) i (localTorusPositionProject b.side x) := by
  funext j
  change localTorusPositionProject b.side (update Z i x j) =
    update (projectConfiguration b Z) i (localTorusPositionProject b.side x) j
  by_cases hj : j = i
  · subst j
    rw [update_self, update_self]
  · rw [update_of_ne hj, update_of_ne hj]
    rfl

theorem projectConfiguration_update_localPosition (b : Box) (X : Configuration b)
    (i : Fin b.particles) (x : Fin 3 → ℝ) :
    projectConfiguration b (update (liftConfiguration b X) i x) =
      update X i (localTorusPositionProject b.side x) := by
  rw [projectConfiguration_update, project_liftConfiguration]

/-- Each Cartesian representative gives the same one-position derivative.
The two lifted slice functions differ by a constant coordinate translation. -/
theorem iteratedFDeriv_configurationPosition_slice (b : Box) (i : Fin b.particles)
    (m : ℕ) (ψ : Configuration b → ℂ) (Z : LiftedConfiguration b) (x : Fin 3 → ℝ) :
    iteratedFDeriv ℝ m (fun y ↦ ψ (projectConfiguration b (update Z i y))) x =
      configurationPositionIteratedDerivative b i m ψ (projectConfiguration b (update Z i x)) := by
  let X := projectConfiguration b (update Z i x)
  let Y := liftConfiguration b X
  let d : Fin 3 → ℝ := Y i - x
  have hD : localTorusPositionProject b.side d = 0 := by
    rw [show d = Y i - x from rfl, localTorusPositionProject_sub]
    have hYi : localTorusPositionProject b.side (Y i) = X i :=
      congrFun (project_liftConfiguration b X) i
    rw [hYi]
    change projectConfiguration b (update Z i x) i - localTorusPositionProject b.side x = 0
    rw [projectConfiguration_update, update_self, sub_self]
  have hWave : (fun y ↦ ψ (projectConfiguration b (update Z i y))) =
      fun y ↦ ψ (projectConfiguration b (update Y i (y + d))) := by
    funext y
    rw [projectConfiguration_update, show Y = liftConfiguration b X from rfl,
      projectConfiguration_update_localPosition, localTorusPositionProject_add,
      hD, add_zero, show X = projectConfiguration b (update Z i x) from rfl,
      projectConfiguration_update, update_idem]
  change _ = iteratedFDeriv ℝ m (fun y ↦ ψ (projectConfiguration b (update Y i y))) (Y i)
  rw [hWave]
  have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun y ↦ ψ (projectConfiguration b (update Y i y))) m d x
  rwa [show x + d = Y i by dsimp only [d]; abel] at h

private def liftPositionDirection (b : Box) (i : Fin b.particles) :
    (Fin 3 → ℝ) →L[ℝ] LiftedConfiguration b :=
  ContinuousLinearMap.single ℝ (fun _ : Fin b.particles ↦ Fin 3 → ℝ) i

private theorem update_eq_zero_update_add_direction (b : Box) (Z : LiftedConfiguration b)
    (i : Fin b.particles) (x : Fin 3 → ℝ) :
    update Z i x = update Z i 0 + liftPositionDirection b i x := by
  funext j
  change update Z i x j = update Z i 0 j + (Pi.single i x : LiftedConfiguration b) j
  by_cases hj : j = i
  · subst j
    simp
  · simp [update_of_ne hj, Pi.single_eq_of_ne hj]

theorem configurationPositionIteratedDerivative_eq_liftedDerivative (b : Box) (i : Fin b.particles)
    (m : ℕ) (ψ : Configuration b → ℂ)
    (hψ : ContDiff ℝ ∞ (fun Y : LiftedConfiguration b ↦ ψ (projectConfiguration b Y))) (X : Configuration b) :
    configurationPositionIteratedDerivative b i m ψ X =
      (iteratedFDeriv ℝ m (fun Y : LiftedConfiguration b ↦ ψ (projectConfiguration b Y))
        (liftConfiguration b X)).compContinuousLinearMap (fun _ ↦ liftPositionDirection b i) := by
  let Z := liftConfiguration b X
  let w (Y : LiftedConfiguration b) := ψ (projectConfiguration b Y)
  let φ (Y : LiftedConfiguration b) := w (update Z i 0 + Y)
  have hφ : ContDiff ℝ ∞ φ := hψ.comp (contDiff_const.add contDiff_id)
  have hEq : (fun x ↦ ψ (projectConfiguration b (update Z i x))) = φ ∘ liftPositionDirection b i := by
    funext x
    rw [update_eq_zero_update_add_direction]
    rfl
  change iteratedFDeriv ℝ m (fun x ↦ ψ (projectConfiguration b (update Z i x))) (Z i) = _
  rw [hEq, (liftPositionDirection b i).iteratedFDeriv_comp_right hφ (Z i) (by simp)]
  have hφD : iteratedFDeriv ℝ m φ (liftPositionDirection b i (Z i)) = iteratedFDeriv ℝ m w Z := by
    change iteratedFDeriv ℝ m (fun Y ↦ w (update Z i 0 + Y)) (liftPositionDirection b i (Z i)) = _
    rw [iteratedFDeriv_comp_add_left, ← update_eq_zero_update_add_direction, update_eq_self]
  rw [hφD]

theorem measurable_configuration_of_continuous_lift (b : Box) {ψ : Configuration b → ℂ}
    (hψ : Continuous (fun Y : LiftedConfiguration b ↦ ψ (projectConfiguration b Y))) : Measurable ψ := by
  have h := hψ.measurable.comp (measurable_liftConfiguration b)
  simpa only [Function.comp_def, project_liftConfiguration] using h

private theorem continuous_liftedPositionDerivative_norm_sq (b : Box) (i : Fin b.particles)
    (m : ℕ) (ψ : Configuration b → ℂ)
    (hψ : ContDiff ℝ ∞ (fun Y : LiftedConfiguration b ↦ ψ (projectConfiguration b Y))) :
    Continuous (fun Y : LiftedConfiguration b ↦ ‖(iteratedFDeriv ℝ m
      (fun Z : LiftedConfiguration b ↦ ψ (projectConfiguration b Z)) Y).compContinuousLinearMap
        (fun _ ↦ liftPositionDirection b i)‖ ^ 2) := by
  let J := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ) (fun _ : Fin m ↦ liftPositionDirection b i)
  exact (J.continuous.comp (hψ.continuous_iteratedFDeriv (by simp))).norm.pow 2

theorem measurable_configurationPositionIteratedDerivative_norm_sq (b : Box) (i : Fin b.particles)
    (m : ℕ) (ψ : Configuration b → ℂ)
    (hψ : ContDiff ℝ ∞ (fun Y : LiftedConfiguration b ↦ ψ (projectConfiguration b Y))) :
    Measurable (fun X ↦ ‖configurationPositionIteratedDerivative b i m ψ X‖ ^ 2) := by
  simp_rw [configurationPositionIteratedDerivative_eq_liftedDerivative b i m ψ hψ]
  exact (continuous_liftedPositionDerivative_norm_sq b i m ψ hψ).measurable.comp (measurable_liftConfiguration b)

theorem norm_configurationPositionIteratedDerivative_zero (b : Box) (i : Fin b.particles)
    (ψ : Configuration b → ℂ) (X : Configuration b) :
    ‖configurationPositionIteratedDerivative b i 0 ψ X‖ = ‖ψ X‖ := by
  rw [configurationPositionIteratedDerivative, norm_iteratedFDeriv_zero, update_eq_self, project_liftConfiguration]

/-- Smooth lifted waves have integrable torus derivative moments at every
finite order. The lift lies in a bounded fundamental cube. -/
theorem integrable_configurationPositionIteratedDerivative_norm_sq (b : Box) (i : Fin b.particles)
    (m : ℕ) (ψ : Configuration b → ℂ)
    (hψ : ContDiff ℝ ∞ (fun Y : LiftedConfiguration b ↦ ψ (projectConfiguration b Y))) :
    Integrable (fun X ↦ ‖configurationPositionIteratedDerivative b i m ψ X‖ ^ 2) := by
  let J := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ) (fun _ : Fin m ↦ liftPositionDirection b i)
  let F (Y : LiftedConfiguration b) : ℝ :=
    ‖J (iteratedFDeriv ℝ m (fun Z : LiftedConfiguration b ↦ ψ (projectConfiguration b Z)) Y)‖ ^ 2
  let S : Set (LiftedConfiguration b) := univ.pi (fun _ ↦ univ.pi (fun _ ↦ Icc 0 b.side.val))
  have hF : Continuous F := continuous_liftedPositionDerivative_norm_sq b i m ψ hψ
  have hS : IsCompact S := isCompact_univ_pi (fun _ ↦ isCompact_univ_pi (fun _ ↦ isCompact_Icc))
  obtain ⟨C, hC⟩ := (hS.image hF.norm).bddAbove
  have hMem (X : Configuration b) : liftConfiguration b X ∈ S :=
    fun i _ j _ ↦ Ico_subset_Icc_self (liftedCoordinate_mem_Ico b.side (X i j))
  have hBound : Integrable (fun X : Configuration b ↦ F (liftConfiguration b X)) := by
    let _ : IsFiniteMeasure (volume : Measure (Configuration b)) :=
      ⟨by rw [configuration_volume_univ]; exact ENNReal.ofReal_lt_top⟩
    refine (integrable_const C).mono' (hF.measurable.comp (measurable_liftConfiguration b)).aestronglyMeasurable
      (Eventually.of_forall (fun X ↦ ?_))
    exact hC ⟨liftConfiguration b X, hMem X, rfl⟩
  have hEq (X : Configuration b) : ‖configurationPositionIteratedDerivative b i m ψ X‖ ^ 2 =
      F (liftConfiguration b X) := by
    rw [configurationPositionIteratedDerivative_eq_liftedDerivative b i m ψ hψ]
    rfl
  simpa only [hEq] using hBound

end
end BoseEinstein
