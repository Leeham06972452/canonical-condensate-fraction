import BoseEinstein.TorusPositionDerivatives

/-!
# Real coordinate slices of physical torus waves
-/

namespace BoseEinstein

open Function MeasureTheory
open scoped ContDiff

noncomputable section

/-- A box with a distinguished particle and a specified number of other positions. -/
abbrev localTorusSliceBox (L : SideLength) (n : ℕ) : Box := ⟨n + 1, L⟩

theorem contDiff_configuration_insertPosition (L : SideLength) {n : ℕ}
    (i : Fin (n + 1)) (R : Fin n → Torus L) (ψ : Configuration (localTorusSliceBox L n) → ℂ)
    (hψ : ContDiff ℝ ∞ (fun Y : LiftedConfiguration (localTorusSliceBox L n) ↦
      ψ (projectConfiguration (localTorusSliceBox L n) Y))) :
    ContDiff ℝ ∞ (fun x : Fin 3 → ℝ ↦ ψ (i.insertNth (localTorusPositionProject L x) R)) := by
  let b := localTorusSliceBox L n
  let X : Configuration b := i.insertNth (0 : Torus L) R
  let Z := liftConfiguration b X
  have hProj (x : Fin 3 → ℝ) :
      projectConfiguration b (update Z i x) = (i.insertNth (localTorusPositionProject L x) R : Configuration b) := by
    rw [show Z = liftConfiguration b X from rfl, projectConfiguration_update_localPosition]
    exact Fin.update_insertNth _ _ _ _
  have hSmooth := hψ.comp (contDiff_update (𝕜 := ℝ) ∞ Z i)
  change ContDiff ℝ ∞ (fun x : Fin 3 → ℝ ↦ ψ (projectConfiguration b (update Z i x))) at hSmooth
  simpa only [hProj] using hSmooth

/-- The torus derivative equals the real coordinate derivative of the
lifted slice over any Cartesian cell. -/
theorem iteratedFDeriv_configuration_insertPosition (L : SideLength) {n : ℕ}
    (i : Fin (n + 1)) (R : Fin n → Torus L) (m : ℕ)
    (ψ : Configuration (localTorusSliceBox L n) → ℂ) (x : Fin 3 → ℝ) :
    iteratedFDeriv ℝ m (fun y ↦ ψ (i.insertNth (localTorusPositionProject L y) R)) x =
      configurationPositionIteratedDerivative (localTorusSliceBox L n) i m ψ
        (i.insertNth (localTorusPositionProject L x) R) := by
  let b := localTorusSliceBox L n
  let X : Configuration b := i.insertNth (0 : Torus L) R
  let Z := liftConfiguration b X
  have hProj (y : Fin 3 → ℝ) :
      projectConfiguration b (update Z i y) = (i.insertNth (localTorusPositionProject L y) R : Configuration b) := by
    rw [show Z = liftConfiguration b X from rfl, projectConfiguration_update_localPosition]
    exact Fin.update_insertNth _ _ _ _
  simpa only [hProj] using iteratedFDeriv_configurationPosition_slice b i m ψ Z x

end
end BoseEinstein
