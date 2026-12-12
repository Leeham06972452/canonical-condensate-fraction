import BoseEinstein.SparseFieldTiltedStationarity

/-! # The vacuum contributes no coarse particle density -/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

theorem canonicalStaticFieldCutOneBodyDensity_eq_zero_of_particles_eq_zero
    {b : Box} (h : b.particles = 0) (v : Interaction) (T : Temperature)
    (f : Torus b.side → ℝ) (s : ℝ) :
    canonicalStaticFieldCutOneBodyDensity b v T f s = 0 := by
  have : IsEmpty (Fin b.particles) := ⟨fun i ↦ by have := i.isLt; omega⟩
  funext x
  simp [canonicalStaticFieldCutOneBodyDensity]

end BoseEinstein
