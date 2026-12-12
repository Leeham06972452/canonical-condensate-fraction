import BoseEinstein.CanonicalCloseChainLimit
import BoseEinstein.HardSphereFactorialDomination

/-!
# Uniform continuous-time chain exclusion for the dilute canonical gas
-/

namespace BoseEinstein

open MeasureTheory Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology

noncomputable section

/-- The chance of a close chain of distinct particles at some time on
the physical half-period goes to zero uniformly over dilute boxes. -/
theorem eventually_uniform_hardSphereCloseChainDuring_small
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D ε : ℝ}
    (hD : 0 < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (b : Box) (z : Torus b.side), 20 * a.val ≤ b.side.val →
      1 ≤ b.side.val → (b.particles : ℝ) ≤ D * b.volume →
      (canonicalHalfPathMeasure b (.hardSphere a) T).real
        (canonicalCloseChainDuring b z a.val (6 * a.val) (3 * a.val) n) < ε := by
  obtain ⟨C, hC, hFactor⟩ := exists_uniform_hardSphereHalfFactorialDomination a T hD hDilute
  filter_upwards [eventually_uniform_canonicalHardSphereCloseChainDuring_small a T hC hε] with n hn
  intro b z hSide hL hN
  have hZ : 0 < interactionPartitionFunction b (.hardSphere a) T :=
    hardSpherePartitionFunction_pos_of_dilute_density b a T hDilute hSide hN
  exact hn b z hZ (by simpa only [pow_one] using hFactor b hSide hL hN 1)
    (hFactor b hSide hL hN (n + 1))

end
end BoseEinstein
