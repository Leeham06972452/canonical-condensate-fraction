import BoseEinstein.CanonicalDeletionEndpoint
import BoseEinstein.CanonicalDeletionTerminalCube

/-!
# Physical endpoint comparison on the explicit terminal cubes
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The uniform endpoint mass of a terminal cube in a trimmed site. -/
theorem uniformInsertedRoot_torusTerminalCube (L : SideLength) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (i : Fin 3 → Fin m) (k : Fin 3 → Fin n) {w : ℝ} (hw : 0 ≤ w) (hw₁ : w ≤ 1 / 2) :
    uniformInsertedRoot L (torusTerminalCube L i w k) =
      ENNReal.ofReal ((1 - 2 * w) ^ 3 / ((m : ℝ) ^ 3 * (n : ℝ) ^ 3)) := by
  have hL : 0 < L.val ^ 3 := pow_pos L.property _
  have hm₀ : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hn₀ : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [uniformInsertedRoot, Measure.smul_apply, smul_eq_mul, volume_torusTerminalCube L hm hn i k hw hw₁,
    ← ENNReal.ofReal_inv_of_pos hL, ← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le)]
  congr 1
  rw [torusTerminalCubeWidth, torusMeshWidth]
  field_simp [L.property.ne', hm₀, hn₀]

theorem uniformInsertedRoot_torusTerminalCube_ne_zero (L : SideLength) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (i : Fin 3 → Fin m) (k : Fin 3 → Fin n)
    {w : ℝ} (hw : 0 ≤ w) (hw₁ : w < 1 / 2) :
    uniformInsertedRoot L (torusTerminalCube L i w k) ≠ 0 := by
  rw [uniformInsertedRoot_torusTerminalCube L hm hn i k hw hw₁.le]
  have hMargin : 0 < 1 - 2 * w := by linarith
  exact (ENNReal.ofReal_pos.mpr (div_pos (pow_pos hMargin _)
    (mul_pos (pow_pos (Nat.cast_pos.mpr hm) _) (pow_pos (Nat.cast_pos.mpr hn) _)))).ne'

/-- Bounds between terminal cubes in distinct trimmed sites yield the
corresponding finite-volume physical condensate density bound. -/
theorem canonicalCondensateDensity_ge_of_terminalCubeKernel
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    (root : Fin b.particles) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {w c : ℝ} (hw : 0 ≤ w) (hw₁ : w ≤ 1 / 2) (hc : 0 ≤ c) :
    let μ := uniformInsertedRoot b.side
    let I (i : Fin 3 → Fin m) (k : Fin 3 → Fin n) := torusTerminalCube b.side i w k
    let K (p : Torus b.side × Torus b.side) := canonicalOpenCycleKernel b v T p.1 p.2
    (∀ i j, i ≠ j → ∀ k l, ENNReal.ofReal c * (μ (I i k) * μ (I j l)) ≤
      ∫⁻ p in I i k ×ˢ I j l, K p ∂μ.prod μ) →
    c * ((1 - 2 * w) ^ 6 * (1 - 1 / (m : ℝ) ^ 3)) ≤
      condensateDensity (canonicalOccupationLaw v) b T := by
  intro μ I K hLower
  exact canonicalCondensateDensity_ge_of_terminalKernel b v T hZ root hm hw hw₁ hc I
    (fun i k ↦ measurableSet_torusTerminalCube b.side i w k)
    (fun i ↦ pairwise_disjoint_torusTerminalCube b.side i hw₁)
    (fun i ↦ iUnion_torusTerminalCube_eq_trimmed b.side hn i hw₁)
    hLower

end
end BoseEinstein
