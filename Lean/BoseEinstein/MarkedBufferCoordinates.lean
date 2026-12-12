import BoseEinstein.HardSphereBufferedTrace
import OAI.Analysis.HardSphere.Geometry.JoinConfiguration

/-!
# Coordinates and heat packets for the marked labels of a buffer
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

private theorem mergeSingletonBath_last_eq_snoc (b : Box) (m : ℕ)
    (x : Torus b.side) (Y : Configuration (b.withParticles m)) :
    mergeSingletonBath b m (Fin.last m) (x, Y) = Fin.snoc Y x := by
  funext i
  induction i using Fin.lastCases with
  | last => rw [mergeSingletonBath_root, Fin.snoc_last]
  | cast i =>
    have hi : singletonLabelSplit (Fin.last m) (.inl i) = i.castSucc := by
      simp [singletonLabelSplit]
      rfl
    rw [← hi, mergeSingletonBath_bath, hi, Fin.snoc_castSucc]

/-- Inserting the last marked label agrees with joining all the marked
coordinates to the bath in their original order. -/
theorem mergeSingletonBath_last_joinConfiguration (b : Box) (m k : ℕ)
    (Y : Configuration (b.withParticles m)) (z : Configuration (b.withParticles (k + 1))) :
    mergeSingletonBath b (m + k) (Fin.last (m + k))
      (z (Fin.last k), joinConfiguration m k b.side (Y, Fin.init z)) =
      joinConfiguration m (k + 1) b.side (Y, z) := by
  rw [mergeSingletonBath_last_eq_snoc]
  funext i
  refine Fin.addCases (m := m) (n := k + 1) ?_ ?_ i
  · intro i
    have hi : Fin.castAdd (k + 1) i = (Fin.castAdd k i).castSucc := rfl
    rw [show joinConfiguration m (k + 1) b.side (Y, z) (Fin.castAdd (k + 1) i) = Y i from Fin.addCases_left ..,
      hi, Fin.snoc_castSucc]
    exact Fin.addCases_left ..
  · intro i
    induction i using Fin.lastCases with
    | last =>
      rw [show joinConfiguration m (k + 1) b.side (Y, z) (Fin.natAdd m (Fin.last k)) = z (Fin.last k) from
        Fin.addCases_right ..]
      exact Fin.snoc_last ..
    | cast i =>
      rw [show joinConfiguration m (k + 1) b.side (Y, z) (Fin.natAdd m i.castSucc) = z i.castSucc from
        Fin.addCases_right .., show Fin.natAdd m i.castSucc = (Fin.natAdd m i).castSucc from rfl, Fin.snoc_castSucc]
      exact Fin.addCases_right ..

theorem measurePreserving_markedLast_split (b : Box) (k : ℕ) :
    MeasurePreserving (fun z : Configuration (b.withParticles (k + 1)) ↦ (z (Fin.last k), Fin.init z))
      volume ((volume : Measure (Torus b.side)).prod (volume : Measure (Configuration (b.withParticles k)))) := by
  have h := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ Torus b.side) (Fin.last k)
  convert h using 1
  funext z
  apply Prod.ext
  · rfl
  · funext i
    change z i.castSucc = z ((Fin.last k).succAbove i)
    rw [Fin.succAbove_last_apply]

/-- The product of the scalar one-particle heat packets on the marked labels. -/
def freeMarkedHeatWave (b : Box) (t : ℝ) (x z : Configuration b) : ℂ :=
  ∏ i, ((freeTorusHeatKernel b.side t (x i) (z i)).toReal : ℂ)

theorem freeMarkedHeatWave_eq_endpointKernel (b : Box) (t : ℝ) (x z : Configuration b) :
    freeMarkedHeatWave b t x z = ((bridgeEndpointKernel b t (fun _ ↦ 1) (x, z)).toReal : ℂ) := by
  rw [bridgeEndpointKernel_const_one_eq_prod, ENNReal.toReal_prod, Complex.ofReal_prod]
  rfl

theorem measurable_freeMarkedHeatWave (b : Box) (t : ℝ) :
    Measurable (fun p : LabelledEndpoints b ↦ freeMarkedHeatWave b t p.1 p.2) := by
  simp only [freeMarkedHeatWave_eq_endpointKernel]
  exact Complex.continuous_ofReal.measurable.comp
    (measurable_bridgeEndpointKernel b t (w := fun _ ↦ 1) measurable_const).ennreal_toReal

theorem freeMarkedHeatWave_bounded (b : Box) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x z, ‖freeMarkedHeatWave b t x z‖ ≤ C := by
  obtain ⟨C, hC, hB⟩ := bridgeEndpointKernel_bounded b ht (fun _ ↦ le_rfl (a := (1 : ℝ≥0∞)))
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun x z ↦ ?_⟩
  rw [freeMarkedHeatWave_eq_endpointKernel, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono hC (hB (x, z))

theorem freeMarkedHeatWave_split_last (b : Box) (t : ℝ) (k : ℕ)
    (x z : Configuration (b.withParticles (k + 1))) :
    freeMarkedHeatWave (b.withParticles (k + 1)) t x z =
      freeMarkedHeatWave (b.withParticles k) t (Fin.init x) (Fin.init z) *
        ((freeTorusHeatKernel b.side t (x (Fin.last k)) (z (Fin.last k))).toReal : ℂ) := by
  unfold freeMarkedHeatWave
  exact Fin.prod_univ_castSucc _

theorem sqrt_markedDescFactorial_succ (m k : ℕ) :
    Real.sqrt ((m + (k + 1)).descFactorial (k + 1) : ℝ) =
      Real.sqrt ((m + k).descFactorial k : ℝ) * Real.sqrt ((m + k + 1 : ℕ) : ℝ) := by
  rw [← Nat.add_assoc, Nat.succ_descFactorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_comm]

end
end BoseEinstein
