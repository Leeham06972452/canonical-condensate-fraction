import BoseEinstein.ScatteringTrialPhysicalForms
import BoseEinstein.ScatteringTrialKineticAssemblyIMS
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Kinetic polarization against an occupation wave

The test need only be smooth in the chosen physical form. The occupation
wave is a finite sum of labelled Fourier waves with the same free energy,
so the polarized kinetic form is its free energy times the overlap.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace
open private occupationRepresentative occupationRepresentative_contDiff from BoseEinstein.ScatteringTrialPhysicalForms

noncomputable section

private theorem coordinateDerivative_occupationRepresentative (b : Box) (a : Occupation b.particles)
    (p : Direction b) (X : Configuration b) :
    coordinateDerivative b (occupationRepresentative b a) p X =
      occupationNormalization a * ∑ k : AssignmentFiber a, kineticFactor b k.val p * configurationWave b k.val X := by
  classical
  let Y := liftConfiguration b X
  let e : LiftedConfiguration b := Pi.single p.1 (Pi.single p.2 1)
  let W (k : AssignmentFiber a) (Z : LiftedConfiguration b) := configurationWave b k.val (projectConfiguration b Z)
  have hD (k : AssignmentFiber a) : DifferentiableAt ℝ (W k) Y :=
    ((contDiff_configurationWave_lift b k.val).differentiable (by simp)) Y
  have hS : HasFDerivAt (fun Z : LiftedConfiguration b ↦ ∑ k : AssignmentFiber a, W k Z)
      (∑ k : AssignmentFiber a, fderiv ℝ (W k) Y) Y :=
    HasFDerivAt.fun_sum (fun k _ ↦ (hD k).hasFDerivAt)
  rw [coordinateDerivative]
  change fderiv ℝ (fun Z ↦ occupationNormalization a * ∑ k : AssignmentFiber a, W k Z) Y e = _
  rw [(hS.const_mul (occupationNormalization a)).fderiv, smul_apply, smul_eq_mul]
  simp only [sum_apply, W, Y]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact coordinateDerivative_configurationWave b k.val p X

private theorem smoothTest_pairing_wave_integrable (b : Box) (k : ModeAssignment b.particles)
    {F : Configuration b → ℂ} (hF : MemLp F 2 (volume : Measure (Configuration b))) :
    Integrable (fun X ↦ conj (configurationWave b k X) * F X) (volume : Measure (Configuration b)) := by
  have hW : MemLp (configurationWave b k) 2 (volume : Measure (Configuration b)) :=
    (Lp.memLp (configurationFourierBasis b k)).ae_eq (configurationFourierBasis_ae_eq b k)
  have hConj : MemLp (fun X ↦ conj (configurationWave b k X)) 2 (volume : Measure (Configuration b)) := by
    refine hW.mono (continuous_star.comp_aestronglyMeasurable hW.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x ↦ (Complex.norm_conj _).le
  exact hConj.integrable_mul hF

private theorem smoothTest_pairing_wave_derivative (b : Box) (v : Interaction) (η : SmoothTest b v)
    (k : ModeAssignment b.particles) (p : Direction b) :
    (∫ X, conj (configurationWave b k X) * coordinateDerivative b η.toFun p X) =
      kineticFactor b k p * ∫ X, conj (configurationWave b k X) * η.toFun X := by
  rw [← repr_configurationFourierBasis_toLp b k (η.partial_memLp p),
    ← repr_configurationFourierBasis_toLp b k η.memLp]
  exact η.repr_jet_derivative p k

/-- Integration by parts of the physical kinetic pairing with one
occupation wave, for an arbitrary smooth admissible test. -/
theorem scatteringTrial_occupationKineticPairing (b : Box) (v : Interaction) (a : Occupation b.particles)
    (η : SmoothTest b v) :
    (∑ p : Direction b, ∫ X, conj (coordinateDerivative b (occupationRepresentative b a) p X) *
      coordinateDerivative b η.toFun p X) =
      (occupationKineticEnergy b.side a : ℂ) *
        ∫ X, conj (occupationRepresentative b a X) * η.toFun X := by
  classical
  let W (j : AssignmentFiber a) := configurationWave b j.val
  let A (j : AssignmentFiber a) := ∫ X, conj (W j X) * η.toFun X
  let z := conj (occupationNormalization a)
  let K (p : Direction b) (j : AssignmentFiber a) := kineticFactor b j.val p
  have hRow (p : Direction b) :
      (∫ X, conj (coordinateDerivative b (occupationRepresentative b a) p X) *
        coordinateDerivative b η.toFun p X) =
        z * ∑ j : AssignmentFiber a, (‖K p j‖ ^ 2 : ℝ) * A j := by
    calc
      _ = ∫ X, z * ∑ j : AssignmentFiber a, conj (K p j) *
          (conj (W j X) * coordinateDerivative b η.toFun p X) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun X ↦ by
          change conj (coordinateDerivative b (occupationRepresentative b a) p X) * coordinateDerivative b η.toFun p X =
            z * ∑ j : AssignmentFiber a, conj (K p j) * (conj (W j X) * coordinateDerivative b η.toFun p X)
          rw [coordinateDerivative_occupationRepresentative, map_mul, map_sum, mul_assoc, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl (fun j _ ↦ by simp only [K, W, map_mul, mul_assoc])
      _ = z * ∑ j : AssignmentFiber a, conj (K p j) *
          (K p j * A j) := by
        rw [integral_const_mul, integral_finsetSum _ (fun j _ ↦
          (smoothTest_pairing_wave_integrable b j.val (η.partial_memLp p)).const_mul (conj (K p j)))]
        congr 1
        exact Finset.sum_congr rfl (fun j _ ↦ by
          rw [integral_const_mul, smoothTest_pairing_wave_derivative b v η j.val p])
      _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hK (j : AssignmentFiber a) : (∑ p : Direction b, ‖K p j‖ ^ 2) = occupationKineticEnergy b.side a := by
    simpa only [K, norm_smul, (configurationFourierBasis b).orthonormal.norm_eq_one j.val, mul_one, j.property]
      using configurationFourierBasis_kineticEnergy b j.val
  have hOverlap : (∫ X, conj (occupationRepresentative b a X) * η.toFun X) = z * ∑ j : AssignmentFiber a, A j := by
    calc
      _ = ∫ X, z * ∑ j : AssignmentFiber a, conj (W j X) * η.toFun X := by
        apply integral_congr_ae
        exact Eventually.of_forall fun X ↦ by
          change conj (occupationNormalization a * ∑ j : AssignmentFiber a, W j X) * η.toFun X =
            z * ∑ j : AssignmentFiber a, conj (W j X) * η.toFun X
          rw [map_mul, map_sum, mul_assoc, Finset.sum_mul]
      _ = _ := by rw [integral_const_mul, integral_finsetSum _ (fun j _ ↦ smoothTest_pairing_wave_integrable b j.val η.memLp)]
  simp_rw [hRow]
  rw [hOverlap, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Complex.ofReal_sum, hK, ← Finset.mul_sum]
  ring

end
end BoseEinstein
