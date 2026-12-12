import BoseEinstein.OccupationBasis
import BoseEinstein.CuttingTranslations

/-!
# Translation of the physical occupation basis
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section

/-- The momentum character on the physical torus. -/
def physicalMomentumCharacter (L : SideLength) (k : Mode) (z : Torus L) : ℂ :=
  ∏ j, fourier (k j) (z j)

theorem physicalMomentumCharacter_eq_unit (L : SideLength) (k : Mode) (z : Torus L) :
    physicalMomentumCharacter L k z =
      UnitAddTorus.mFourier k (fun j ↦ circleToUnit L (z j)) := by
  simp only [physicalMomentumCharacter, UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_circleToUnit]

theorem physicalMomentumCharacter_add_position (L : SideLength) (k : Mode) (x y : Torus L) :
    physicalMomentumCharacter L k (x + y) =
      physicalMomentumCharacter L k x * physicalMomentumCharacter L k y := by
  simp only [physicalMomentumCharacter, Pi.add_apply, fourier_apply, zsmul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

theorem physicalMomentumCharacter_sum {ι : Type*} (L : SideLength) (s : Finset ι)
    (k : ι → Mode) (z : Torus L) :
    physicalMomentumCharacter L (∑ i ∈ s, k i) z =
      ∏ i ∈ s, physicalMomentumCharacter L (k i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [physicalMomentumCharacter]
  | insert i s hi hs =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ← hs]
    simp only [physicalMomentumCharacter, Pi.add_apply, fourier_add, Finset.prod_mul_distrib]

/-- Total integer momentum of a number-basis vector. -/
def occupationTotalMomentum {N : ℕ} (n : Occupation N) : Mode :=
  n.counts.sum (fun k j ↦ j • k)

private theorem multiset_momentum_sum (s : Multiset Mode) :
    s.toFinsupp.sum (fun k j ↦ j • k) = s.sum := by
  classical
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.toFinsupp_zero, Finsupp.sum_zero_index, Multiset.sum_zero]
  | cons k s hs =>
    have he : (Finsupp.single k 1).sum (fun k (j : ℕ) ↦ j • k) = k := by
      rw [Finsupp.sum_single_index (show (0 : ℕ) • k = 0 from zero_nsmul k), one_nsmul]
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Finsupp.sum_add_index]
    · rw [Multiset.toFinsupp_singleton, he, hs, Multiset.sum_add, Multiset.sum_singleton]
    · exact fun _ _ ↦ zero_nsmul _
    · exact fun k _ a b ↦ add_nsmul k a b

theorem occupationTotalMomentum_assignment {N : ℕ} (k : ModeAssignment N) :
    occupationTotalMomentum (assignmentOccupation k) = ∑ i, k i := by
  classical
  change (List.ofFn k : Multiset Mode).toFinsupp.sum (fun k n ↦ n • k) = _
  rw [multiset_momentum_sum]
  exact List.sum_ofFn

private theorem configurationWave_translate (b : Box) (z : Torus b.side)
    (k : ModeAssignment b.particles) (X : Configuration b) :
    configurationWave b k (fun i ↦ X i + z) =
      physicalMomentumCharacter b.side (∑ i, k i) z * configurationWave b k X := by
  have h (p : Direction b) : fourier (k p.1 p.2) ((X p.1 + z) p.2) =
      fourier (k p.1 p.2) (X p.1 p.2) * fourier (k p.1 p.2) (z p.2) := by
    simp only [Pi.add_apply, fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  rw [physicalMomentumCharacter_sum b.side Finset.univ k z]
  simp only [configurationWave_apply, h, Finset.prod_mul_distrib]
  have hp : ∏ p : Direction b, fourier (k p.1 p.2) (z p.2) =
      ∏ i, physicalMomentumCharacter b.side (k i) z := by
    exact (Fintype.prod_prod_type (fun p : Direction b ↦ fourier (k p.1 p.2) (z p.2)))
  rw [hp]
  ring

/-- Common translation acts diagonally on the labelled Fourier basis. -/
theorem cuttingTranslationL2_configurationFourierBasis (b : Box) (z : Torus b.side)
    (k : ModeAssignment b.particles) :
    cuttingTranslationL2 b z (configurationFourierBasis b k) =
      physicalMomentumCharacter b.side (∑ i, k i) z • configurationFourierBasis b k := by
  let _ := configurationVolume_isAddHaarMeasure b
  let T (X : Configuration b) := X + (fun _ ↦ z)
  have hT : MeasurePreserving T (volume : Measure (Configuration b)) volume :=
    measurePreserving_add_right _ _
  apply Lp.ext
  filter_upwards [cuttingTranslationL2_ae b z (configurationFourierBasis b k),
    hT.quasiMeasurePreserving.ae (configurationFourierBasis_ae_eq b k),
    configurationFourierBasis_ae_eq b k,
    Lp.coeFn_smul (physicalMomentumCharacter b.side (∑ i, k i) z)
      (configurationFourierBasis b k)] with X h₁ h₂ h₃ h₄
  rw [h₁, h₄]
  change configurationFourierBasis b k (T X) =
    physicalMomentumCharacter b.side (∑ i, k i) z * configurationFourierBasis b k X
  rw [h₂, h₃]
  exact configurationWave_translate b z k X

/-- The physical bosonic plane-wave occupation vector carries the total
momentum character under common translation. -/
theorem cuttingTranslationL2_occupationWave (b : Box) (z : Torus b.side)
    (n : Occupation b.particles) :
    cuttingTranslationL2 b z (occupationWave b n) =
      physicalMomentumCharacter b.side (occupationTotalMomentum n) z • occupationWave b n := by
  have h (k : AssignmentFiber n) : (∑ i, k.val i) = occupationTotalMomentum n := by
    rw [← occupationTotalMomentum_assignment, k.property]
  unfold occupationWave
  simp_rw [map_smul, map_sum, cuttingTranslationL2_configurationFourierBasis, h]
  rw [← Finset.smul_sum, smul_comm]

end
end BoseEinstein
