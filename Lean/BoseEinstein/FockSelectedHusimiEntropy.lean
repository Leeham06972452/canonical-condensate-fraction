import BoseEinstein.FockHusimiSpectralCost
import BoseEinstein.FockSelectedHusimiIdealReference
import BoseEinstein.CountablePOVMReferenceSupport
import BoseEinstein.RelativeEntropyReadout
import BoseEinstein.LocalStateWeylThermalReference

/-!
# Actual Fock Husimi relative entropy from the ideal free-energy defect
-/

namespace BoseEinstein

open MeasureTheory InformationTheory Filter Set
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

open private measurable_geometricHusimiProductDensity from BoseEinstein.FiniteHusimiGeometricReference

variable {L : SideLength} {v : Interaction}

private theorem FockSpectralTrial.selectedHusimiMeasure_ac_volume (s : FockSpectralTrial L v) (S : Finset Mode) :
    s.selectedHusimiMeasure S ≪ volume := by
  apply Measure.absolutelyContinuous_sum_left
  intro n
  split
  · exact (withDensity_absolutelyContinuous _ _).smul_left _
  · exact Measure.AbsolutelyContinuous.zero _

private theorem volume_ac_geometricHusimiProduct {J : Type*} [Fintype J]
    (p : J → unitInterval) (hp : ∀ j, 0 < (p j : ℝ)) :
    volume ≪ geometricHusimiProduct p := by
  rw [geometricHusimiProduct_eq_withDensity p hp]
  refine withDensity_absolutelyContinuous' (measurable_geometricHusimiProductDensity p).ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun z ↦ ENNReal.ofReal_ne_zero_iff.mpr ?_)
  exact Finset.prod_pos (fun j _ ↦ mul_pos (div_pos (hp j) Real.pi_pos) (Real.exp_pos _))

theorem FockSpectralTrial.idealEntropyDefect_nonneg
    (s : FockSpectralTrial L v) (T : Temperature) (hE : Summable s.weightedSectorEnergy)
    (g : Mode → ℝ) (hg : ∀ k, 0 < g k) (hG : Summable (fun k ↦ Real.exp (-g k)))
    {A B : ℝ} (hGap : ∀ k, g k ≤ A * momentumNorm L k ^ 2 + B) :
    0 ≤ s.idealEntropyDefect g := by
  have h := (s.expectedRemovedGap_le_defect T hE g (fun _ ↦ 0) (fun _ ↦ le_rfl)
    (fun k ↦ by simpa only [sub_zero] using hg k) (by simpa only [sub_zero] using hG) hGap).2
  have hZero (n : Mode →₀ ℕ) : occupationGapEnergy (fun _ ↦ 0) n = 0 := by
    simp only [occupationGapEnergy, mul_zero, Finset.sum_const_zero]
  simpa only [hZero, mul_zero, tsum_zero, sub_zero, sub_self, add_zero] using h

/-- An actual number-diagonal Fock trial's full joint selected Husimi
relative entropy is bounded by its physical ideal free-energy defect.
This uses the genuine exterior-traced coherent POVM on the periodic
Fock Hilbert space and the complete ideal geometric outcome law. -/
theorem FockSpectralTrial.selectedHusimi_klDiv_geometricHusimiProduct_le
    (s : FockSpectralTrial L v) (T : Temperature) (hE : Summable s.weightedSectorEnergy)
    (S : Finset Mode) (g : Mode → ℝ) (hg : ∀ k, 0 < g k) (hG : Summable (fun k ↦ Real.exp (-g k)))
    {A B : ℝ} (hGap : ∀ k, g k ≤ A * momentumNorm L k ^ 2 + B) :
    klDiv (s.selectedHusimiMeasure S)
      (geometricHusimiProduct (fun j : S ↦ idealGeometricSuccess (g j) (hg j).le)) ≤
      ENNReal.ofReal (s.idealEntropyDefect g) := by
  let p (j : S) := idealGeometricSuccess (g j) (hg j).le
  let μ := s.selectedHusimiMeasure S
  let ν := geometricHusimiProduct p
  let q (k : GrandOccupation) := (idealDispersionReference g hg).real {(k.2.counts : Mode → ℕ)}
  have hp (j) : 0 < (p j : ℝ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hg j)))
  have hq (k) : 0 < q k := by
    rw [show q k = _ from idealDispersionReference_real_singleton g hg hG k.2.counts]
    exact Real.exp_pos _
  have hQ : Summable q := summable_idealDispersionReference_grandOccupation g hg
  let : IsProbabilityMeasure ν := isProbabilityMeasure_geometricHusimiProduct p hp
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (s.selectedHusimiMeasure S))
  have hAc : μ ≪ ν := (s.selectedHusimiMeasure_ac_volume S).trans (volume_ac_geometricHusimiProduct p hp)
  have hCost := s.hasSum_fullHusimiSpectralCost T hE g hg hG hGap
  apply klDiv_le_of_finite_readouts μ ν hAc
  intro a b D hD
  let F := fockSelectedHusimiPartitionEffect L S hD
  let e := s.fullSpectralVector
  let f := periodicOccupationBasis L
  let r := s.fullSpectralWeight
  have hF₁ : ∑ x, (F x).toLinearMap = LinearMap.id := sum_fockSelectedHusimiPartitionEffect L S hD
  have hF₀ := fockSelectedHusimiPartitionEffect_nonneg L S hD
  have hFstar := fockSelectedHusimiPartitionEffect_isSymmetric L S hD
  have hSupport := spectralPOVMWeight_pos_of_pos F hF₁ hF₀ hFstar e f r q hq hQ
  have h := countablePOVM_relativeEntropy_le F hF₁ hF₀ hFstar e s.orthonormal_fullSpectralVector f
    r q s.fullSpectralWeight_nonneg hq s.fullSpectralWeight_hasSum.summable hQ hSupport hCost.summable
  have hpCell (x : (Finset.Icc a b : Finset ℤ)) :
      spectralPOVMWeight (F x) e r = μ.real (D ⁻¹' {x}) :=
    (s.selectedHusimiMeasure_cell_eq_spectralPOVMWeight S hD x).symm
  have hqCell (x : (Finset.Icc a b : Finset ℤ)) :
      spectralPOVMWeight (F x) f q ≤ ν.real (D ⁻¹' {x}) :=
    fockSelectedHusimiPartitionWeight_le_geometricHusimiProduct L S g hg hD x
  refine (Finset.sum_le_sum (s := Finset.univ) (fun x _ ↦ ?_)).trans (h.trans_eq hCost.tsum_eq)
  change _ ≤ spectralPOVMWeight (F x) e r *
    (Real.log (spectralPOVMWeight (F x) e r) - Real.log (spectralPOVMWeight (F x) f q))
  by_cases hx : 0 < μ.real (D ⁻¹' {x})
  · rw [hpCell]
    have hq₀ := hSupport x ((hpCell x).symm ▸ hx)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.log_le_log hq₀ (hqCell x)) _) hx.le
  · rw [hpCell, le_antisymm (le_of_not_gt hx) measureReal_nonneg, zero_mul, zero_mul]

/-- Apply the global free-energy bound to the paper's moving upper band
and its actual ideal Weyl-Gaussian reference. -/
theorem FockSpectralTrial.selectedHusimi_klDiv_upperIdealHusimi_le
    (s : FockSpectralTrial L v) (T : Temperature) (hE : Summable s.weightedSectorEnergy)
    {β m r R : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    klDiv (s.selectedHusimiMeasure (thermalAnnulusModes L r R)) (upperIdealHusimi L β m r R hβ.le hm.le) ≤
      ENNReal.ofReal (s.idealEntropyDefect (idealModeGap L β m)) := by
  have hg (k : Mode) : 0 < idealModeGap L β m k :=
    mul_pos hβ (add_pos_of_nonneg_of_pos (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hm)
  have hA : 0 < β * rescaledKineticCoefficient := mul_pos hβ rescaledKineticCoefficient_pos
  have hG : Summable (fun k ↦ Real.exp (-idealModeGap L β m k)) := by
    refine summable_exp_neg_of_quadratic_gap_bound L hA (fun k ↦ ?_)
    unfold idealModeGap
    rw [mul_add, mul_assoc]
    exact le_add_of_nonneg_right (mul_nonneg hβ.le hm.le)
  exact s.selectedHusimi_klDiv_geometricHusimiProduct_le T hE (thermalAnnulusModes L r R)
    (idealModeGap L β m) hg hG (A := β * rescaledKineticCoefficient) (B := β * m) (fun k ↦ by
      unfold idealModeGap
      nlinarith only [])

end
end BoseEinstein
