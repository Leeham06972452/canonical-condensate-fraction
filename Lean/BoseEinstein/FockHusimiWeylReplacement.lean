import BoseEinstein.FockSelectedHusimiEntropy
import BoseEinstein.LocalStateWeylIdealStationarity
import BoseEinstein.CanonicalHusimiFockLift
import BoseEinstein.GeometricHusimiSplit

/-!
# Physical joint low and upper Husimi Weyl replacement
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal ComplexConjugate

noncomputable section

/-- The massive ideal low-mode Husimi reference in the Euclidean
coordinates used for the joint Weyl test. -/
def lowerIdealHusimi (L : SideLength) (β m r : ℝ) (hβ : 0 ≤ β) (hm : 0 ≤ m) :
    Measure (EuclideanSpace ℂ (weylLowModes L r)) :=
  (geometricHusimiProduct (fun j : weylLowModes L r ↦
    idealGeometricSuccess (idealModeGap L β m j) (idealModeGap_nonneg L hβ hm j))).map
    (MeasurableEquiv.toLp 2 (weylLowModes L r → ℂ))

theorem isProbabilityMeasure_lowerIdealHusimi (L : SideLength) {β m r : ℝ}
    (hβ : 0 < β) (hm : 0 < m) : IsProbabilityMeasure (lowerIdealHusimi L β m r hβ.le hm.le) := by
  let p (j : weylLowModes L r) := idealGeometricSuccess (idealModeGap L β m j)
    (idealModeGap_nonneg L hβ.le hm.le j)
  have hp (j) : 0 < (p j : ℝ) := by
    have hgap : 0 < idealModeGap L β m j :=
      mul_pos hβ (add_pos_of_nonneg_of_pos (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hm)
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hgap))
  let : IsProbabilityMeasure (geometricHusimiProduct p) := isProbabilityMeasure_geometricHusimiProduct p hp
  refine ⟨?_⟩
  change ((geometricHusimiProduct p).map (MeasurableEquiv.toLp 2 (weylLowModes L r → ℂ))) Set.univ = 1
  rw [Measure.map_apply (MeasurableEquiv.toLp 2 (weylLowModes L r → ℂ)).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- The finite-volume coefficient of the defect in the Gaussian
replacement bound for the spatially averaged Weyl observable. -/
def physicalWeylReplacementCoefficient (L : SideLength) (β₀ r : ℝ) (f : Position → ℂ) : ℝ :=
  Real.pi ^ 2 * (2 * ((1 + ∫ x, ‖f x‖) / Real.sqrt (L.val ^ 3)) *
    Real.sqrt ((1 + (β₀ * (rescaledKineticCoefficient * r ^ 2))⁻¹) / 2)) ^ 2 / 8

theorem physicalWeylReplacementCoefficient_nonneg (L : SideLength) (β₀ r : ℝ) (f : Position → ℂ) :
    0 ≤ physicalWeylReplacementCoefficient L β₀ r f := by
  unfold physicalWeylReplacementCoefficient
  positivity

theorem physicalWeylReplacementCoefficient_eq (L : SideLength) {β₀ r : ℝ}
    (hβ : 0 < β₀) (hr : 0 < r) (f : Position → ℂ) :
    physicalWeylReplacementCoefficient L β₀ r f =
      Real.pi ^ 2 * (1 + ∫ x, ‖f x‖) ^ 2 *
        (1 + (β₀ * (rescaledKineticCoefficient * r ^ 2))⁻¹) / (4 * L.val ^ 3) := by
  have hL : 0 < L.val ^ 3 := pow_pos L.property _
  have hR : 0 < β₀ * (rescaledKineticCoefficient * r ^ 2) :=
    mul_pos hβ (mul_pos rescaledKineticCoefficient_pos (sq_pos_of_pos hr))
  unfold physicalWeylReplacementCoefficient
  rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hL.le, Real.sq_sqrt (by positivity)]
  ring

/-- In the infrared regime the Weyl replacement cost is uniform in the
upper cutoff and is at most a constant times the inverse box volume
and the inverse squared lower momentum. -/
theorem physicalWeylReplacementCoefficient_le (L : SideLength) {β₀ r : ℝ}
    (hβ : 0 < β₀) (hr : 0 < r) (hr₁ : r ≤ 1) (f : Position → ℂ) :
    physicalWeylReplacementCoefficient L β₀ r f ≤
      (Real.pi ^ 2 * (1 + ∫ x, ‖f x‖) ^ 2 *
        (1 + (β₀ * rescaledKineticCoefficient)⁻¹) / 4) / (L.val ^ 3 * r ^ 2) := by
  rw [physicalWeylReplacementCoefficient_eq L hβ hr f]
  have hL : 0 < L.val ^ 3 := pow_pos L.property _
  have hR : 0 < r ^ 2 := sq_pos_of_pos hr
  have hR₁ : r ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hr.le hr₁ 2
  have hInv : 1 + (β₀ * (rescaledKineticCoefficient * r ^ 2))⁻¹ ≤
      (1 + (β₀ * rescaledKineticCoefficient)⁻¹) / r ^ 2 := by
    rw [← mul_assoc, mul_inv_rev, ← div_eq_mul_inv, le_div_iff₀ hR]
    have hEq : (1 + (β₀ * rescaledKineticCoefficient)⁻¹ / r ^ 2) * r ^ 2 =
        r ^ 2 + (β₀ * rescaledKineticCoefficient)⁻¹ := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ hR.ne']
    simp only [div_eq_mul_inv] at hEq
    rw [div_eq_mul_inv, mul_comm (r ^ 2)⁻¹, hEq]
    exact add_le_add hR₁ le_rfl
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hInv (by positivity))
    (mul_nonneg (by norm_num) hL.le)).trans_eq ?_
  ring

private theorem FockSpectralTrial.selectedHusimiSplit_klDiv_product_le_of_reference_map
    {L : SideLength} {v : Interaction} (s : FockSpectralTrial L v)
    (T : Temperature) (hE : Summable s.weightedSectorEnergy)
    (S U : Finset Mode) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (ν : Measure (EuclideanSpace ℂ S × EuclideanSpace ℂ U))
    (hMap : (geometricHusimiProduct (fun j : (S ∪ U : Finset Mode) ↦
        idealGeometricSuccess (idealModeGap L β m j) (idealModeGap_nonneg L hβ.le hm.le j))).map
        (splitSelectedHusimiOutcome S U) = ν) :
    klDiv (s.selectedHusimiSplitMeasure S U) ν ≤
      ENNReal.ofReal (s.idealEntropyDefect (idealModeGap L β m)) := by
  let g := idealModeGap L β m
  have hg (k : Mode) : 0 < g k :=
    mul_pos hβ (add_pos_of_nonneg_of_pos (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hm)
  have hA : 0 < β * rescaledKineticCoefficient := mul_pos hβ rescaledKineticCoefficient_pos
  have hG : Summable (fun k ↦ Real.exp (-g k)) := by
    refine summable_exp_neg_of_quadratic_gap_bound L hA (fun k ↦ ?_)
    change _ ≤ idealModeGap L β m k
    unfold idealModeGap
    rw [mul_add, mul_assoc]
    exact le_add_of_nonneg_right (mul_nonneg hβ.le hm.le)
  have hGap (k : Mode) : g k ≤ (β * rescaledKineticCoefficient) * momentumNorm L k ^ 2 + β * m := by
    dsimp only [g, idealModeGap]
    exact le_of_eq (by ring)
  have h := s.selectedHusimi_klDiv_geometricHusimiProduct_le T hE (S ∪ U) g hg hG hGap
  let p (j : (S ∪ U : Finset Mode)) := idealGeometricSuccess (g j) (hg j).le
  have hp (j) : 0 < (p j : ℝ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hg j)))
  let : IsProbabilityMeasure (geometricHusimiProduct p) := isProbabilityMeasure_geometricHusimiProduct p hp
  rw [← hMap, FockSpectralTrial.selectedHusimiSplitMeasure]
  exact (klDiv_map_le _ (geometricHusimiProduct p) (measurable_splitSelectedHusimiOutcome S U)).trans h

private theorem FockSpectralTrial.norm_integral_husimiWeyl_origin_sub_ideal_of_split_bound
    {L : SideLength} {v : Interaction} (s : FockSpectralTrial L v)
    (hs : ∀ n hn, (s.sector n hn).selectedHusimiWaveStationary)
    {β₀ β m r R : ℝ} (h₀ : 0 < β₀) (hβ : β₀ ≤ β) (hm : 0 ≤ m) (hr : 0 < r)
    (f : Position → ℂ) (ν : Measure (EuclideanSpace ℂ (weylLowModes L r))) [IsFiniteMeasure ν]
    (hK : klDiv
      (s.selectedHusimiSplitMeasure (weylLowModes L r) (thermalAnnulusModes L r R))
      (ν.prod ((upperIdealHusimi L β m r R (h₀.le.trans hβ) hm).map
        (MeasurableEquiv.toLp 2 (thermalAnnulusModes L r R → ℂ)))) ≤
      ENNReal.ofReal (s.idealEntropyDefect (idealModeGap L β m))) :
    let lo (k : weylLowModes L r) := k.val
    let hi (k : thermalAnnulusModes L r R) := k.val
    let M := s.selectedHusimiSplitMeasure (weylLowModes L r) (thermalAnnulusModes L r R)
    ‖(∫ z, weylSpatialTest lo hi (fun k ↦ weylProbeCoefficient L f (lo k))
        (fun k ↦ weylProbeCoefficient L f (hi k)) z 0 ∂M) -
      (∫ z, Complex.exp (∑ k, 2 * ((conj (z k) * weylProbeCoefficient L f (lo k)).im : ℂ) * Complex.I) ∂M.fst) *
        (Real.exp (-weylAnnulusProbeNormSq L r R f -
          thermalWeylCovariance L β m r R (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) : ℂ)‖ ≤
      4 * Real.sqrt (physicalWeylReplacementCoefficient L β₀ r f *
        (ENNReal.ofReal (s.idealEntropyDefect (idealModeGap L β m))).toReal) := by
  let S := weylLowModes L r
  let U := thermalAnnulusModes L r R
  let lo (k : S) := k.val
  let hi (k : U) := k.val
  let M := s.selectedHusimiSplitMeasure S U
  let μ := M.fst
  let κ := M.condKernel
  have hDis : μ ⊗ₘ κ = M := s.selectedHusimiSplitMeasure_compProd S U
  have hStationary (x : UnitAddTorus (Fin 3)) : (μ ⊗ₘ κ).map
      (fun z ↦ (weylOutcomeTranslate lo x z.1, weylOutcomeTranslate hi x z.2)) = μ ⊗ₘ κ := by
    rw [hDis]
    exact s.selectedHusimiSplitMeasure_stationary hs S U x
  have hFin : klDiv (μ ⊗ₘ κ) (ν.prod ((upperIdealHusimi L β m r R (h₀.le.trans hβ) hm).map
      (MeasurableEquiv.toLp 2 (U → ℂ)))) ≠ ⊤ :=
    hDis ▸ ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK
  have h := norm_integral_physicalWeyl_origin_sub_ideal_factor L h₀ hβ hm hr lo f μ ν κ hStationary hFin
  rw [hDis] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.ofReal_ne_top hK)
    (physicalWeylReplacementCoefficient_nonneg L β₀ r f)

/-- Global quantum free energy bounds the joint low and upper Husimi
entropy against the product of the exact ideal marginal references. -/
theorem FockSpectralTrial.selectedHusimiSplit_klDiv_ideal_le
    {L : SideLength} {v : Interaction} (s : FockSpectralTrial L v)
    (T : Temperature) (hE : Summable s.weightedSectorEnergy)
    {β m r R : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    klDiv (s.selectedHusimiSplitMeasure (weylLowModes L r) (thermalAnnulusModes L r R))
      ((lowerIdealHusimi L β m r hβ.le hm.le).prod
        ((upperIdealHusimi L β m r R hβ.le hm.le).map
          (MeasurableEquiv.toLp 2 (thermalAnnulusModes L r R → ℂ)))) ≤
      ENNReal.ofReal (s.idealEntropyDefect (idealModeGap L β m)) := by
  let p (k : Mode) := idealGeometricSuccess (idealModeGap L β m k) (idealModeGap_nonneg L hβ.le hm.le k)
  have hgap (k : Mode) : 0 < idealModeGap L β m k :=
    mul_pos hβ (add_pos_of_nonneg_of_pos (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hm)
  have hp (k) : p k ≠ 0 := idealGeometricSuccess_ne_zero (hgap k)
  apply s.selectedHusimiSplit_klDiv_product_le_of_reference_map T hE (weylLowModes L r)
    (thermalAnnulusModes L r R) hβ hm
  exact geometricHusimiProduct_map_splitSelectedHusimiOutcome (weylLowModes L r)
    (thermalAnnulusModes L r R) (disjoint_weylLowModes_thermalAnnulusModes L r R) p hp

/-- The Weyl test of the actual physical split Husimi law differs from its
low-mode marginal times the explicit ideal Gaussian factor by the square
root of the ideal free-energy defect times the finite-volume coefficient. -/
theorem FockSpectralTrial.norm_integral_husimiWeyl_origin_sub_ideal
    {L : SideLength} {v : Interaction} (s : FockSpectralTrial L v)
    (hs : ∀ n hn, (s.sector n hn).selectedHusimiWaveStationary)
    (T : Temperature) (hE : Summable s.weightedSectorEnergy)
    {β₀ β m r R : ℝ} (h₀ : 0 < β₀) (hβ : β₀ ≤ β) (hm : 0 < m) (hr : 0 < r)
    (f : Position → ℂ) :
    let lo (k : weylLowModes L r) := k.val
    let hi (k : thermalAnnulusModes L r R) := k.val
    let M := s.selectedHusimiSplitMeasure (weylLowModes L r) (thermalAnnulusModes L r R)
    ‖(∫ z, weylSpatialTest lo hi (fun k ↦ weylProbeCoefficient L f (lo k))
        (fun k ↦ weylProbeCoefficient L f (hi k)) z 0 ∂M) -
      (∫ z, Complex.exp (∑ k, 2 * ((conj (z k) * weylProbeCoefficient L f (lo k)).im : ℂ) * Complex.I) ∂M.fst) *
        (Real.exp (-weylAnnulusProbeNormSq L r R f -
          thermalWeylCovariance L β m r R (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) : ℂ)‖ ≤
      4 * Real.sqrt (physicalWeylReplacementCoefficient L β₀ r f *
        (ENNReal.ofReal (s.idealEntropyDefect (idealModeGap L β m))).toReal) := by
  have hβ' : 0 < β := h₀.trans_le hβ
  let ν := lowerIdealHusimi L β m r hβ'.le hm.le
  let : IsProbabilityMeasure ν := isProbabilityMeasure_lowerIdealHusimi L hβ' hm
  have hK := s.selectedHusimiSplit_klDiv_ideal_le T hE (r := r) (R := R) hβ' hm
  exact s.norm_integral_husimiWeyl_origin_sub_ideal_of_split_bound hs h₀ hβ hm.le hr f ν hK

/-- The same stationary Weyl replacement on the physical fixed-number
state, with its canonical spectral entropy in the controlling defect. -/
theorem SectorSpectralTrial.norm_integral_husimiWeyl_origin_sub_ideal
    {b : Box} {v : Interaction} (s : SectorSpectralTrial b v) (hs : s.selectedHusimiWaveStationary)
    {β₀ β m r R : ℝ} (h₀ : 0 < β₀) (hβ : β₀ ≤ β) (hm : 0 < m) (hr : 0 < r)
    (f : Position → ℂ) :
    let L := b.side
    let lo (k : weylLowModes L r) := k.val
    let hi (k : thermalAnnulusModes L r R) := k.val
    let M := s.selectedHusimiSplitMeasure (weylLowModes L r) (thermalAnnulusModes L r R)
    ‖(∫ z, weylSpatialTest lo hi (fun k ↦ weylProbeCoefficient L f (lo k))
        (fun k ↦ weylProbeCoefficient L f (hi k)) z 0 ∂M) -
      (∫ z, Complex.exp (∑ k, 2 * ((conj (z k) * weylProbeCoefficient L f (lo k)).im : ℂ) * Complex.I) ∂M.fst) *
        (Real.exp (-weylAnnulusProbeNormSq L r R f -
          thermalWeylCovariance L β m r R (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) : ℂ)‖ ≤
      4 * Real.sqrt (physicalWeylReplacementCoefficient L β₀ r f *
        (ENNReal.ofReal ((∑' k : Occupation b.particles, s.modeProbability k *
          occupationGapEnergy (idealModeGap L β m) k.counts) -
          s.entropy + idealDispersionLogPartition (idealModeGap L β m))).toReal) := by
  let T : Temperature := ⟨β⁻¹, inv_pos.mpr (h₀.trans_le hβ)⟩
  simpa only [s.asFockTrial_selectedHusimiSplitMeasure, s.asFockTrial_idealEntropyDefect] using
    s.asFockTrial.norm_integral_husimiWeyl_origin_sub_ideal (s.asFockTrial_sector_stationary hs)
      T s.asFockTrial_weightedSectorEnergy_summable h₀ hβ hm hr (R := R) f

end
end BoseEinstein
