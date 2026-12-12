import BoseEinstein.PeriodicSelectedHusimiCharacteristic
import BoseEinstein.CanonicalSelectedHusimiLowFactorization

/-!
# The periodic Weyl operator from the measured low and upper test
-/

namespace BoseEinstein

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate

noncomputable section

open private weylSpatialTest_origin_factor from BoseEinstein.LocalStateWeylIdealStationarity

private theorem continuous_weylSpatialTest_origin_block {K : Type*} [Fintype K] (c : K → ℂ) :
    Continuous (fun z : EuclideanSpace ℂ K ↦ Complex.exp (∑ k : K,
      2 * ((conj (z k) * c k).im : ℂ) * Complex.I)) := by
  apply Complex.continuous_exp.comp
  apply continuous_finsetSum
  intro k _
  exact ((continuous_const.mul (Complex.continuous_ofReal.comp
    (Complex.continuous_im.comp ((Complex.continuous_conj.comp
      (PiLp.continuous_apply 2 (fun _ : K ↦ ℂ) k)).mul continuous_const)))).mul continuous_const)

private theorem continuous_weylSpatialTest_origin_fixed {I J : Type*} [Fintype I] [Fintype J]
    (lo : I → Mode) (hi : J → Mode) (a : I → ℂ) (d : J → ℂ) :
    Continuous (fun z : EuclideanSpace ℂ I × EuclideanSpace ℂ J ↦ weylSpatialTest lo hi a d z 0) := by
  simp_rw [weylSpatialTest_origin_factor]
  exact ((continuous_weylSpatialTest_origin_block a).comp continuous_fst).mul
    ((continuous_weylSpatialTest_origin_block d).comp continuous_snd)

private theorem weylSpatialTest_split_eq_selectedHusimiPhase
    (S T : Finset Mode) (hST : Disjoint S T) (c : Mode → ℂ) (z : (S ∪ T : Finset Mode) → ℂ) :
    weylSpatialTest (fun j : S ↦ j.val) (fun j : T ↦ j.val) (fun j ↦ c j) (fun j ↦ c j)
      (splitSelectedHusimiOutcome S T z) 0 =
      selectedHusimiPhase (WithLp.toLp 2 (fun j : (S ∪ T : Finset Mode) ↦ c j)) z := by
  let e := Equiv.Finset.union S T hST
  let F (j : (S ∪ T : Finset Mode)) := 2 * ((conj (z j) * c j).im : ℂ) * Complex.I
  rw [weylSpatialTest_origin_factor, ← Complex.exp_add, selectedHusimiPhase_eq]
  congr 1
  change _ = ∑ j, F j
  rw [← Fintype.sum_equiv e (F ∘ e) F (fun _ ↦ rfl), Fintype.sum_sum_type]
  rfl

variable {b : Box} {v : Interaction}

/-- The simultaneous low/upper characteristic is the physical periodic
Weyl expectation with its exact one-half Husimi noise correction. -/
theorem SectorSpectralTrial.integral_weylSpatialTest_origin_eq_periodicWeyl
    (s : SectorSpectralTrial b v) (S T : Finset Mode) (hST : Disjoint S T) (c : Mode → ℂ) :
    let α := WithLp.toLp 2 (fun j : (S ∪ T : Finset Mode) ↦ c j)
    (∫ z, weylSpatialTest (fun j : S ↦ j.val) (fun j : T ↦ j.val) (fun j ↦ c j) (fun j ↦ c j)
      z 0 ∂s.selectedHusimiSplitMeasure S T) =
      Complex.exp (-⟪α, α⟫_ℂ / 2) * s.periodicWeylExpectation (selectedModeOrbital b.side (S ∪ T) α) := by
  intro α
  let F := weylSpatialTest (fun j : S ↦ j.val) (fun j : T ↦ j.val) (fun j ↦ c j) (fun j ↦ c j)
  have hF := continuous_weylSpatialTest_origin_fixed (fun j : S ↦ j.val) (fun j : T ↦ j.val)
    (fun j ↦ c j) (fun j ↦ c j)
  change (∫ z, F z 0 ∂s.selectedHusimiSplitMeasure S T) = _
  rw [SectorSpectralTrial.selectedHusimiSplitMeasure, integral_map
      (measurable_splitSelectedHusimiOutcome S T).aemeasurable hF.measurable.aestronglyMeasurable]
  calc
    _ = ∫ z, selectedHusimiPhase α z ∂s.selectedHusimiMeasure (S ∪ T) :=
      integral_congr_ae (Filter.Eventually.of_forall (weylSpatialTest_split_eq_selectedHusimiPhase S T hST c))
    _ = _ := s.integral_selectedHusimiPhase_eq_periodicWeyl _ _

/-- The actual periodic displacement with the physical low and annulus
Fourier coefficients satisfies the canonical entropy error estimate. -/
theorem SectorSpectralTrial.norm_periodicWeylExpectation_husimi_sub_lowField_ideal
    (s : SectorSpectralTrial b v) (hs : s.selectedHusimiWaveStationary)
    {β₀ β m r R : ℝ} (h₀ : 0 < β₀) (hβ : β₀ ≤ β) (hm : 0 < m) (hr : 0 < r)
    {f : Position → ℂ} (hf : Integrable f) (hfm : Integrable (fun x ↦ ‖x‖ * ‖f x‖)) :
    let L := b.side
    let S := weylLowModes L r
    let T := thermalAnnulusModes L r R
    let α := WithLp.toLp 2 (fun j : (S ∪ T : Finset Mode) ↦ weylProbeCoefficient L f j)
    let M := s.selectedHusimiSplitMeasure S T
    ‖Complex.exp (-⟪α, α⟫_ℂ / 2) * s.periodicWeylExpectation (selectedModeOrbital L (S ∪ T) α) -
      (∫ z, husimiLowFieldCharacteristic L S (thermalFourierAmplitude f 0) z ∂M.fst) *
        (Real.exp (-weylAnnulusProbeNormSq L r R f -
          thermalWeylCovariance L β m r R (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) : ℂ)‖ ≤
      4 * Real.sqrt (physicalWeylReplacementCoefficient L β₀ r f *
        (ENNReal.ofReal ((∑' k : Occupation b.particles, s.modeProbability k *
          occupationGapEnergy (idealModeGap L β m) k.counts) -
          s.entropy + idealDispersionLogPartition (idealModeGap L β m))).toReal) +
      2 * ((r * ∫ x, ‖x‖ * ‖f x‖) * Real.sqrt (b.density +
        (5 * max r (thermalMomentumMesh L) / (2 * Real.pi)) ^ 3)) := by
  intro L S T α M
  have h := s.norm_integral_husimiWeyl_origin_sub_lowField_ideal hs h₀ hβ hm hr (R := R) hf hfm
  dsimp only at h
  rw [s.integral_weylSpatialTest_origin_eq_periodicWeyl S T
    (disjoint_weylLowModes_thermalAnnulusModes L r R) (weylProbeCoefficient L f)] at h
  exact h

end
end BoseEinstein




