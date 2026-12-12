import BoseEinstein.SparseProbeBathContactOrientation
import BoseEinstein.SparseProbeReferenceBinBathMoment

/-! The same cubic reference estimate applies to either arm-clock
orientation on a physical bath bin. -/

namespace BoseEinstein

open Finset MeasureTheory Set ProbabilityTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal NNReal

noncomputable section

private abbrev BathPath (L : SideLength) := ConfigurationPath 1 L

open private sparseProbeReferenceCenter_eq_translate sparseProbe_referenceNormCube_finite
  sparseProbeReferenceOscillation_measurable from BoseEinstein.SparseProbeReferenceBinBathMoment

set_option maxHeartbeats 1200000 in
/-- On one microscopic bin, the common reference Gaussian laws can be
read in either physical time direction without changing the summed
cubic contact upper bound. -/
theorem exists_sparseProbe_sum_orientedReferenceBinBathContact_le {R₀ Γ : ℝ} (hR₀ : 0 ≤ R₀) (hΓ : 0 ≤ Γ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {I : Type*} [Fintype I] (L : SideLength) {s u R : ℝ},
      0 < u → 0 ≤ R → R ≤ u * R₀ → s ≤ u ^ 2 →
      ∀ (center : I → Point) (V D : ℝ≥0) (σ : ℝ), Real.sqrt (4 * (D : ℝ)) ≤ Γ * u →
      |σ| ≤ Γ * u → ∀ (reverse : Bool) (bath : Measure (BathPath L)),
      ∀ {density : Torus L → ℝ≥0∞}, Measurable density →
        ∀ [SFinite ((volume : Measure (Torus L)).withDensity density)] (A C : ℝ≥0∞),
      (∀ z : Torus L, ∑ i, density (z + localTorusPositionProject L (center i)) ≤ A) →
      bath ≤ C • (sparseProbeFreeBathLaw L s density false + sparseProbeFreeBathLaw L s density true) →
      (∑ i, sparseProbeBinContactExpectation L R
        ((sparseProbeReferenceBinRecord (center i) V D σ).map (fun p ↦
          if reverse then reverseConfigurationPath 1 L (sparseProbeReadBinRecord L p)
          else sparseProbeReadBinRecord L p)) bath) ≤ ENNReal.ofReal (u ^ 3) * (C * (A * K)) := by
  obtain ⟨K, hK, hMoment⟩ := exists_sparseProbe_contactMoment_le_of_proposalMoment
  let Scale (p : SparseProbeReferenceNoise) := 3 * Γ * sparseProbeReferenceOscillation p
  let J := (∫⁻ p, ENNReal.ofReal ((1 + R₀ + Scale p) ^ 3) ∂sparseProbeReferenceNoiseLaw)
  have hJ : J ≠ ∞ := sparseProbe_referenceNormCube_finite R₀ Γ hR₀ hΓ
  refine ⟨2 * K * J, ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hK) hJ, ?_⟩
  intro I _ L s u R hu hR hRange hBin center V D σ hD hσ reverse bath density hDensity _ A C hCap hDom
  let F (p : _) := if reverse then reverseConfigurationPath 1 L (sparseProbeReadBinRecord L p)
    else sparseProbeReadBinRecord L p
  let proposal (i : I) := F ∘ sparseProbeReferenceRecordFromNoise (center i) V D σ
  let start (i : I) := sparseProbeReferencePathCenter L (center i) V
  let newRadius (p : SparseProbeReferenceNoise) := u * Scale p
  let oldRadius (f : HalfIncrementPath) := 3 * ‖f‖
  let oldScale (f : HalfIncrementPath) := oldRadius f / u
  have hScale (p) : 0 ≤ Scale p :=
    mul_nonneg (by positivity) (sparseProbeReferenceOscillation_nonneg p)
  have hF : Measurable F := by
    cases reverse
    · exact measurable_sparseProbeReadBinRecord L
    · exact (reverseConfigurationPath_continuous 1 L).measurable.comp (measurable_sparseProbeReadBinRecord L)
  have hProposal (i : I) : Measurable (proposal i) :=
    hF.comp (measurable_sparseProbeReferenceRecordFromNoise (center i) V D σ)
  have hNear (i : I) (p : SparseProbeReferenceNoise) (t : Time) :
      torusDistance L (start i p) (proposal i p t 0) ≤ newRadius p := by
    cases reverse
    · refine (sparseProbeReferencePath_near_start L (center i) V D σ
        (mul_nonneg hΓ hu.le) hD hσ p t).trans_eq ?_
      unfold newRadius Scale
      ring
    · refine (sparseProbeReferencePath_near_start L (center i) V D σ
        (mul_nonneg hΓ hu.le) hD hσ p (reverseTime t)).trans_eq ?_
      unfold newRadius Scale
      ring
  have hStarts (p : SparseProbeReferenceNoise) (f : HalfIncrementPath) (z : Torus L) :
      ∑ i, density (z + start i p) ≤ (fun (_ : SparseProbeReferenceNoise) (_ : HalfIncrementPath) ↦ A) p f := by
    let shift := localTorusPositionProject L (fun j ↦ Real.sqrt (2 * (V : ℝ)) * (p j).1.1)
    have hEq (i : I) : z + start i p = (z + shift) + localTorusPositionProject L (center i) := by
      unfold start
      rw [sparseProbeReferenceCenter_eq_translate]
      change z + (localTorusPositionProject L (center i) + shift) = _
      abel
    simp_rw [hEq]
    exact hCap (z + shift)
  have hNorm (f : HalfIncrementPath) : oldRadius f ≤ u * oldScale f := by
    unfold oldRadius oldScale
    rw [mul_div_cancel₀ _ hu.ne']
  have hMoment' :
      (∫⁻ p, ∫⁻ f, A * ENNReal.ofReal (4 * Real.pi * (R₀ + Scale p + oldScale f) ^ 3)
        ∂freeHalfIncrementLaw s ∂sparseProbeReferenceNoiseLaw) ≤ K * (A * J) := by
    have h := hMoment sparseProbeReferenceNoiseLaw hu hBin hR₀ Scale hScale
      (fun _ ↦ A) (fun _ _ ↦ A) (fun _ f ↦ by
        apply le_mul_of_one_le_right'
        have hY : 0 ≤ (3 * ‖f‖) / u := by positivity
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith only [hY])))
    refine h.trans_eq ?_
    have hMeas : Measurable (fun p : SparseProbeReferenceNoise ↦ ENNReal.ofReal ((1 + R₀ + Scale p) ^ 3)) :=
      (((sparseProbeReferenceOscillation_measurable.const_mul _).const_add _).pow_const 3).ennreal_ofReal
    rw [lintegral_const_mul A hMeas]
  let free := sparseProbeFreeBathLaw L s density
  let cost (rev : Bool) (i : I) := sparseProbeBinContactExpectation L R
    (sparseProbeReferenceNoiseLaw.map (proposal i)) (free rev)
  have hCost (rev : Bool) : (∑ i, cost rev i) ≤ ENNReal.ofReal (u ^ 3) * (K * (A * J)) :=
    (sparseProbe_sum_contactExpectation_free_le L hR s rev sparseProbeReferenceNoiseLaw hDensity proposal hProposal
      start newRadius oldRadius (fun p ↦ mul_nonneg hu.le (hScale p)) (fun _ ↦ by unfold oldRadius; positivity)
      hNear (sparseProbe_freeBathRadius_le L) (fun _ _ ↦ A) hStarts).trans
      (sparseProbe_cubicMoment_le sparseProbeReferenceNoiseLaw s hu newRadius Scale oldRadius oldScale hR hRange
        (fun p ↦ mul_nonneg hu.le (hScale p)) (fun _ ↦ by unfold oldRadius; positivity) (fun _ ↦ le_rfl)
        hNorm (fun _ _ ↦ A) (K * (A * J)) hMoment')
  have hRead (i : I) : sparseProbeReferenceNoiseLaw.map (proposal i) =
      (sparseProbeReferenceBinRecord (center i) V D σ).map F := by
    unfold proposal
    rw [← Measure.map_map hF (measurable_sparseProbeReferenceRecordFromNoise _ _ _ _),
      map_sparseProbeReferenceRecordFromNoise]
  have hFree (rev : Bool) : SFinite (free rev) := by unfold free sparseProbeFreeBathLaw; infer_instance
  have : SFinite (free false) := hFree false
  have : SFinite (free true) := hFree true
  calc
    _ ≤ ∑ i, C * (cost false i + cost true i) := Finset.sum_le_sum fun i _ ↦ by
      rw [← hRead i]
      exact sparseProbeBinContactExpectation_le_dominated L R _ bath (free false) (free true) C hDom
    _ = C * ((∑ i, cost false i) + ∑ i, cost true i) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ C * (ENNReal.ofReal (u ^ 3) * (K * (A * J)) + ENNReal.ofReal (u ^ 3) * (K * (A * J))) :=
      mul_le_mul' le_rfl (add_le_add (hCost false) (hCost true))
    _ = _ := by rw [← two_mul]; ac_rfl

end
end BoseEinstein
