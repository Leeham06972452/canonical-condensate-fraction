import BoseEinstein.ScatteringTrialFiniteBornWeights

/-!
# Equality of the finite spectral Born and Cox position laws
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate Topology
open private weylOccupationLabelMeasure weylOccupationPositionKernel measurable_weylLabels
  from BoseEinstein.ScatteringTrialPositionTruncation
open private unique_occupation_of_excited displacedThermalEigenbasis_apply_eq_zero
  from BoseEinstein.ScatteringTrialProjectedForms
open private truncatedThermalOccupationCounts_apply from BoseEinstein.DisplacedThermalModeTruncation
open private scatteringFiniteMassiveModeWeight_mem_Ioo from BoseEinstein.ScatteringTrialFiniteThermalPosition

noncomputable section

local instance : MeasurableSpace (ℕ × ExcitedOccupation) := ⊤

local instance : DiscreteMeasurableSpace (ℕ × ExcitedOccupation) := ⟨fun _ ↦ trivial⟩

private theorem finiteSector_mem_of_matching_excited (A : Finset Mode) (hA : (0 : Mode) ∈ A)
    (i : ℕ × ExcitedOccupation) (hi : truncateDisplacedOccupation A i = i)
    {n : ℕ} (a : Occupation n) (ha : (grandOccupationZeroModeEquiv ⟨n, a⟩).2 = i.2) :
    a.counts.support ⊆ A := by
  intro k hk
  by_contra h
  have h₀ : k ≠ 0 := fun he ↦ h (he ▸ hA)
  let k' : {k : Mode // k ≠ 0} := ⟨k, h₀⟩
  have hc : displacedThermalOccupationCounts (grandOccupationZeroModeEquiv ⟨n, a⟩) k'.val = a.counts k := by
    unfold displacedThermalOccupationCounts
    rw [Equiv.symm_apply_apply]
    rfl
  have hd : displacedThermalOccupationCounts (truncateDisplacedOccupation A i) k'.val = 0 := by
    rw [truncatedThermalOccupationCounts_apply A hA, ite_eq_right h]
  rw [hi, displacedThermalOccupationCounts_excited] at hd
  rw [displacedThermalOccupationCounts_excited, ha, hd] at hc
  exact Finsupp.mem_support_iff.mp hk hc.symm

set_option maxHeartbeats 1400000 in
private theorem projectedFiniteWeyl_norm_sq (L : SideLength) (A : Finset Mode)
    (hA : (0 : Mode) ∈ A) (U : OneModeFock ≃ₗᵢ[ℂ] OneModeFock)
    (i : ℕ × ExcitedOccupation) (hi : truncateDisplacedOccupation A i = i) (n : ℕ) :
    (fun X : Configuration ⟨n, L⟩ ↦ ‖(displacedOccupationSectorProjection L n
      (displacedThermalEigenbasis U i)).val X‖ ^ 2) =ᵐ[volume]
      (fun X ↦ ∑ a : ScatteringFiniteModeOccupation A n,
        ‖displacedThermalEigenbasis U i (grandOccupationZeroModeEquiv ⟨n, a.val⟩)‖ ^ 2 *
          ‖(occupationBasis ⟨n, L⟩ a.val).val X‖ ^ 2) := by
  classical
  let b : Box := ⟨n, L⟩
  let e (a : Occupation n) := grandOccupationZeroModeEquiv ⟨n, a⟩
  let F := displacedThermalEigenbasis U i
  let B := occupationBasis b
  let v := displacedOccupationSectorProjection L n F
  by_cases h : ∃ a : Occupation n, (e a).2 = i.2
  · obtain ⟨a, ha⟩ := h
    let a' : ScatteringFiniteModeOccupation A n := ⟨a, finiteSector_mem_of_matching_excited A hA i hi a ha⟩
    let c := F (e a)
    have hv : v = c • B a := by
      apply B.repr.injective
      apply lp.ext
      funext j
      change B.repr (displacedOccupationSectorProjection L n F) j = B.repr (c • B a) j
      rw [displacedOccupationSectorProjection_apply, repr_displacedOccupationSectorWave, map_smul, B.repr_self]
      change F (e j) = (c • lp.single 2 a (1 : ℂ) : OccupationAmplitudes (Occupation n)) j
      by_cases hj : j = a
      · subst j
        simp [c]
      · have hne : (e j).2 ≠ i.2 :=
          fun hji ↦ hj (unique_occupation_of_excited n (hji.trans ha.symm))
        rw [show F (e j) = 0 from displacedThermalEigenbasis_apply_eq_zero U i (e j) hne]
        simp [lp.single_apply, hj]
    have hAE : v.val =ᵐ[volume] fun X ↦ c * (B a).val X := by
      rw [hv]
      exact Lp.coeFn_smul c (B a).val
    filter_upwards [hAE] with X hX
    change ‖v.val X‖ ^ 2 = _
    rw [hX, norm_mul, mul_pow, Fintype.sum_eq_single a']
    intro j hj
    have hne : (e j.val).2 ≠ i.2 := fun hj' ↦ hj
      (Subtype.ext (unique_occupation_of_excited n (hj'.trans ha.symm)))
    rw [displacedThermalEigenbasis_apply_eq_zero U i (e j.val) hne,
      norm_zero, zero_pow (by decide), zero_mul]
  · have hv : v = 0 := by
      apply B.repr.injective
      apply lp.ext
      funext a
      change B.repr (displacedOccupationSectorProjection L n F) a = B.repr 0 a
      rw [displacedOccupationSectorProjection_apply, repr_displacedOccupationSectorWave, map_zero]
      exact displacedThermalEigenbasis_apply_eq_zero U i (e a) (fun ha ↦ h ⟨a, ha⟩)
    have hAE : v.val =ᵐ[volume] fun _ ↦ (0 : ℂ) := by
      rw [hv]
      exact Lp.coeFn_zero ℂ 2 volume
    filter_upwards [hAE] with X hX
    change ‖v.val X‖ ^ 2 = _
    rw [hX, norm_zero, zero_pow (by decide)]
    symm
    refine Finset.sum_eq_zero (fun a _ ↦ ?_)
    rw [displacedThermalEigenbasis_apply_eq_zero U i (e a.val) (fun ha ↦ h ⟨a.val, ha⟩),
      norm_zero, zero_pow (by decide), zero_mul]

set_option maxHeartbeats 1600000 in
private theorem finiteMassiveSectorDensity_ae_eq_bornSum (L : SideLength) {A : Finset Mode}
    (hA : (0 : Mode) ∈ A) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (D : ℝ) (n : ℕ) :
    (fun X : Configuration ⟨n, L⟩ ↦ ENNReal.ofReal
      (scatteringFiniteThermalPositionDensity L
        (fun k : A ↦ (scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k.val).1)
        (fun k : A ↦ (scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k.val).2)
        (scatteringFiniteThermalDisplacement L A D) n X).re) =ᵐ[volume]
      (fun X ↦ ∑' i : ℕ × ExcitedOccupation, ENNReal.ofReal (displacedThermalTruncatedWeight L β m A i) *
        ENNReal.ofReal (‖(displacedOccupationSectorProjection L n
          (displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D)) i)).val X‖ ^ 2)) := by
  classical
  let I := ScatteringFiniteModeOccupation A n
  let b : Box := ⟨n, L⟩
  let U := oneModeWeyl (constantOrbitalDisplacement L D)
  let B := displacedThermalEigenbasis U
  let p := displacedThermalTruncatedWeight L β m A
  let c (a : I) (i : ℕ × ExcitedOccupation) :=
    ‖B i (grandOccupationZeroModeEquiv ⟨n, a.val⟩)‖ ^ 2
  let v (a : I) (X : Configuration b) := ‖(occupationBasis b a.val).val X‖ ^ 2
  let hq (k : A) := (scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k.val).1
  let hq₁ (k : A) := (scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k.val).2
  let d := scatteringFiniteThermalDisplacement L A D
  let M (a a' : I) := scatteringFiniteThermalEntry hq hq₁ d
    (scatteringFiniteModeCount a) (scatteringFiniteModeCount a')
  have hp (i) : 0 ≤ p i := discreteMarginal_nonneg _ (fun x ↦ (displacedThermalWeight_pos _ _ _ x).le) _
  have hS (a : I) : Summable (fun i ↦ p i * c a i) := by
    refine (displacedThermalTruncatedWeight_hasSum L hβ hm A).summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (hp i) (sq_nonneg _)) (fun i ↦ mul_le_of_le_one_right (hp i) ?_)
    apply pow_le_one₀ (norm_nonneg _)
    exact (lp.norm_apply_le_norm (by norm_num) (B i) _).trans_eq (B.orthonormal.norm_eq_one i)
  have hRow (a : I) : (M a a).re = ∑' i, p i * c a i :=
    scatteringFiniteMassiveThermalEntry_re_eq_tsum_truncated L hA hβ hm D a
  have hNon (a : I) : 0 ≤ (M a a).re := hRow a ▸ tsum_nonneg (fun i ↦ mul_nonneg (hp i) (sq_nonneg _))
  have hW (i : ℕ × ExcitedOccupation) :
      (fun X : Configuration b ↦ ENNReal.ofReal (p i) *
        ENNReal.ofReal (‖(displacedOccupationSectorProjection L n (B i)).val X‖ ^ 2)) =ᵐ[volume]
        (fun X ↦ ∑ a : I, ENNReal.ofReal (p i * c a i) * ENNReal.ofReal (v a X)) := by
    by_cases hi : truncateDisplacedOccupation A i = i
    · filter_upwards [projectedFiniteWeyl_norm_sq L A hA U i hi n] with X hX
      rw [hX, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)), Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ ↦ by
        rw [ENNReal.ofReal_mul (hp i), ENNReal.ofReal_mul (sq_nonneg _), mul_assoc])
    · have h0 : p i = 0 := by
        unfold p
        rw [displacedThermalTruncatedWeight_eq_product L hβ hm A hA, ite_eq_right hi]
      exact Eventually.of_forall fun _ ↦ by simp [h0]
  have hD := scatteringFiniteThermalPositionDensity_ae_occupationBasis L hq hq₁ d n
  filter_upwards [hD, ae_all_iff.mpr hW] with X hX hWX
  change ENNReal.ofReal (scatteringFiniteThermalPositionDensity L hq hq₁ d n X).re =
    ∑' i, ENNReal.ofReal (p i) * ENNReal.ofReal (‖(displacedOccupationSectorProjection L n (B i)).val X‖ ^ 2)
  have hPos : (scatteringFiniteThermalPositionDensity L hq hq₁ d n X).re =
      ∑ a : I, (M a a).re * v a X := by
    rw [hX, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_eq_single a]
    · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    · intro a' ha'
      rw [scatteringFiniteMassiveThermalEntry_eq_zero_of_ne L hβ hm D a a' (Ne.symm ha'), zero_mul]
  rw [hPos, ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ mul_nonneg (hNon a) (sq_nonneg _))]
  rw [tsum_congr hWX]
  conv_lhs => rw [← tsum_fintype (L := SummationFilter.unconditional I)]
  calc
    _ = ∑' a : I, ∑' i, ENNReal.ofReal (p i * c a i) * ENNReal.ofReal (v a X) := by
      apply tsum_congr
      intro a
      rw [ENNReal.ofReal_mul (hNon a), ENNReal.tsum_mul_right, hRow a,
        ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hp i) (sq_nonneg _)) (hS a)]
    _ = _ := by
      rw [ENNReal.tsum_comm]
      exact tsum_congr (fun _ ↦ tsum_fintype _)

set_option maxHeartbeats 1000000 in
private theorem tsum_weylTruncation_reindex (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (A : Finset Mode) (g : ℕ × ExcitedOccupation → ℝ≥0∞) :
    (∑' i, ENNReal.ofReal (displacedThermalWeight L β m i) * g (truncateDisplacedOccupation A i)) =
      ∑' j, ENNReal.ofReal (displacedThermalTruncatedWeight L β m A j) * g j := by
  rw [← ENNReal.tsum_fiberwise (fun i ↦ ENNReal.ofReal (displacedThermalWeight L β m i) *
    g (truncateDisplacedOccupation A i)) (truncateDisplacedOccupation A)]
  apply tsum_congr
  intro j
  rw [tsum_congr (fun i : (truncateDisplacedOccupation A ⁻¹' {j}) ↦
    congrArg (fun u ↦ ENNReal.ofReal (displacedThermalWeight L β m i.val) * g u)
      (Set.mem_singleton_iff.mp i.property)),
    ENNReal.tsum_mul_right]
  let t := truncateDisplacedOccupation A ⁻¹' {j}
  let p := displacedThermalWeight L β m
  have hs : Summable (fun i : t ↦ p i.val) := (displacedThermalWeight_hasSum L hβ hm).summable.subtype t
  have he := ENNReal.ofReal_tsum_of_nonneg (fun i : t ↦ (displacedThermalWeight_pos L β m i.val).le) hs
  exact congrArg (fun u : ℝ≥0∞ ↦ u * g j) he.symm

set_option maxHeartbeats 2000000 in
/-- The vacuum-replacement truncation measured in positions is the
finite thermal matrix measure on the same physical torus sectors. -/
theorem weylDisplacedThermalTruncatedPosition_eq_finiteMassive
    (L : SideLength) (A : Finset Mode) (hA : (0 : Mode) ∈ A)
    {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (D : ℝ) :
    weylDisplacedThermalTruncatedPosition L hβ hm D A =
      scatteringFiniteMassiveThermalPosition L A hβ hm D := by
  let B := displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D))
  let T := truncateDisplacedOccupation A
  ext S hS
  have hMeas : Measurable (fun i ↦ displacedOccupationBornLaw L (B (T i))) := measurable_weylLabels _
  change ((weylOccupationLabelMeasure L β m).bind
    (fun i ↦ displacedOccupationBornLaw L (B (T i)))) S = _
  rw [Measure.bind_apply hS hMeas.aemeasurable, weylOccupationLabelMeasure, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ (measurable_weylLabels _)]
  rw [tsum_weylTruncation_reindex L hβ hm A (fun j ↦ displacedOccupationBornLaw L (B j) S)]
  unfold scatteringFiniteMassiveThermalPosition scatteringFiniteThermalPosition
  rw [Measure.sum_apply _ hS]
  simp_rw [displacedOccupationBornLaw, Measure.sum_apply _ hS, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro n
  simp_rw [Measure.map_apply (measurable_coherentPosition_mk _) hS,
    withDensity_apply _ ((measurable_coherentPosition_mk _) hS)]
  let s := (fun X : Configuration ⟨n, L⟩ ↦ (⟨n, X⟩ : CoherentPositionConfiguration (Torus L))) ⁻¹' S
  let μ := (volume : Measure (Configuration ⟨n, L⟩)).restrict s
  let p := displacedThermalTruncatedWeight L β m A
  let f (i : ℕ × ExcitedOccupation) (X : Configuration ⟨n, L⟩) :=
    ENNReal.ofReal (‖(displacedOccupationSectorProjection L n (B i)).val X‖ ^ 2)
  have hMeasF (i) : Measurable (f i) :=
    ((Lp.stronglyMeasurable (displacedOccupationSectorProjection L n (B i)).val).measurable.norm.pow_const 2).ennreal_ofReal
  have hTerm (i) : ENNReal.ofReal (p i) * (∫⁻ X, f i X ∂μ) =
      ∫⁻ X, ENNReal.ofReal (p i) * f i X ∂μ :=
    (lintegral_const_mul _ (hMeasF i)).symm
  change (∑' i, ENNReal.ofReal (p i) * ∫⁻ X, f i X ∂μ) = _
  simp_rw [hTerm]
  rw [← lintegral_tsum (f := fun i X ↦ ENNReal.ofReal (p i) * f i X)
    (fun i ↦ (measurable_const.mul (hMeasF i)).aemeasurable)]
  exact lintegral_congr_ae (ae_restrict_of_ae (finiteMassiveSectorDensity_ae_eq_bornSum L hA hβ hm D n).symm)

/-- The actual finite spectral truncation has the finite Gaussian Cox
position law whenever the constant oscillator is retained. -/
theorem weylDisplacedThermalTruncatedPosition_eq_cox
    (L : SideLength) (A : Finset Mode) (hA : (0 : Mode) ∈ A)
    {β m D : ℝ} (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D) :
    weylDisplacedThermalTruncatedPosition L hβ hm D A =
      (scatteringFiniteModeCoherentLaw (fun k : A ↦ massiveIdealModeWeight L β m k.val)).bind
        (fun z ↦ coherentPoissonPosition (coherentIntensity volume
          (fun x ↦ (Real.sqrt D : ℂ) + scatteringFiniteModeAmplitude L A z x))) := by
  rw [weylDisplacedThermalTruncatedPosition_eq_finiteMassive L A hA hβ hm D,
    scatteringFiniteMassiveThermalPosition_eq_cox L A hA hβ hm hD]

end
end BoseEinstein
