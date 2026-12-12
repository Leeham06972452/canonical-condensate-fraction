import BoseEinstein.SharpScatteringErrorAbsorptionPhysical
import BoseEinstein.SharpScatteringErrorAbsorptionFreeEnergy
import BoseEinstein.LocalTorusSpectralBound

/-!
# Physical step comparison for the hard-sphere form

An interior bounded repulsion has zero expectation on the zero-extended
hard-sphere sector. The inverse-square scaled physical step thus preserves the
kinetic form and gives a scattering coefficient arbitrarily close to the hard
core radius.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped Topology

noncomputable section

theorem boundedRepulsion_pairEnergy_eq_zero_of_hardSphereDomain (b : Box) (v : BoundedRepulsion)
    {a : ℝ} (hv : v.range ≤ a) {X : Configuration b} (hX : X ∈ hardSphereDomain b a) :
    (Interaction.bounded v).pairEnergy b X = 0 := by
  unfold Interaction.pairEnergy
  refine Finset.sum_eq_zero (fun i _ ↦ Finset.sum_eq_zero (fun j hj ↦ ?_))
  have hij := (Finset.mem_filter.mp hj).2.ne
  exact boundedRepulsion_periodize_eq_zero_of_range_lt b.side v (X i) (X j)
    (hv.trans_lt ((mem_hardSphereDomain_iff_ne b a X).1 hX i j hij))

/-- The periodized potential energy density vanishes almost everywhere,
including configurations on which the hard-sphere wave is zero-extended. -/
theorem boundedRepulsion_pairEnergy_mul_hardSphereDensity_ae_zero (b : Box)
    (v : BoundedRepulsion) {a : ℝ} (hv : v.range ≤ a) (ψ : HardSphereL2 b a) :
    (fun X ↦ (Interaction.bounded v).pairEnergy b X * ‖ψ.val.val X‖ ^ 2) =ᵐ[volume]
      (fun _ ↦ 0) := by
  filter_upwards [(mem_hardSphereSubmodule b a ψ.val).1 ψ.property] with X hX
  by_cases hAllowed : X ∈ hardSphereDomain b a
  · rw [boundedRepulsion_pairEnergy_eq_zero_of_hardSphereDomain b v hv hAllowed, zero_mul]
  · rw [hX hAllowed, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]

theorem boundedRepulsion_expectation_eq_zero_of_mem_hardSphereForm (b : Box)
    (v : BoundedRepulsion) (a : {a : ℝ // 0 < a}) (hv : v.range ≤ a.val)
    (w : Jet b) (hw : w ∈ formDomain b (.hardSphere a)) :
    (∫ X, (Interaction.bounded v).pairEnergy b X * ‖w.1 X‖ ^ 2) = 0 := by
  obtain ⟨ψ, hψ⟩ := formDomain_supported_hardSphere b a w hw
  rw [← hψ, integral_congr_ae (boundedRepulsion_pairEnergy_mul_hardSphereDensity_ae_zero b v hv ψ),
    integral_zero]

/-- The inverse-square scaling of the physical interaction has exactly the
radial value used in the local scattering form after kinetic conversion. -/
theorem BoundedRepulsion.rescaledKineticCoefficient_mul_localTorusScaled_value
    (v : BoundedRepulsion) {s : ℝ} (hs : 0 < s) (x : Position) :
    rescaledKineticCoefficient * (v.localTorusScaled hs).value x = v.rescaledRadialValue s ‖x‖ := by
  change rescaledKineticCoefficient * ((s ^ 2)⁻¹ * v.radialValue (‖x‖ / s)) =
    rescaledKineticCoefficient * v.radialValue (‖x‖ / s) / s ^ 2
  rw [div_eq_mul_inv]
  ring

theorem boundedStepRepulsion_localTorusScaled_range_le_hardSphere
    {a a₀ M u : ℝ} (ha : 0 < a) (ha₀ : 0 < a₀) (hM : 0 < M) (ha₀a : a₀ ≤ a) (hu : 0 < u) :
    ((boundedStepRepulsion a₀ M ha₀ hM).localTorusScaled (div_pos hu ha)).range ≤ u := by
  change u / a * a₀ ≤ u
  exact (mul_le_mul_of_nonneg_left ha₀a (div_nonneg hu.le ha.le)).trans_eq
    (div_mul_cancel₀ u ha.ne')

/-- The scaled physical step lies inside the hard core at the dilute scale
`u` and has zero form expectation. -/
theorem boundedStepRepulsion_localTorusScaled_expectation_eq_zero (b : Box)
    {a a₀ M u : ℝ} (ha : 0 < a) (ha₀ : 0 < a₀) (hM : 0 < M) (ha₀a : a₀ ≤ a)
    (hu : 0 < u) (w : Jet b) (hw : w ∈ formDomain b (.hardSphere ⟨u, hu⟩)) :
    (∫ X, (Interaction.bounded ((boundedStepRepulsion a₀ M ha₀ hM).localTorusScaled
      (div_pos hu ha))).pairEnergy b X * ‖w.1 X‖ ^ 2) = 0 :=
  boundedRepulsion_expectation_eq_zero_of_mem_hardSphereForm b _ ⟨u, hu⟩
    (boundedStepRepulsion_localTorusScaled_range_le_hardSphere ha ha₀ hM ha₀a hu) w hw

theorem quadraticEnergy_bounded_eq_hardSphere (b : Box)
    (v : BoundedRepulsion) (a : {a : ℝ // 0 < a}) (hv : v.range ≤ a.val)
    (w : Jet b) (hw : w ∈ formDomain b (.hardSphere a)) :
    quadraticEnergy b (.bounded v) w = quadraticEnergy b (.hardSphere a) w := by
  unfold quadraticEnergy
  rw [boundedRepulsion_expectation_eq_zero_of_mem_hardSphereForm b v a hv w hw]
  simp [Interaction.pairEnergy]

/-- A hard-sphere jet is a bounded-potential jet with the same wavefunction
and Fourier gradient. -/
def hardSphereFormToBounded {b : Box} {a : {a : ℝ // 0 < a}} (v : BoundedRepulsion)
    (w : hilbertFormDomain b (.hardSphere a)) : hilbertFormDomain b (.bounded v) :=
  ⟨w.val, (mem_hilbertFormDomain b (.bounded v) w.val).2 (by
    have hw := (mem_hilbertFormDomain b (.hardSphere a) w.val).1 w.property
    exact (mem_formDomain_bounded_iff b v _).2
      ⟨hasFourierGradient_of_mem_formDomain b (.hardSphere a) hw, hw.2⟩)⟩

@[simp] theorem formEmbedding_hardSphereFormToBounded {b : Box} {a : {a : ℝ // 0 < a}}
    (v : BoundedRepulsion) (w : hilbertFormDomain b (.hardSphere a)) :
    formEmbedding b (.bounded v) (hardSphereFormToBounded v w) = formEmbedding b (.hardSphere a) w :=
  rfl

/-- Retype a physical sector trial in the interior bounded comparison form,
retaining the same spectral weights, orthonormal waves and energies. -/
def SectorSpectralTrial.hardSphereToBounded {b : Box} {a : {a : ℝ // 0 < a}}
    (s : SectorSpectralTrial b (.hardSphere a)) (v : BoundedRepulsion) (hv : v.range ≤ a.val) :
    SectorSpectralTrial b (.bounded v) where
  Index := s.Index
  state i := hardSphereFormToBounded v (s.state i)
  orthonormal_state := s.orthonormal_state
  weight := s.weight
  weight_nonneg := s.weight_nonneg
  weight_sum := s.weight_sum
  energy_summable := s.energy_summable.congr fun i ↦ by
    change s.weight i * quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b (s.state i).val) =
      s.weight i * quadraticEnergy b (.bounded v) (hilbertJetEquiv b (s.state i).val)
    rw [quadraticEnergy_bounded_eq_hardSphere b v a hv _
      ((mem_hilbertFormDomain b (.hardSphere a) _).1 (s.state i).property)]

@[simp] theorem SectorSpectralTrial.hardSphereToBounded_energy {b : Box} {a : {a : ℝ // 0 < a}}
    (s : SectorSpectralTrial b (.hardSphere a)) (v : BoundedRepulsion) (hv : v.range ≤ a.val) :
    (s.hardSphereToBounded v hv).energy = s.energy := by
  apply tsum_congr
  intro i
  change s.weight i * quadraticEnergy b (.bounded v) (hilbertJetEquiv b (s.state i).val) =
    s.weight i * quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b (s.state i).val)
  rw [quadraticEnergy_bounded_eq_hardSphere b v a hv _
    ((mem_hilbertFormDomain b (.hardSphere a) _).1 (s.state i).property)]

/-- Apply the same comparison simultaneously to every occupied Fock sector. -/
def FockSpectralTrial.hardSphereToBounded {L : SideLength} {a : {a : ℝ // 0 < a}}
    (s : FockSpectralTrial L (.hardSphere a)) (v : BoundedRepulsion) (hv : v.range ≤ a.val) :
    FockSpectralTrial L (.bounded v) where
  numberWeight := s.numberWeight
  numberWeight_nonneg := s.numberWeight_nonneg
  numberWeight_sum := s.numberWeight_sum
  number_summable := s.number_summable
  sector n hn := (s.sector n hn).hardSphereToBounded v hv

@[simp] theorem FockSpectralTrial.hardSphereToBounded_weightedSectorEnergy
    {L : SideLength} {a : {a : ℝ // 0 < a}} (s : FockSpectralTrial L (.hardSphere a))
    (v : BoundedRepulsion) (hv : v.range ≤ a.val) (n : ℕ) :
    (s.hardSphereToBounded v hv).weightedSectorEnergy n = s.weightedSectorEnergy n := by
  by_cases hn : 0 < s.numberWeight n
  · simp only [FockSpectralTrial.weightedSectorEnergy, FockSpectralTrial.hardSphereToBounded,
      dite_eq_left hn, SectorSpectralTrial.hardSphereToBounded_energy]
  · have hn' : ¬0 < (s.hardSphereToBounded v hv).numberWeight n := hn
    simp only [FockSpectralTrial.weightedSectorEnergy, dite_eq_right hn', dite_eq_right hn]

@[simp] theorem SectorSpectralTrial.hardSphereToBounded_pairEnergyMean
    {b : Box} {a : {a : ℝ // 0 < a}} (s : SectorSpectralTrial b (.hardSphere a))
    (v : BoundedRepulsion) (hv : v.range ≤ a.val) :
    (s.hardSphereToBounded v hv).pairEnergyMean = 0 := by
  have hZero (i : s.Index) : (∫ X, (Interaction.bounded v).pairEnergy b X *
      ‖(formEmbedding b (.hardSphere a) (s.state i)).val X‖ ^ 2) = 0 := by
    rw [formEmbedding_val]
    exact boundedRepulsion_expectation_eq_zero_of_mem_hardSphereForm b v a hv _
      ((mem_hilbertFormDomain b (.hardSphere a) _).1 (s.state i).property)
  simp only [SectorSpectralTrial.pairEnergyMean, SectorSpectralTrial.hardSphereToBounded,
    formEmbedding_hardSphereFormToBounded, hZero, mul_zero, tsum_zero]

@[simp] theorem FockSpectralTrial.hardSphereToBounded_pairEnergyMean
    {L : SideLength} {a : {a : ℝ // 0 < a}} (s : FockSpectralTrial L (.hardSphere a))
    (v : BoundedRepulsion) (hv : v.range ≤ a.val) :
    (s.hardSphereToBounded v hv).pairEnergyMean = 0 := by
  unfold FockSpectralTrial.pairEnergyMean
  calc
    _ = ∑' _ : ℕ, (0 : ℝ) := by
      apply tsum_congr
      intro n
      unfold FockSpectralTrial.weightedSectorObservable
      split
      · simp only [FockSpectralTrial.hardSphereToBounded,
          SectorSpectralTrial.hardSphereToBounded_pairEnergyMean, mul_zero]
      · rfl
    _ = 0 := tsum_zero

@[simp] theorem FockSpectralTrial.hardSphereToBounded_modeProbability
    {L : SideLength} {a : {a : ℝ // 0 < a}} (s : FockSpectralTrial L (.hardSphere a))
    (v : BoundedRepulsion) (hv : v.range ≤ a.val) :
    (s.hardSphereToBounded v hv).modeProbability = s.modeProbability :=
  rfl

@[simp] theorem FockSpectralTrial.hardSphereToBounded_meanParticles
    {L : SideLength} {a : {a : ℝ // 0 < a}} (s : FockSpectralTrial L (.hardSphere a))
    (v : BoundedRepulsion) (hv : v.range ≤ a.val) :
    (s.hardSphereToBounded v hv).meanParticles = s.meanParticles :=
  rfl

@[simp] theorem FockSpectralTrial.hardSphereToBounded_freeEnergy
    {L : SideLength} {a : {a : ℝ // 0 < a}} (s : FockSpectralTrial L (.hardSphere a))
    (v : BoundedRepulsion) (hv : v.range ≤ a.val) (T : Temperature) :
    (s.hardSphereToBounded v hv).freeEnergy T = s.freeEnergy T := by
  have hEntropy : (s.hardSphereToBounded v hv).weightedSectorEntropy = s.weightedSectorEntropy := rfl
  simp only [FockSpectralTrial.freeEnergy, FockSpectralTrial.hardSphereToBounded_weightedSectorEnergy,
    hEntropy]
  rfl

@[simp] theorem FockSpectralTrial.hardSphereToBounded_rescaledFreeEnergy
    {L : SideLength} {a : {a : ℝ // 0 < a}} (s : FockSpectralTrial L (.hardSphere a))
    (v : BoundedRepulsion) (hv : v.range ≤ a.val) {β : ℝ} (hβ : 0 < β) :
    (s.hardSphereToBounded v hv).rescaledFreeEnergy hβ = s.rescaledFreeEnergy hβ := by
  simp only [FockSpectralTrial.rescaledFreeEnergy, FockSpectralTrial.hardSphereToBounded_freeEnergy]

@[simp] theorem FockSpectralTrial.hardSphereToBounded_rescaledEnergyAboveKinetic
    {L : SideLength} {a : {a : ℝ // 0 < a}} (s : FockSpectralTrial L (.hardSphere a))
    (v : BoundedRepulsion) (hv : v.range ≤ a.val) :
    (s.hardSphereToBounded v hv).rescaledEnergyAboveKinetic = s.rescaledEnergyAboveKinetic := by
  simp only [FockSpectralTrial.rescaledEnergyAboveKinetic,
    FockSpectralTrial.hardSphereToBounded_weightedSectorEnergy,
    FockSpectralTrial.hardSphereToBounded_modeProbability]

/-- A step supported strictly inside the core can recover any fixed fraction
below one of the hard-sphere scattering length. -/
theorem exists_boundedStepRepulsion_scatteringLength_ratio_gt {a θ : ℝ} (ha : 0 < a) (hθ : θ < 1) :
    ∃ (a₀ M : ℝ) (ha₀ : 0 < a₀) (hM : 0 < M), a₀ < a ∧
      θ < (boundedStepRepulsion a₀ M ha₀ hM).scatteringLength / a ∧
      (boundedStepRepulsion a₀ M ha₀ hM).scatteringLength / a < 1 := by
  obtain ⟨a₀, hLow, ha₀a⟩ := exists_between (max_lt ha (by simpa using mul_lt_mul_of_pos_right hθ ha))
  have ha₀ : 0 < a₀ := (le_max_left _ _).trans_lt hLow
  have hθa₀ : θ * a < a₀ := (le_max_right _ _).trans_lt hLow
  have hEventually := (tendsto_boundedBarrierScatteringLength ha₀).eventually (eventually_gt_nhds hθa₀)
  obtain ⟨M, hM, hMLength⟩ := ((eventually_gt_atTop (0 : ℝ)).and hEventually).exists
  refine ⟨a₀, M, ha₀, hM, ha₀a, ?_, ?_⟩
  · rw [boundedStepRepulsion_scatteringLength ha₀ hM]
    exact (lt_div_iff₀ ha).2 hMLength
  · rw [boundedStepRepulsion_scatteringLength ha₀ hM]
    exact (div_lt_one ha).2 ((boundedBarrierScatteringLength_pos_lt ha₀ hM).2.trans ha₀a)

/-- The comparison ratio tends jointly to one as the step radius increases
to the hard-core radius and the step height tends to infinity. -/
theorem tendsto_boundedBarrierScatteringLength_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun p : ℝ × ℝ ↦ boundedBarrierScatteringLength p.1 p.2 / a)
      ((𝓝[<] a) ×ˢ atTop) (𝓝 1) := by
  let f : Filter (ℝ × ℝ) := (𝓝[<] a) ×ˢ atTop
  let k (p : ℝ × ℝ) := Real.sqrt (p.2 / 2)
  have hRadius : Tendsto Prod.fst f (𝓝 a) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have hK : Tendsto k f atTop :=
    (Real.tendsto_sqrt_atTop.comp
      ((tendsto_div_const_atTop_of_pos (by norm_num : 0 < (2 : ℝ))).2 tendsto_id)).comp tendsto_snd
  have hError : Tendsto (fun p : ℝ × ℝ ↦ Real.tanh (k p * p.1) / k p) f (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero.comp hK)
    · filter_upwards [hRadius.eventually (eventually_gt_nhds ha),
        hK.eventually (eventually_gt_atTop (0 : ℝ))] with p hp hk
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (div_nonneg ((Real.sinh_pos_iff.2 (mul_pos hk hp)).le)
        (Real.cosh_pos _).le) hk.le
    · filter_upwards [hK.eventually (eventually_gt_atTop (0 : ℝ))] with p hk
      change Real.tanh (k p * p.1) / k p ≤ (k p)⁻¹
      rw [← one_div]
      exact div_le_div_of_nonneg_right (Real.tanh_lt_one _).le hk.le
  have hLimit := (hRadius.sub hError).div_const a
  rw [sub_zero, div_self ha.ne'] at hLimit
  exact hLimit

/-- Fix the physical step and its comparison ratio before choosing the dilute
parameter. The local range and potential mass then have the required bounds
uniformly for sufficiently small `u`. -/
theorem exists_hardSphereStep_sharpScattering_parameters {a θ l : ℝ}
    (ha : 0 < a) (hθ : θ < 1) (hl : 0 < l) :
    ∃ (a₀ M : ℝ) (ha₀ : 0 < a₀) (hM : 0 < M), a₀ < a ∧
      let v := boundedStepRepulsion a₀ M ha₀ hM
      θ < v.scatteringLength / a ∧ v.scatteringLength / a < 1 ∧
      ∃ u₀ > (0 : ℝ), ∀ {u : ℝ} (hu : 0 < u), u ≤ u₀ →
        let s := u / a
        let r₀ := s * v.range
        let aStep := s * v.scatteringLength
        (v.localTorusScaled (div_pos hu ha)).range ≤ u ∧ u ≤ l ∧
        0 < aStep ∧ aStep < r₀ ∧ r₀ < l / 2 ∧ aStep / u = v.scatteringLength / a ∧
        (∫ x in Metric.ball (0 : Position) l, v.rescaledRadialValue s ‖x‖ / 2) ≤
          (v.sharpScatteringMass / a) * u ∧
        ∀ r ∈ Set.Ioo (l / 2) l, HasNormalizedScatteringProfile (v.rescaledRadialValue s) aStep r := by
  obtain ⟨a₀, M, ha₀, hM, ha₀a, hLower, hUpper⟩ :=
    exists_boundedStepRepulsion_scatteringLength_ratio_gt ha hθ
  let v := boundedStepRepulsion a₀ M ha₀ hM
  have hLength : 0 < v.scatteringLength := by
    change 0 < (boundedStepRepulsion a₀ M ha₀ hM).scatteringLength
    rw [boundedStepRepulsion_scatteringLength ha₀ hM]
    exact (boundedBarrierScatteringLength_pos_lt ha₀ hM).1
  obtain ⟨u₀, hu₀, hParams⟩ := v.exists_sharpScattering_rescaled_parameters ha hl
  refine ⟨a₀, M, ha₀, hM, ha₀a, hLower, hUpper, u₀, hu₀, fun {u} hu hU ↦ ?_⟩
  obtain ⟨hul, _, hStepRange, hRange, hMass, hProfile⟩ := hParams hu hU
  refine ⟨boundedStepRepulsion_localTorusScaled_range_le_hardSphere ha ha₀ hM ha₀a.le hu,
    hul, mul_pos (div_pos hu ha) hLength, hStepRange, hRange, ?_, hMass, hProfile⟩
  change (u / a) * v.scatteringLength / u = v.scatteringLength / a
  field_simp [hu.ne', ha.ne']

end
end BoseEinstein
