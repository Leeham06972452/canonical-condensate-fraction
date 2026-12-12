import BoseEinstein.CanonicalAnnularEnergyInputs

/-! # Sharp scattering on finite healing-scale auxiliary tori -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology
open private bounded_densityDilation_eq_localTorusScaled hardSphere_densityDilation_eq_radius
  exists_shellAttenuation from BoseEinstein.CanonicalAnnularEnergyInputs

noncomputable section

/-- The spatially averaged normalized annular scattering observable of a
physical auxiliary Fock trial. -/
def FockSpectralTrial.auxiliaryAnnularMean {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) {r : ℝ} (hr : 0 < r) : ℝ :=
  s.sharpScatteringObservableMean (annularScatteringFockOperator L hr) / L.val ^ 3

theorem FockSpectralTrial.auxiliaryAnnularMean_nonneg {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) {r : ℝ} (hr : 0 < r) :
    0 ≤ s.auxiliaryAnnularMean hr := by
  apply div_nonneg _ (pow_nonneg L.property.le 3)
  apply tsum_nonneg
  refine s.weightedSectorObservable_nonneg (fun n hn ↦ ?_)
  unfold SectorSpectralTrial.sharpScatteringObservableMean
  apply tsum_nonneg
  intro i
  apply mul_nonneg ((s.sector n hn).weight_nonneg i)
  exact torusScatteringFockOperator_nonneg L r (measurable_sharpScatteringAnnulusDensity r)
    (sharpScatteringAnnulus_data hr).2.2.2.choose (sharpScatteringAnnulus_data hr).2.2.2.choose_spec _ _

private theorem summable_auxiliaryAnnular_of_bounded {L : SideLength}
    (v : BoundedRepulsion) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hFit : 3 * r ≤ L.val / 2) (hRange : δ * v.range < r / 2)
    (s : FockSpectralTrial L (.bounded (v.localTorusScaled hδ))) (hE : Summable s.weightedSectorEnergy) :
    Summable (s.weightedSectorObservable (fun n t ↦
      t.sharpScatteringObservableMean (annularScatteringFockOperator L hr n))) := by
  obtain ⟨C, _, hForm⟩ := exists_sharpScattering_scaledFock_formBound
  have hData := sharpScatteringAnnulus_data hr
  let _ := hData.1
  have hBound := hForm L v hδ (P := -Real.log 1) (ε := 1 / 2) (by norm_num) hr hFit hRange
    (measurable_sharpScatteringAnnulusDensity r) (sharpScatteringAnnulusDensity_zero hr)
    hData.2.2.2.choose hData.2.2.2.choose_spec hData.2.1 hData.2.2.1 (by norm_num)
  exact (s.sharpScatteringLower (u := 1) hE (annularScatteringFockOperator L hr) (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1) (mul_pos hδ v.scatteringLength_pos)
    (torusScatteringFockOperator_nonneg L r (measurable_sharpScatteringAnnulusDensity r)
      hData.2.2.2.choose hData.2.2.2.choose_spec) hBound).1.summable

/-- At finite healing scale the isolated-shell sector means are summable
with the physical number weights. -/
theorem summable_auxiliaryAnnular_of_densityDilation {L : SideLength} (v : Interaction)
    {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hFit : 3 * r ≤ L.val / 2)
    (hRange : ρ ^ (1 / 3 : ℝ) * confinementRange v < r / 2)
    (s : FockSpectralTrial L (v.densityDilation hρ)) (hE : Summable s.weightedSectorEnergy) :
    Summable (s.weightedSectorObservable (fun n t ↦
      t.sharpScatteringObservableMean (annularScatteringFockOperator L hr n))) := by
  let δ := ρ ^ (1 / 3 : ℝ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hρ _
  cases v with
  | bounded v =>
    change δ * v.range < r / 2 at hRange
    let u := δ * v.scatteringLength
    have hu : 0 < u := mul_pos hδ v.scatteringLength_pos
    have hScale : u / v.scatteringLength = δ := mul_div_cancel_right₀ _ v.scatteringLength_pos.ne'
    have hδ' := div_pos hu v.scatteringLength_pos
    have hEq := bounded_densityDilation_eq_localTorusScaled v hρ hu rfl
    generalize (Interaction.bounded v).densityDilation hρ = w at *
    subst w
    exact summable_auxiliaryAnnular_of_bounded v hδ' hr hFit
      (by simpa only [hScale] using hRange) s hE
  | hardSphere a =>
    change δ * a.val < r / 2 at hRange
    let u := δ * a.val
    have hu : 0 < u := mul_pos hδ a.property
    let f := boundedStepRepulsion (a.val / 2) 1 (half_pos a.property) one_pos
    let g := f.localTorusScaled hδ
    have hf : f.range ≤ a.val := half_le_self a.property.le
    have hg : g.range ≤ u := mul_le_mul_of_nonneg_left hf hδ.le
    have hEq := hardSphere_densityDilation_eq_radius a hρ hu rfl
    generalize (Interaction.hardSphere a).densityDilation hρ = w at *
    subst w
    let t := s.hardSphereToBounded g hg
    have ht : Summable t.weightedSectorEnergy :=
      hE.congr fun n ↦ (s.hardSphereToBounded_weightedSectorEnergy g hg n).symm
    exact summable_auxiliaryAnnular_of_bounded f hδ hr hFit
      ((mul_le_mul_of_nonneg_left hf hδ.le).trans_lt hRange) t ht

set_option maxHeartbeats 1800000 in
/-- The energy of the actual density-dilated Fock trial bounds its annular
observable on any growing torus above the healing scale. The constants
are uniform in the annulus radius and in the inverse temperature above
a fixed positive floor. -/
theorem exists_densityDilation_auxiliaryAnnular_freeEnergy_lower
    (v : Interaction) {β₀ D M κ : ℝ} (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hκ : 0 < κ) (hκ₁ : κ < 1) :
    ∃ C > (0 : ℝ), ∃ u₀ > (0 : ℝ), ∀ (L : SideLength) {ρ : ℝ} (hρ : 0 < ρ)
      {β r : ℝ} (hβ : β₀ ≤ β) (hr : 0 < r),
      let u := ρ ^ (1 / 3 : ℝ) * v.scatteringLength
      1 ≤ L.val → u ≤ u₀ → u ≤ r → r ≤ 1 → 3 * r ≤ L.val / 2 →
      u ^ (-(1 / 2 : ℝ)) ≤ L.val → ρ ^ (1 / 3 : ℝ) * confinementRange v < r / 2 →
      ∀ s : FockSpectralTrial L (v.densityDilation hρ), Summable s.weightedSectorEnergy →
      s.meanParticles / L.val ^ 3 ≤ D →
      let e := s.rescaledFreeEnergy (hβ₀.trans_le hβ) / L.val ^ 3 + idealContinuumLogPressure β / β
      e ≤ M * u →
      κ * s.auxiliaryAnnularMean hr - C * (r + u ^ 2 / r ^ 3 + u ^ (3 / 16 : ℝ)) ≤ e / u := by
  cases v with
  | bounded v =>
    obtain ⟨ε, hε, hAtt⟩ := exists_shellAttenuation hκ hκ₁ le_rfl
    obtain ⟨C, hC, u₀, hu₀, hLower⟩ := exists_sharpScattering_annularBoundedFock_freeEnergy_lower v
      v.scatteringLength_pos v.scatteringLength_pos hβ₀ hD hM hε
    refine ⟨C, hC, u₀, hu₀, ?_⟩
    intro L ρ hρ β r hβ hr u hL hU hur hr₁ hChart hHeal hRange s hE hN e hBound
    have hu : 0 < u := mul_pos (Real.rpow_pos_of_pos hρ _) v.scatteringLength_pos
    have hRad : (u / v.scatteringLength) * v.range < r / 2 := by
      change ρ ^ (1 / 3 : ℝ) * v.range < r / 2 at hRange
      simpa only [u, Interaction.scatteringLength, mul_div_cancel_right₀ _ v.scatteringLength_pos.ne'] using hRange
    have hEq : (Interaction.bounded v).densityDilation hρ =
        .bounded (v.localTorusScaled (div_pos hu v.scatteringLength_pos)) :=
      bounded_densityDilation_eq_localTorusScaled v hρ hu rfl
    have hMean := s.auxiliaryAnnularMean_nonneg hr
    change κ * s.auxiliaryAnnularMean hr - _ ≤ _
    dsimp only [e] at hBound ⊢
    generalize (Interaction.bounded v).densityDilation hρ = w at *
    subst w
    have h := hLower L hu hβ hr hL hU hur hr₁ hChart hHeal hRad s hE hN hBound
    rw [div_self v.scatteringLength_pos.ne', mul_one] at h
    have hMul := mul_le_mul_of_nonneg_right hAtt hMean
    simp only [mul_one] at hMul
    exact (sub_le_sub_right hMul _).trans h
  | hardSphere a =>
    obtain ⟨a₀, G, ha₀, hG, hRange₀, hGreat, hRatio⟩ :=
      exists_boundedStepRepulsion_scatteringLength_ratio_gt a.property hκ₁
    let f := boundedStepRepulsion a₀ G ha₀ hG
    obtain ⟨ε, hε, hAtt⟩ := exists_shellAttenuation hκ hGreat hRatio.le
    obtain ⟨C, hC, u₀, hu₀, hLower⟩ :=
      exists_sharpScattering_annularHardSphereFock_freeEnergy_lower f a.property
        (show f.range ≤ a.val from hRange₀.le) f.scatteringLength_pos hβ₀ hD hM hε
    refine ⟨C, hC, u₀, hu₀, ?_⟩
    intro L ρ hρ β r hβ hr u hL hU hur hr₁ hChart hHeal hRange s hE hN e hBound
    have hu : 0 < u := mul_pos (Real.rpow_pos_of_pos hρ _) a.property
    have hRad : (u / a.val) * f.range < r / 2 := by
      change ρ ^ (1 / 3 : ℝ) * a.val < r / 2 at hRange
      have hRadius : f.range ≤ a.val := hRange₀.le
      rw [show u / a.val = ρ ^ (1 / 3 : ℝ) by
        simp only [u, Interaction.scatteringLength, mul_div_cancel_right₀ _ a.property.ne']]
      exact (mul_le_mul_of_nonneg_left hRadius (Real.rpow_nonneg hρ.le _)).trans_lt
        hRange
    have hEq : (Interaction.hardSphere a).densityDilation hρ = .hardSphere ⟨u, hu⟩ :=
      hardSphere_densityDilation_eq_radius a hρ hu rfl
    have hMean := s.auxiliaryAnnularMean_nonneg hr
    change κ * s.auxiliaryAnnularMean hr - _ ≤ _
    dsimp only [e] at hBound ⊢
    generalize (Interaction.hardSphere a).densityDilation hρ = w at *
    subst w
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_right hAtt hMean) _).trans
      (hLower L hu hβ hr hL hU hur hr₁ hChart hHeal hRad s hE hN hBound)

/-- The sharp local energy bound follows along the auxiliary joint limit
from the healing-length lower bound and bounded normalized excess. -/
theorem exists_eventually_densityDilation_auxiliaryAnnular_freeEnergy_lower
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ l (𝓝 0)) (L : ι → SideLength)
    (β : ι → ℝ) (hβ : ∀ i, 0 < β i)
    (s : ∀ i, FockSpectralTrial (L i) (v.densityDilation (hρ i)))
    {β₀ D M κ : ℝ} (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hL : Tendsto (fun i ↦ (L i).val) l atTop) :
    let u (i : ι) := ρ i ^ (1 / 3 : ℝ) * v.scatteringLength
    let e (i : ι) := (s i).rescaledFreeEnergy (hβ i) / (L i).val ^ 3 + idealContinuumLogPressure (β i) / β i
    (∀ᶠ i in l, β₀ ≤ β i ∧ u i ^ (-(1 / 2 : ℝ)) ≤ (L i).val ∧
      Summable (s i).weightedSectorEnergy ∧ (s i).meanParticles / (L i).val ^ 3 ≤ D ∧ e i ≤ M * u i) →
    ∃ C > 0, ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 → ∀ᶠ i in l,
      Summable ((s i).weightedSectorObservable (fun n t ↦ t.sharpScatteringObservableMean
        (annularScatteringFockOperator (L i) hr n))) ∧
      κ * (s i).auxiliaryAnnularMean hr - C * (r + (u i) ^ 2 / r ^ 3 + (u i) ^ (3 / 16 : ℝ)) ≤
        e i / u i := by
  intro u e hBudget
  let δ (i : ι) := ρ i ^ (1 / 3 : ℝ)
  have hδ₀ : Tendsto δ l (𝓝 0) := by
    have hPow := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    simpa only [δ, Function.comp_def, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using hPow
  have hu₀ : Tendsto u l (𝓝 0) := by simpa only [zero_mul] using hδ₀.mul_const v.scatteringLength
  have hRange : Tendsto (fun i ↦ δ i * confinementRange v) l (𝓝 0) := by
    simpa only [zero_mul] using hδ₀.mul_const (confinementRange v)
  obtain ⟨C, hC, u₀, hU, hLo⟩ := exists_densityDilation_auxiliaryAnnular_freeEnergy_lower v
    hβ₀ hD hM hκ hκ₁
  refine ⟨C, hC, fun {r} hr hr₁ ↦ ?_⟩
  filter_upwards [hBudget, hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (6 * r),
    hu₀.eventually_lt_const hU, hu₀.eventually_lt_const hr, hRange.eventually_lt_const (half_pos hr)] with
    i hi hL₁ hL₂ hui hur hRi
  obtain ⟨hβi, hHeal, hE, hN, hBound⟩ := hi
  have hFit : 3 * r ≤ (L i).val / 2 := by linarith only [hL₂]
  exact ⟨summable_auxiliaryAnnular_of_densityDilation v (hρ i) hr hFit hRi (s i) hE,
    hLo (L i) (hρ i) hβi hr hL₁ hui.le hur.le hr₁ hFit hHeal hRi (s i) hE hN hBound⟩

end
end BoseEinstein
