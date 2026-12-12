import BoseEinstein.ExchangeFillingNativeOneLabelKinetic

/-! Exterior and chart-boundary control for the one-label kinetic integral. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped Topology
noncomputable section

open private exchangeFillingChartCos exchangeFillingChartSin from BoseEinstein.ExchangeFillingLabelledSmoothWave
open private exchangeOneBodyCosine exchangeOneBodySignedSine from BoseEinstein.ExchangeFillingOneBodyWave

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "Point" => ExchangeFillingChartPoint L M M
local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private theorem exchangeFillingZone_notMem_of_outside (S : SideLength) (c : Torus S)
    {H δ : ℝ} (hS : H ≤ S.val) (hδ : 0 < δ) {y : Torus S}
    (hy : y ∉ localExchangeCell S c H) :
    y ∉ localExchangeProject S c '' localExchangeInset H δ := by
  rintro ⟨z, hz, rfl⟩
  have hA : z ∈ localHalfOpenCube 0 H := localExchangeInset_subset hδ hz
  apply hy
  change localExchangeLift S c (localExchangeProject S c z) ∈ localHalfOpenCube 0 H
  rwa [localExchangeLift_project S c z (localExchange_cube_subset hS hA)]

private theorem exchangeFillingZone_eq_zero_of_outside (S : SideLength) (c : Torus S)
    {H δ : ℝ} {φ : (Fin 3 → ℝ) → ℝ} (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    {y : Torus S} (hy : y ∉ localExchangeProject S c '' localExchangeInset H δ) :
    localExchangeAngle S c φ y = 0 := by
  by_contra hn
  exact hy ⟨_, hSupport hn, localExchangeProject_lift S c y⟩

private theorem exchangeFillingZone_eventually_outside (S : SideLength) (c : Torus S)
    {H δ : ℝ} {y : Torus S} (hy : y ∉ localExchangeProject S c '' localExchangeInset H δ)
    (j : Fin 3) :
    ∀ᶠ t in 𝓝 0, y + exchangeTorusShift S j t ∉ localExchangeProject S c '' localExchangeInset H δ := by
  have hCompact : IsCompact (localExchangeInset H δ) :=
    isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have hClosed := (hCompact.image (continuous_localExchangeProject S c)).isClosed
  have hC : Continuous (fun t ↦ y + exchangeTorusShift S j t) :=
    continuous_const.add ((continuous_localTorusPositionProject S).comp (continuous_id.smul continuous_const))
  have hShift : Tendsto (fun t ↦ y + exchangeTorusShift S j t) (𝓝 0) (𝓝 y) := by
    have hAt : Tendsto (fun t ↦ y + exchangeTorusShift S j t) (𝓝 0) (𝓝 (y + exchangeTorusShift S j 0)) :=
      hC.continuousAt
    simpa only [exchangeTorusShift_zero, add_zero] using hAt
  exact hShift.eventually (hClosed.isOpen_compl.mem_nhds hy)

omit [Fintype ι] in
/-- On the physical exterior, the native coordinate rotation leaves
the directional kinetic wave unchanged. -/
theorem exchangeFillingOneLabelDerivative_eq_exterior_physical {H δ : ℝ}
    (hL : H ≤ L.val) (hδ : 0 < δ)
    {φ : (Fin 3 → ℝ) → ℝ} (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    (a : ι) (j : Fin 3) (x : ι → Point) (U : (ι → Point) → ℂ)
    {y : Torus L} (hy : y ∉ localExchangeCell L o H) :
    exchangeFillingDirectionalDerivative a j (exchangeFillingPointwiseChartStep o p H φ a U)
      (Function.update x a (Sum.inl (Sum.inl y))) =
      exchangeFillingDirectionalDerivative a j U (Function.update x a (Sum.inl (Sum.inl y))) := by
  unfold exchangeFillingDirectionalDerivative
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [exchangeFillingZone_eventually_outside L o
    (exchangeFillingZone_notMem_of_outside L o hL hδ hy) j] with t ht
  have hφ := exchangeFillingZone_eq_zero_of_outside L o hSupport ht
  simp [exchangeFillingShiftAt, exchangeFillingShiftPoint, exchangeFillingPointwiseChartStep,
    exchangeOneBodyCosine, exchangeOneBodySignedSine, Function.comp_apply, hφ]

omit [Fintype ι] in
/-- The auxiliary exterior has the same exact directional invariance. -/
theorem exchangeFillingOneLabelDerivative_eq_exterior_auxiliary {H δ : ℝ}
    (hM : H ≤ M.val) (hδ : 0 < δ)
    {φ : (Fin 3 → ℝ) → ℝ} (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    (a : ι) (j : Fin 3) (x : ι → Point) (U : (ι → Point) → ℂ)
    {y : Torus M} (hy : y ∉ localExchangeCell M p H) :
    exchangeFillingDirectionalDerivative a j (exchangeFillingPointwiseChartStep o p H φ a U)
      (Function.update x a (Sum.inl (Sum.inr y))) =
      exchangeFillingDirectionalDerivative a j U (Function.update x a (Sum.inl (Sum.inr y))) := by
  unfold exchangeFillingDirectionalDerivative
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [exchangeFillingZone_eventually_outside M p
    (exchangeFillingZone_notMem_of_outside M p hM hδ hy) j] with t ht
  have hφ := exchangeFillingZone_eq_zero_of_outside M p hSupport ht
  simp [exchangeFillingShiftAt, exchangeFillingShiftPoint, exchangeFillingPointwiseChartStep,
    exchangeOneBodyCosine, exchangeOneBodySignedSine, hφ]

omit [Fintype ι] in
/-- Discarded output positions are untouched even when differentiated. -/
theorem exchangeFillingOneLabelDerivative_eq_discarded (H : ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    (a : ι) (j : Fin 3) (x : ι → Point) (U : (ι → Point) → ℂ) (y : Torus M) :
    exchangeFillingDirectionalDerivative a j (exchangeFillingPointwiseChartStep o p H φ a U)
      (Function.update x a (Sum.inr y)) =
      exchangeFillingDirectionalDerivative a j U (Function.update x a (Sum.inr y)) := by
  unfold exchangeFillingDirectionalDerivative
  congr 1
  funext t
  simp [exchangeFillingShiftAt, exchangeFillingShiftPoint, exchangeFillingPointwiseChartStep]

/-- The chart faces have zero volume for the one-coordinate integral. -/
theorem ae_exchangeFillingChartInterior (H : ℝ) :
    ∀ᵐ z ∂((volume : Measure (Fin 3 → ℝ)).restrict (localHalfOpenCube 0 H)),
      ∀ k, z k ∈ Ioo 0 H := by
  have hBoundary (k : Fin 3) : ∀ᵐ z : Fin 3 → ℝ ∂volume, z k ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, volume_pi] using Measure.pi_hyperplane (fun _ : Fin 3 ↦ (volume : Measure ℝ)) k 0
  filter_upwards [ae_restrict_mem (measurableSet_localHalfOpenCube (0 : Fin 3 → ℝ) H),
    ae_restrict_of_ae (eventually_all.2 hBoundary)] with z hz hb
  intro k
  have hk := hz k (mem_univ k)
  have hk' : 0 ≤ z k ∧ z k < H := by
    simpa only [mem_Ico, Pi.zero_apply, zero_add] using hk
  exact ⟨hk'.1.lt_of_ne (hb k).symm, hk'.2⟩

end
end BoseEinstein
