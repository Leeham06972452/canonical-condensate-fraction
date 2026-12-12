import BoseEinstein.ExchangeFillingPhysicalCollar
import BoseEinstein.ExchangeFillingAuxiliaryIntensity

/-! The total physical and auxiliary collar mass in the exchange cost. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

theorem volume_real_localExchangeCell (L : SideLength) (o : Torus L)
    {K : ℝ} (hK : 0 ≤ K) (hKL : K ≤ L.val) :
    (volume : Measure (Torus L)).real (localExchangeCell L o K) = K ^ 3 := by
  have hLift := measurePreserving_localExchangeLift_restrict L o hKL
  have h := congrArg (fun μ : Measure (Fin 3 → ℝ) ↦ μ univ) hLift.map_eq
  change (Measure.map (localExchangeLift L o) (volume.restrict (localExchangeCell L o K))) univ =
    (volume.restrict (localHalfOpenCube 0 K)) univ at h
  rw [Measure.map_apply hLift.measurable MeasurableSet.univ, preimage_univ, restrict_localHalfOpenCube_eq,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ, volume_localClosedCube 0 hK] at h
  rw [measureReal_def, h, ENNReal.toReal_ofReal (pow_nonneg hK 3)]

/-- The actual torus collar volume has the same surface bound as its
Cartesian healing-grid cover. -/
theorem volume_real_exchangeFillingCollarRegion_le
    {I : Type*} (tori : Finset I) (L : SideLength)
    (base : Fin 3 → ℝ) (corner : I → Torus L)
    {H K a b : ℝ} (hK : 0 < K) (hKH : K ≤ H) (hKL : K ≤ L.val)
    (ha : 0 ≤ a) (hb : b ≤ 5 * K) :
    (volume : Measure (Torus L)).real (exchangeFillingCollarRegion tori L corner H a b) ≤
      378 * ((tori.card : ℝ) * H ^ 2 * K) := by
  classical
  obtain ⟨G, hCard, hCover⟩ :=
    exists_canonicalExchangeCollarTorusGridCover tori L base corner hK hKH
  let Q (k : Fin 3 → ℤ) := localExchangeCell L (localTorusPositionProject L (localGridOrigin base K k)) K
  have hSub : exchangeFillingCollarRegion tori L corner H a b ⊆ ⋃ k ∈ G, Q k := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    obtain ⟨k, hk, hxk⟩ := hCover i hi ha hb x hxi
    rw [localTorusPositionProject_image_halfOpenCube _ _ hKL] at hxk
    exact mem_iUnion₂.mpr ⟨k, hk, hxk⟩
  calc
    _ ≤ (volume : Measure (Torus L)).real (⋃ k ∈ G, Q k) := measureReal_mono hSub (measure_ne_top _ _)
    _ ≤ ∑ k ∈ G, (volume : Measure (Torus L)).real (Q k) := measureReal_biUnion_finset_le _ _
    _ = (G.card : ℝ) * K ^ 3 := by
      simp only [Q, volume_real_localExchangeCell _ _ hK.le hKL, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hCard (pow_nonneg hK.le 3)).trans_eq (by
      field_simp [hK.ne'])

/-- The stationary auxiliary shell count is bounded by the shell volume
times the actual auxiliary density. -/
theorem FockSpectralTrial.integral_exchangeAuxiliaryCollarCount_le
    {H : SideLength} {v : Interaction} (s : FockSpectralTrial H v)
    (hStat : s.translationInvariantSpatialMeans) (o : Torus H)
    {K a b C : ℝ} (hK : 0 < K) (hKH : K ≤ H.val) (ha : 0 ≤ a) (hb : b ≤ 5 * K)
    (hDensity : s.meanParticles / H.val ^ 3 ≤ C) (hC : 0 ≤ C) :
    (∫ z, (localExchangePositionCount (localExchangeLift H o ⁻¹'
      canonicalExchangeCollar H.val a b) z).toReal ∂s.exchangePositionMeasure) ≤ 378 * C * H.val ^ 2 * K := by
  let Q := localExchangeLift H o ⁻¹' canonicalExchangeCollar H.val a b
  have hQ : MeasurableSet Q := (measurePreserving_localExchangeLift H o).measurable
    (isClosed_canonicalExchangeCollar H.val a b).measurableSet
  have hV := volume_real_exchangeFillingCollarRegion_le ({()} : Finset Unit) H 0
    (fun _ ↦ o) hK hKH hKH ha hb
  have hRegion : exchangeFillingCollarRegion ({()} : Finset Unit) H (fun _ ↦ o) H.val a b = Q := by
    ext x
    simp [exchangeFillingCollarRegion, Q]
  simp only [hRegion, Finset.card_singleton, Nat.cast_one, one_mul] at hV
  have hd₀ : 0 ≤ s.meanParticles / H.val ^ 3 :=
    div_nonneg (tsum_nonneg fun n ↦ mul_nonneg (s.numberWeight_nonneg n) (Nat.cast_nonneg n))
      (pow_nonneg H.property.le 3)
  have hCount (z : CoherentPositionConfiguration (Torus H)) : localExchangePositionCount Q z < ⊤ := by
    unfold localExchangePositionCount
    exact (ENNReal.sum_ne_top.mpr fun j _ ↦ by by_cases hj : z.2 j ∈ Q <;> simp [hj]).lt_top
  change (∫ z, (localExchangePositionCount Q z).toReal ∂s.exchangePositionMeasure) ≤ _
  rw [integral_toReal (measurable_localExchangePositionCount hQ).aemeasurable (Eventually.of_forall hCount),
    s.lintegral_exchangePositionCount_eq hStat hQ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hd₀]
  change s.meanParticles / H.val ^ 3 * (volume : Measure (Torus H)).real Q ≤ _
  calc
    _ ≤ C * (378 * (H.val ^ 2 * K)) :=
      mul_le_mul hDensity hV ENNReal.toReal_nonneg hC
    _ = _ := by ring

/-- Combining the actual physical healing-grid count and the stationary
auxiliary trial gives the whole collar budget with a single excess charge. -/
theorem exchangeFilling_combinedCollarMean_le {I : Type*} {B : Box} {v w : Interaction}
    (U : SectorSpectralTrial B v) (tori : Finset I)
    (base : Fin 3 → ℝ) (corner : I → Torus B.side) (H : SideLength)
    (aux : FockSpectralTrial H w) (hStat : aux.translationInvariantSpatialMeans)
    {K a b D E u C : ℝ} (hK : 0 < K) (hKH : K ≤ H.val) (hKL : K ≤ B.side.val)
    (ha : 0 ≤ a) (hb : b ≤ 5 * K) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hAux : aux.meanParticles / H.val ^ 3 ≤ C)
    (hCoarse : ∀ G : Finset (Fin 3 → ℤ),
      (∫ X, (localNumber (⋃ k ∈ G,
        localExchangeCell B.side (localTorusPositionProject B.side (localGridOrigin base K k)) K) X : ℝ)
        ∂U.exchangePositionMeasure) ≤ D * ((G.card : ℝ) * K ^ 3 + E / u)) :
    (∫ X, (localNumber (exchangeFillingCollarRegion tori B.side corner H.val a b) X : ℝ)
      ∂U.exchangePositionMeasure) +
      ((tori.card : ℝ) * ∫ z, (localExchangePositionCount (localExchangeLift H 0 ⁻¹'
        canonicalExchangeCollar H.val a b) z).toReal ∂aux.exchangePositionMeasure) ≤
      378 * (D + C) * ((tori.card : ℝ) * H.val ^ 2 * K) + D * (E / u) := by
  have hPhysical := exchangeFilling_physicalCollarMean_le U tori base corner hK hKH hKL ha hb hD hCoarse
  have hAuxiliary := aux.integral_exchangeAuxiliaryCollarCount_le hStat 0 hK hKH ha hb hAux hC
  have hAuxiliary' := mul_le_mul_of_nonneg_left hAuxiliary (Nat.cast_nonneg tori.card : 0 ≤ (tori.card : ℝ))
  nlinarith only [hPhysical, hAuxiliary']

end
end BoseEinstein
