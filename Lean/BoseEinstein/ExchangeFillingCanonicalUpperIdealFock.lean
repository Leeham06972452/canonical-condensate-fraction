import BoseEinstein.ExchangeFillingCanonicalNativeFock
import BoseEinstein.ExchangeFillingNativeAuxGradient

/-! The upper Step 2 native exchange with its complete ideal-input screen. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

open private isClosed_exchangeFillingNativeUpperScreenRegion exchangeFillingNativeCrossTorus_activeUpperRegion
  from BoseEinstein.ExchangeFillingNativeScreenGradient
open private localExchangeCrossCollision_ne_top from BoseEinstein.ExchangeFillingScreeningCountsWave
open private localExchangeAuxCollision_ne_top from BoseEinstein.ExchangeFillingNativeAuxGradient

variable {L M : SideLength} (o : Torus L) (p : Torus M)

/-- The manuscript's upper ideal-input map applies both mixed-pair
and same-auxiliary screening on the (5K) chart. -/
def exchangeFillingCanonicalUpperIdealFockExchange {K r : ℝ}
    (hK : 0 < K) (hL : 5 * K ≤ L.val) (hM : 5 * K ≤ M.val)
    (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val) :
    ExchangeFillingNativeInputFock L M →ₗᵢ[ℂ]
      ExchangeOccupationFock (exchangeFillingOutputSpeciesVolume L M) :=
  exchangeFillingNativeSmoothFockExchange o p hL hM (by positivity : 0 < K / 2)
    (by linarith : K / 2 < 3 * K / 2) (by positivity : 0 < K / 8) hr hrL hrM
    (canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4))
    (contDiff_canonicalExchangeInsetCutoff _ _ _)
    (support_canonicalExchangeInsetCutoff_subset (by linarith : K / 8 < K / 4)) true

set_option maxHeartbeats 1350000 in
private theorem lintegral_exchangeFillingNativeIdealGradient_le_of_collision
    (P : Measure (CoherentPositionConfiguration (Torus L))) [IsProbabilityMeasure P]
    {β μ r D : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (hr : 0 < r) (hD : 0 ≤ D)
    (W : Set (Torus L)) (V : Set (Torus M)) (hW : MeasurableSet W) (hV : MeasurableSet V)
    (ζ : (Fin 3 → ℝ) → ℝ)
    (hPoint : ∀ X Y, exchangeFillingNativeFullScreenGradient o p r ζ X Y ≤ D / r ^ 2 *
      (localExchangeCrossCollision (localExchangeCollisionRegion M W (localExchangeTransport L M o p) (3 * r)) (X, Y) +
        localExchangeAuxCollision (localExchangeCollisionRegion M V id (3 * r)) Y).toReal) :
    let Q := weylDisplacedThermalPosition M hβ hμ 0
    let b := massiveIdealBoxDensity M β μ
    (∫⁻ z, ENNReal.ofReal (exchangeFillingNativeFullScreenGradient o p r ζ z.1 z.2) ∂P.prod Q) ≤
      ENNReal.ofReal (108 * Real.pi * D * r) *
        (ENNReal.ofReal b * (∫⁻ X, localExchangePositionCount W X ∂P) +
          ENNReal.ofReal (2 * b ^ 2) * volume V) := by
  let Q := weylDisplacedThermalPosition M hβ hμ 0
  let b := massiveIdealBoxDensity M β μ
  let R := localExchangeCollisionRegion M W (localExchangeTransport L M o p) (3 * r)
  let S := localExchangeCollisionRegion M V id (3 * r)
  let g (z : CoherentPositionConfiguration (Torus L) × CoherentPositionConfiguration (Torus M)) :=
    localExchangeCrossCollision R z + localExchangeAuxCollision S z.2
  have hCenter := measurable_localExchangeTransport L M o p
  have hg : Measurable g :=
    (measurable_localExchangeCrossCollision (measurableSet_localExchangeCollisionRegion M hW hCenter _)).add
      ((measurable_localExchangeAuxCollision (measurableSet_localExchangeCollisionRegion M hV measurable_id _)).comp
        measurable_snd)
  have hPt (z : CoherentPositionConfiguration (Torus L) × CoherentPositionConfiguration (Torus M)) :
      ENNReal.ofReal (exchangeFillingNativeFullScreenGradient o p r ζ z.1 z.2) ≤
        ENNReal.ofReal (D / r ^ 2) * g z := by
    have hFin : g z ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨localExchangeCrossCollision_ne_top R z, localExchangeAuxCollision_ne_top z.2⟩
    refine (ENNReal.ofReal_le_ofReal (hPoint z.1 z.2)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hFin]
  have hPairs := lintegral_localExchangeIdealScreenCollision_le M P hβ hμ hW hV hCenter
    (show 0 ≤ 3 * r by positivity)
  change (∫⁻ z, ENNReal.ofReal (exchangeFillingNativeFullScreenGradient o p r ζ z.1 z.2) ∂P.prod Q) ≤ _
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (D / r ^ 2) * g z ∂P.prod Q := lintegral_mono hPt
    _ = ENNReal.ofReal (D / r ^ 2) * ∫⁻ z, g z ∂P.prod Q := lintegral_const_mul _ hg
    _ ≤ ENNReal.ofReal (D / r ^ 2) * (ENNReal.ofReal (4 * Real.pi * (3 * r) ^ 3) *
        (ENNReal.ofReal b * (∫⁻ X, localExchangePositionCount W X ∂P) + ENNReal.ofReal (2 * b ^ 2) * volume V)) := by
      gcongr
    _ = _ := by
      have hFactor : (D / r ^ 2) * (4 * Real.pi * (3 * r) ^ 3) = 108 * Real.pi * D * r := by
        field_simp
        ring
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hFactor]

set_option maxHeartbeats 1450000 in
/-- Both proximity gradients of the original upper ideal-input screen
have the (O(r)) cost against the actual massive ideal Gibbs law. -/
theorem exists_lintegral_exchangeFillingCanonicalUpperIdealScreenGradient_le :
    ∃ C₀ > (0 : ℝ), ∀ (L M : SideLength) (o : Torus L) (p : Torus M)
      (P : Measure (CoherentPositionConfiguration (Torus L))), ∀ [IsProbabilityMeasure P],
      ∀ {β μ K r : ℝ} (hβ : 0 < β) (hμ : 0 < μ),
      5 * K ≤ L.val → 5 * K ≤ M.val → 0 < K → 0 < r → 6 * r < L.val → 6 * r < M.val → 3 * r ≤ K / 16 →
      let Q := weylDisplacedThermalPosition M hβ hμ 0
      let b := massiveIdealBoxDensity M β μ
      let W := exchangeFillingNativeUpperScreenRegion o K
      let V := exchangeFillingNativeUpperScreenRegion p K
      (∫⁻ z, ENNReal.ofReal (exchangeFillingNativeFullScreenGradient o p r
        (canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4)) z.1 z.2) ∂P.prod Q) ≤
        ENNReal.ofReal (C₀ * r) *
          (ENNReal.ofReal b * (∫⁻ X, localExchangePositionCount W X ∂P) +
            ENNReal.ofReal (2 * b ^ 2) * volume V) := by
  obtain ⟨A, hA, hAgrad⟩ := exists_canonicalExchangeInsetCutoff_fderiv_bound
  obtain ⟨B, hB, hBgrad⟩ := exists_exchangeFillingNativeFullScreenGradient_le
  let E := Real.pi ^ 2 * (6 * (A + B) ^ 2)
  let C₀ := 108 * Real.pi * E
  refine ⟨C₀, by positivity, fun L M o p P _ {β μ K r} hβ hμ hL hM hK hr hRadL hRadM hSmall ↦ ?_⟩
  let W := exchangeFillingNativeUpperScreenRegion o K
  let V := exchangeFillingNativeUpperScreenRegion p K
  let ζ := canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4)
  have hW := isClosed_exchangeFillingNativeUpperScreenRegion o hL hK
  have hV := isClosed_exchangeFillingNativeUpperScreenRegion p hM hK
  have hInt (x : Torus L) (hx : x ∈ W) (k : Fin 3) : localExchangeLift L o x k ∈ Ioo 0 (5 * K) := by
    have hZ : localExchangeLift L o x ∈ localExchangeInset (5 * K) (K / 16) := hx
    obtain ⟨hLo, hHi⟩ := hZ k (mem_univ k)
    exact ⟨by linarith, by linarith⟩
  have hInactive (x : Torus L) (y : Torus M) (hx : x ∉ W) :
      exchangeFillingCrossTorusPairTest L M o p r ζ x y = 0 := by
    by_contra h
    exact hx (exchangeFillingNativeCrossTorus_activeUpperRegion o p hL hK hr hSmall h)
  have hab : K / 8 < K / 4 := by linarith
  have hSupp : Function.support ζ ⊆ localExchangeInset (5 * K) (K / 8) :=
    support_canonicalExchangeInsetCutoff_subset hab
  have hZone (y : Torus M) (hy : y ∉ V) : localExchangeAngle M p ζ y = 0 := by
    by_contra h
    have hZ := hSupp h
    apply hy
    intro k _
    obtain ⟨hLo, hHi⟩ := hZ k (mem_univ k)
    exact ⟨by linarith, by linarith⟩
  have hG (z : Fin 3 → ℝ) : ‖fderiv ℝ ζ z‖ ≤ A / r :=
    (hAgrad (5 * K) (K / 8) (K / 4) hab z).trans (div_le_div_of_nonneg_left hA.le hr (by linarith))
  apply lintegral_exchangeFillingNativeIdealGradient_le_of_collision o p P hβ hμ hr
    (by positivity : 0 ≤ E) W V hW.measurableSet hV.measurableSet ζ
  intro X Y
  have h := hBgrad L M o p hL hM hr hRadL hRadM (by linarith : 3 * r < K / 8) hA.le
    (contDiff_canonicalExchangeInsetCutoff _ _ _) hSupp
    (canonicalExchangeInsetCutoff_mem_Icc _ _ _) hG W V hW hV hInt hInactive hZone X Y
  have hScale : Real.pi ^ 2 * (6 * ((A + B) / r) ^ 2) = E / r ^ 2 := by unfold E; ring
  rwa [hScale] at h

end
end BoseEinstein
