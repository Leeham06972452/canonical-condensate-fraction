import BoseEinstein.ExchangeFillingNativeScreenGeometry
import BoseEinstein.ExchangeFillingAuxiliaryIntensity

/-! Actual native screening counts under the independent input position laws. -/

namespace BoseEinstein

open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

variable {L M : SideLength} (o : Torus L) (p : Torus M)

/-- The native screening angle of one auxiliary particle against the
entire variable-length physical configuration. -/
def exchangeFillingNativeCrossScreenAngle (r : ℝ) (ζ : (Fin 3 → ℝ) → ℝ)
    (X : CoherentPositionConfiguration (Torus L)) (y : Torus M) : ℝ :=
  exchangeScreenAngle Finset.univ
    (fun i : Fin X.1 ↦ exchangeFillingCrossTorusPairTest L M o p r ζ (X.2 i) y)

/-- The native smooth screen and the auxiliary-torus collision screen
agree whenever its support only sees physical sites in the region (W). -/
theorem exchangeFillingNativeCrossScreenAngle_eq {H δ r : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) (hr : 0 < r) (hMargin : 3 * r < δ)
    {ζ : (Fin 3 → ℝ) → ℝ} (hSupp : Function.support ζ ⊆ localExchangeInset H δ)
    (W : Set (Torus L)) (hW : W ⊆ localExchangeCell L o H)
    (hInactive : ∀ x y, x ∉ W → exchangeFillingCrossTorusPairTest L M o p r ζ x y = 0)
    (X : CoherentPositionConfiguration (Torus L)) (y : Torus M) :
    exchangeFillingNativeCrossScreenAngle o p r ζ X y =
      localExchangeCrossScreenAngle M W (localExchangeTransport L M o p) r
        (localExchangeAngle M p ζ) X y := by
  classical
  unfold exchangeFillingNativeCrossScreenAngle localExchangeCrossScreenAngle exchangeScreenAngle
  congr 2
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  dsimp only
  by_cases hi : X.2 i ∈ W
  · rw [ite_eq_left hi, exchangeFillingCrossTorusPairTest_eq_auxiliaryTest L M o p hL hM hr hMargin hSupp (hW hi)]
  · rw [ite_eq_right hi, hInactive _ _ hi]
    norm_num

/-- In the lower exchange the measured screening region is the
enlarged boundary collar. -/
def exchangeFillingNativeLowerScreenRegion (H K : ℝ) : Set (Torus L) :=
  localExchangeLift L o ⁻¹' canonicalExchangeCollar H (K / 8) (6 * K)

theorem measurableSet_exchangeFillingNativeLowerScreenRegion (H K : ℝ) :
    MeasurableSet (exchangeFillingNativeLowerScreenRegion o H K) :=
  (measurePreserving_localExchangeLift L o).measurable
    (isClosed_canonicalExchangeCollar H (K / 8) (6 * K)).measurableSet

/-- The expected native discarded count under a stationary auxiliary
Fock trial is bounded by the cubic collision factor times the expected
physical particle count in the enlarged lower-count collar. -/
theorem lintegral_exchangeFillingNativeLowerCrossScreen_loss_le {v : Interaction}
    (s : FockSpectralTrial M v) (hStat : s.translationInvariantSpatialMeans)
    (P : Measure (CoherentPositionConfiguration (Torus L))) [SFinite P]
    {H K r C : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val) (hK : 0 < K) (hr : 0 < r)
    (hSmall : 3 * r ≤ K / 8) (hDensity : s.meanParticles / M.val ^ 3 ≤ C) :
    (∫⁻ z, ENNReal.ofReal (∑ j : Fin z.2.1,
      Real.sin (exchangeFillingNativeCrossScreenAngle o p r (canonicalExchangeLowerScreen H K)
        z.1 (z.2.2 j)) ^ 2) ∂(P.prod s.exchangePositionMeasure)) ≤
      (ENNReal.ofReal C * ENNReal.ofReal (4 * Real.pi * (3 * r) ^ 3)) *
        (∫⁻ X, localExchangePositionCount (exchangeFillingNativeLowerScreenRegion o H K) X ∂P) := by
  let W := exchangeFillingNativeLowerScreenRegion o H K
  have hW : W ⊆ localExchangeCell L o H :=
    fun _ hx ↦ localExchangeInset_subset (by positivity) hx.1
  have hInactive (x : Torus L) (y : Torus M) (hx : x ∉ W) :
      exchangeFillingCrossTorusPairTest L M o p r (canonicalExchangeLowerScreen H K) x y = 0 := by
    by_contra h
    exact hx (exchangeFillingNativeCrossTorus_activeLowerCollar L M o p hL hM hK hr hSmall h).1
  have hAngle (X : CoherentPositionConfiguration (Torus L)) (y : Torus M) :
      exchangeFillingNativeCrossScreenAngle o p r (canonicalExchangeLowerScreen H K) X y =
        localExchangeCrossScreenAngle M W (localExchangeTransport L M o p) r
          (localExchangeAngle M p (canonicalExchangeLowerScreen H K)) X y :=
    exchangeFillingNativeCrossScreenAngle_eq o p hL hM hr (by linarith : 3 * r < K / 4)
      (fun _ hz ↦ (support_canonicalExchangeLowerScreen_subset hK hz).1) W hW hInactive X y
  simp_rw [hAngle]
  apply lintegral_localExchangeCrossScreenAngle_loss_le M P s.exchangePositionMeasure
    (measurableSet_exchangeFillingNativeLowerScreenRegion o H K)
    (measurable_localExchangeTransport L M o p) hr
  intro Q hQ
  rw [s.lintegral_exchangePositionCount_eq hStat hQ]
  gcongr

end
end BoseEinstein
