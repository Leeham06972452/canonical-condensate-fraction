import BoseEinstein.ExchangeFillingCanonicalUpperIdealFock
import BoseEinstein.ExchangeFillingNativeDiscardReadout

/-! Cubic discarded-count bounds for the actual ideal-input screens. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped BigOperators Classical ENNReal
noncomputable section

open private exchangeFillingNativeAuxCollisionCount_eq localExchangeAuxCollision_ne_top
  from BoseEinstein.ExchangeFillingNativeAuxGradient
open private localExchangeCrossCollision_ne_top from BoseEinstein.ExchangeFillingScreeningCountsWave
open private isClosed_exchangeFillingNativeUpperScreenRegion exchangeFillingNativeCrossTorus_activeUpperRegion
  from BoseEinstein.ExchangeFillingNativeScreenGradient

variable {L M : SideLength} (o : Torus L) (p : Torus M)

/-- The conditional discarded count of the actual full native screen,
resolved over the independently labelled physical and auxiliary inputs. -/
def exchangeFillingNativeIdealScreenLoss (r : ℝ) (ζ : (Fin 3 → ℝ) → ℝ)
    (X : CoherentPositionConfiguration (Torus L)) (Y : CoherentPositionConfiguration (Torus M)) : ℝ :=
  ∑ a : Fin Y.1, Real.sin (exchangeFillingNativeScreenAngle o p ζ r true (.inr a)
    (exchangeFillingNativeLabelInput X Y)) ^ 2

set_option maxHeartbeats 1200000 in
/-- The conditional discarded count charges only actual mixed or
same-auxiliary close pairs in the prescribed screening regions. -/
theorem exchangeFillingNativeIdealScreenLoss_le
    {H δ r : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val) (hr : 0 < r) (hMargin : 3 * r < δ)
    {ζ : (Fin 3 → ℝ) → ℝ} (hSupp : Function.support ζ ⊆ localExchangeInset H δ)
    (W : Set (Torus L)) (V : Set (Torus M))
    (hInactive : ∀ x y, x ∉ W → exchangeFillingCrossTorusPairTest L M o p r ζ x y = 0)
    (hZone : ∀ y ∉ V, localExchangeAngle M p ζ y = 0)
    (X : CoherentPositionConfiguration (Torus L)) (Y : CoherentPositionConfiguration (Torus M)) :
    ENNReal.ofReal (exchangeFillingNativeIdealScreenLoss o p r ζ X Y) ≤
      localExchangeCrossCollision (localExchangeCollisionRegion M W (localExchangeTransport L M o p) (3 * r)) (X, Y) +
      localExchangeAuxCollision (localExchangeCollisionRegion M V id (3 * r)) Y := by
  let R := localExchangeCollisionRegion M W (localExchangeTransport L M o p) (3 * r)
  let S := localExchangeCollisionRegion M V id (3 * r)
  let x := exchangeFillingNativeLabelInput X Y
  let θ := exchangeFillingNativeScreenAngle (ι := Fin X.1 ⊕ Fin Y.1) o p ζ r true
  let c (a : Fin Y.1) (i : Fin X.1 ⊕ Fin Y.1) : Prop := match i with
    | .inl i => (X.2 i, Y.2 a) ∈ R
    | .inr b => b ≠ a ∧ (Y.2 a, Y.2 b) ∈ S
  let q (a : Fin Y.1) (i : Fin X.1 ⊕ Fin Y.1) :=
    if i = .inr a then 0 else exchangeFillingNativePairScreen o p ζ r true (Y.2 a) (x i)
  have hEq (a : Fin Y.1) : θ (.inr a) x = exchangeScreenAngle Finset.univ (q a) := by
    rfl
  have hQ (a : Fin Y.1) (i : Fin X.1 ⊕ Fin Y.1) (hi : ¬ c a i) : q a i = 0 := by
    cases i with
    | inl i =>
      unfold q
      rw [ite_eq_right Sum.inl_ne_inr]
      change exchangeFillingCrossTorusPairTest L M o p r ζ (X.2 i) (Y.2 a) = 0
      by_contra hn
      have hW : X.2 i ∈ W := by
        by_contra h
        exact hn (hInactive _ _ h)
      have hDist := (exchangeFillingNativeCrossTorus_activeChart L M o p hL hM hr hMargin hSupp hn).2
      exact hi ⟨hW, by rwa [torusDistance_comm]⟩
    | inr b =>
      by_cases hb : b = a
      · subst b
        simp [q]
      · have hNE : (Sum.inr b : Fin X.1 ⊕ Fin Y.1) ≠ Sum.inr a := fun h ↦ hb (Sum.inr.inj h)
        unfold q
        rw [ite_eq_right hNE]
        change exchangeTorusPairTest M r (localExchangeAngle M p ζ) (Y.2 b) (Y.2 a) = 0
        by_cases hy : Y.2 a ∈ V
        · have hFar : 3 * r ≤ torusDistance M (Y.2 a) (Y.2 b) :=
            le_of_lt (lt_of_not_ge fun h ↦ hi ⟨hb, hy, h⟩)
          exact exchangeTorusPairTest_eq_zero M hr _ hFar
        · simp [exchangeTorusPairTest, hZone _ hy]
  have hLoss : exchangeFillingNativeIdealScreenLoss o p r ζ X Y ≤
      exchangeScreenCollisionCount (fun _ : Fin Y.1 ↦ Finset.univ) c := by
    unfold exchangeFillingNativeIdealScreenLoss exchangeScreenCollisionCount
    apply Finset.sum_le_sum
    intro a _
    change Real.sin (θ (.inr a) x) ^ 2 ≤ _
    rw [hEq]
    exact exchangeScreenAngle_loss_le Finset.univ (q a) (c a) (fun i _ ↦ hQ a i)
  have hCount := exchangeFillingNativeAuxCollisionCount_eq o p W V r X Y
  change exchangeScreenCollisionCount (fun _ : Fin Y.1 ↦ Finset.univ) c =
    (localExchangeCrossCollision R (X, Y) + localExchangeAuxCollision S Y).toReal at hCount
  rw [hCount] at hLoss
  have hTop : localExchangeCrossCollision R (X, Y) + localExchangeAuxCollision S Y ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨localExchangeCrossCollision_ne_top R (X, Y), localExchangeAuxCollision_ne_top Y⟩
  exact (ENNReal.ofReal_le_ofReal hLoss).trans_eq (ENNReal.ofReal_toReal hTop)

set_option maxHeartbeats 1300000 in
/-- The upper ideal-screen discarded count has the cubic proximity
bound under the actual independent ideal Gibbs position law. -/
theorem lintegral_exchangeFillingCanonicalUpperIdealScreenLoss_le
    (P : Measure (CoherentPositionConfiguration (Torus L))) [IsProbabilityMeasure P]
    {β μ K r : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (hL : 5 * K ≤ L.val) (hM : 5 * K ≤ M.val) (hK : 0 < K) (hr : 0 < r) (hSmall : 3 * r ≤ K / 16) :
    let Q := weylDisplacedThermalPosition M hβ hμ 0
    let b := massiveIdealBoxDensity M β μ
    let W := exchangeFillingNativeUpperScreenRegion o K
    let V := exchangeFillingNativeUpperScreenRegion p K
    (∫⁻ z, ENNReal.ofReal (exchangeFillingNativeIdealScreenLoss o p r
      (canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4)) z.1 z.2) ∂P.prod Q) ≤
      ENNReal.ofReal (4 * Real.pi * (3 * r) ^ 3) *
        (ENNReal.ofReal b * (∫⁻ X, localExchangePositionCount W X ∂P) +
          ENNReal.ofReal (2 * b ^ 2) * volume V) := by
  let W := exchangeFillingNativeUpperScreenRegion o K
  let V := exchangeFillingNativeUpperScreenRegion p K
  let ζ := canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4)
  have hW := isClosed_exchangeFillingNativeUpperScreenRegion o hL hK
  have hV := isClosed_exchangeFillingNativeUpperScreenRegion p hM hK
  have hInactive (x : Torus L) (y : Torus M) (hx : x ∉ W) :
      exchangeFillingCrossTorusPairTest L M o p r ζ x y = 0 := by
    by_contra h
    exact hx (exchangeFillingNativeCrossTorus_activeUpperRegion o p hL hK hr hSmall h)
  have hSupp : Function.support ζ ⊆ localExchangeInset (5 * K) (K / 8) :=
    support_canonicalExchangeInsetCutoff_subset (by linarith)
  have hZone (y : Torus M) (hy : y ∉ V) : localExchangeAngle M p ζ y = 0 := by
    by_contra h
    have hZ := hSupp h
    apply hy
    intro j _
    obtain ⟨hLo, hHi⟩ := hZ j (mem_univ j)
    exact ⟨by linarith, by linarith⟩
  refine (lintegral_mono fun z : CoherentPositionConfiguration (Torus L) × CoherentPositionConfiguration (Torus M) ↦
    exchangeFillingNativeIdealScreenLoss_le o p hL hM hr
    (by linarith : 3 * r < K / 8) hSupp W V hInactive hZone z.1 z.2).trans ?_
  exact lintegral_localExchangeIdealScreenCollision_le M P hβ hμ hW.measurableSet hV.measurableSet
    (measurable_localExchangeTransport L M o p) (show 0 ≤ 3 * r by positivity)

end
end BoseEinstein
