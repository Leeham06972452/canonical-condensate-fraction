import BoseEinstein.ExchangeFillingNativeScreenAngles

/-! Completion of the actual native screens in the canonical collars. -/

namespace BoseEinstein

open Set
noncomputable section

private theorem exchangeTorusPairTest_zone_eq_one (L : SideLength) {r : ℝ}
    (ζ : Torus L → ℝ) (x y : Torus L) (hZone : ζ y ∈ Icc (0 : ℝ) 1)
    (hTest : exchangeTorusPairTest L r ζ x y = 1) :
    ζ y = 1 := by
  have hVac := torusVacancyCutoff_mem_Icc L r 0 (y - x)
  have hProd : ζ y * (1 - torusVacancyCutoff L r 0 (y - x)) ≤ ζ y :=
    mul_le_of_le_one_right hZone.1 (sub_le_self _ hVac.1)
  change ζ y * (1 - torusVacancyCutoff L r 0 (y - x)) = 1 at hTest
  rw [hTest] at hProd
  exact le_antisymm hZone.2 hProd

/-- A close mixed pair in the lower-count physical output completes the
actual native physical-torus proximity test. -/
theorem exchangeFillingNativeCrossTorus_lower_physical_eq_one (L M : SideLength)
    (o : Torus L) (p : Torus M) {H K d r : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hL : H ≤ L.val) (hM : H ≤ M.val)
    (hd : d ≤ K / 2) (hdr : d ≤ 2 * r) {x : Torus L} {y : Torus M}
    (hY : y ∈ localExchangeCell M p H)
    (hxy : torusDistance L x (localExchangeTransport M L p o y) ≤ d)
    (hCoeff : localExchangeCoefficient
      (localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K)) x) false false *
      localExchangeCoefficient (localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K))
        (localExchangeTransport M L p o y)) false true ≠ 0) :
    exchangeFillingCrossTorusPairTest L M o p r (canonicalExchangeLowerScreen H K) x y = 1 := by
  let ζ := localExchangeAngle M p (canonicalExchangeLowerScreen H K)
  have hTest := exchangeFilling_lower_physicalPairTest_eq_one L M o p hK hr hL hM hd hdr hxy hCoeff
  rw [localExchangeTransport_inverse M L p o hL hY] at hTest
  have hZone : ζ y ∈ Icc (0 : ℝ) 1 :=
    canonicalExchangeLowerScreen_mem_Icc H K (localExchangeLift M p y)
  apply exchangeFillingCrossTorusPairTest_eq_one L M o p hr _
    (exchangeTorusPairTest_zone_eq_one M ζ _ y hZone hTest)
  rw [torusDistance_comm]
  exact hxy.trans hdr

/-- A close mixed pair in the lower-count auxiliary output completes the
actual native test, using the common local separation on the two tori. -/
theorem exchangeFillingNativeCrossTorus_lower_auxiliary_eq_one (L M : SideLength)
    (o : Torus L) (p : Torus M) {H K d r : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hL : H ≤ L.val) (hM : H ≤ M.val)
    (hd : d ≤ K / 2) (hdr : d ≤ 2 * r) {x : Torus L} {y : Torus M}
    (hX : x ∈ localExchangeCell L o H)
    (hxy : torusDistance M (localExchangeTransport L M o p x) y ≤ d)
    (hCoeff : localExchangeCoefficient (localExchangeAngle M p (canonicalExchangeRotationAngle H K (3 * K))
      (localExchangeTransport L M o p x)) true false *
      localExchangeCoefficient
        (localExchangeAngle M p (canonicalExchangeRotationAngle H K (3 * K)) y) true true ≠ 0) :
    exchangeFillingCrossTorusPairTest L M o p r (canonicalExchangeLowerScreen H K) x y = 1 := by
  let ζ := localExchangeAngle M p (canonicalExchangeLowerScreen H K)
  have hTest := exchangeFilling_lower_auxiliaryPairTest_eq_one M p hK hr hM hd hdr hxy hCoeff
  have hZone : ζ y ∈ Icc (0 : ℝ) 1 :=
    canonicalExchangeLowerScreen_mem_Icc H K (localExchangeLift M p y)
  apply exchangeFillingCrossTorusPairTest_eq_one L M o p hr _
    (exchangeTorusPairTest_zone_eq_one M ζ _ y hZone hTest)
  have h := exchangeFilling_transferredPair_close M L p o hM hL hK (by linarith : d < K)
    (support_canonicalExchangeRotationAngle_subset (by linarith : K < 3 * K))
    (b := true) (left_ne_zero_of_mul hCoeff) hxy
  have hClose := h.2.2.trans hdr
  rwa [localExchangeTransport_inverse L M o p hM hX, torusDistance_comm] at hClose

/-- The enlarged upper-count collar completes the actual native screen
for any mixed pair entering the physical output. -/
theorem exchangeFillingNativeCrossTorus_upper_physical_eq_one (L M : SideLength)
    (o : Torus L) (p : Torus M) {K d r : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hL : 5 * K ≤ L.val) (hM : 5 * K ≤ M.val)
    (hRange : 3 * r ≤ K / 4) (hdr : d ≤ 2 * r) {x : Torus L} {y : Torus M}
    (hY : y ∈ localExchangeCell M p (5 * K))
    (hxy : torusDistance L x (localExchangeTransport M L p o y) ≤ d)
    (hCoeff : localExchangeCoefficient
      (localExchangeAngle L o (canonicalExchangeRotationAngle (5 * K) (K / 2) (3 * K / 2))
        (localExchangeTransport M L p o y)) false true ≠ 0) :
    exchangeFillingCrossTorusPairTest L M o p r (canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4))
      x y = 1 := by
  let ζ := localExchangeAngle M p (canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4))
  have hTest := exchangeFilling_upper_physicalPairTest_eq_one L M o p hK hr hL hM hRange hdr hxy hCoeff
  rw [localExchangeTransport_inverse M L p o hL hY] at hTest
  have hZone : ζ y ∈ Icc (0 : ℝ) 1 :=
    canonicalExchangeInsetCutoff_mem_Icc _ _ _ _
  apply exchangeFillingCrossTorusPairTest_eq_one L M o p hr _
    (exchangeTorusPairTest_zone_eq_one M ζ _ y hZone hTest)
  exact (by rwa [torusDistance_comm] : torusDistance L (localExchangeTransport M L p o y) x ≤ d).trans hdr

/-- Support of the native mixed test gives the measured collision
condition in the auxiliary torus and localizes the physical target in
the common chart. -/
theorem exchangeFillingNativeCrossTorus_activeChart (L M : SideLength)
    (o : Torus L) (p : Torus M) {H δ r : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) (hr : 0 < r) (hMargin : 3 * r < δ)
    {ζ : (Fin 3 → ℝ) → ℝ} (hSupp : Function.support ζ ⊆ localExchangeInset H δ)
    {x : Torus L} {y : Torus M}
    (h : exchangeFillingCrossTorusPairTest L M o p r ζ x y ≠ 0) :
    x ∈ localExchangeCell L o H ∧
      torusDistance M y (localExchangeTransport L M o p x) ≤ 3 * r := by
  obtain ⟨hZone, hClose⟩ := exchangeFillingCrossTorusPairTest_active L M o p hr ζ h
  have hδ : 0 < δ := by linarith
  have hy : localExchangeLift M p y ∈ localExchangeInset H δ := hSupp hZone
  have hyChart : y ∈ localExchangeCell M p H := localExchangeInset_subset hδ hy
  have hyLift : localExchangeLift L o (localExchangeTransport M L p o y) ∈ localExchangeInset H δ := by
    simpa only [localExchangeLift_transport M L p o hL hyChart] using hy
  have hx := localExchangeCell_mem_of_torusDistance_le L o hL hMargin hyLift hClose.le
  refine ⟨hx, ?_⟩
  have hDist := (localExchangeTransport_torusDistance_le_iff L M o p hL hM hMargin hyLift hx).2 hClose.le
  rw [localExchangeTransport_inverse M L p o hL hyChart] at hDist
  exact hDist

/-- In the lower-count geometry the native cross test can see physical
targets only in the enlarged screening collar. -/
theorem exchangeFillingNativeCrossTorus_activeLowerCollar (L M : SideLength)
    (o : Torus L) (p : Torus M) {H K r : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) (hK : 0 < K) (hr : 0 < r) (hSmall : 3 * r ≤ K / 8)
    {x : Torus L} {y : Torus M}
    (h : exchangeFillingCrossTorusPairTest L M o p r (canonicalExchangeLowerScreen H K) x y ≠ 0) :
    localExchangeLift L o x ∈ canonicalExchangeCollar H (K / 8) (6 * K) ∧
      torusDistance M y (localExchangeTransport L M o p x) ≤ 3 * r := by
  obtain ⟨hZone, hClose⟩ := exchangeFillingCrossTorusPairTest_active L M o p hr _ h
  have hy := support_canonicalExchangeLowerScreen_subset hK hZone
  have hyChart : y ∈ localExchangeCell M p H := localExchangeInset_subset (by positivity) hy.1
  have hyLift := localExchangeLift_transport M L p o hL hyChart
  have hyInset : localExchangeLift L o (localExchangeTransport M L p o y) ∈ localExchangeInset H (K / 4) :=
    hyLift.symm ▸ hy.1
  have hMargin : 3 * r < K / 4 := by linarith
  have hTuple := exchangeFillingNativeCrossTorus_activeChart L M o p hL hM hr hMargin
    (fun _ hz ↦ (support_canonicalExchangeLowerScreen_subset hK hz).1) h
  have hNear := (localExchangeProject_torusDistance_le_iff L o hL hMargin hyInset hTuple.1).mp
    (by simpa only [localExchangeProject_lift] using hClose.le)
  have hDiff (j : Fin 3) :
      |localExchangeLift M p y j - localExchangeLift L o x j| ≤ 3 * r := by
    have hj := (coordinate_abs_le_positionDisplacementNorm
      (localExchangeLift L o (localExchangeTransport M L p o y) - localExchangeLift L o x) j).trans hNear
    exact hyLift ▸ hj
  refine ⟨⟨?_, ?_⟩, hTuple.2⟩
  · intro j _
    have hb := hy.1 j (mem_univ j)
    have hd := abs_le.mp (hDiff j)
    constructor <;> linarith [hb.1, hb.2, hd.1, hd.2]
  · obtain ⟨j, hj⟩ := hy.2
    have hs := abs_le.mp (hDiff j)
    exact ⟨j, hj.imp (fun h₁ ↦ by linarith [hs.1]) (fun h₂ ↦ by linarith [hs.2])⟩

open private exchangeTorusPair_distance from BoseEinstein.LocalExchangeScreeningTorus

/-- On the common chart the native smooth test equals the auxiliary
periodic test used to measure independent physical-to-auxiliary collisions. -/
theorem exchangeFillingCrossTorusPairTest_eq_auxiliaryTest (L M : SideLength)
    (o : Torus L) (p : Torus M) {H δ r : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) (hr : 0 < r) (hMargin : 3 * r < δ)
    {ζ : (Fin 3 → ℝ) → ℝ} (hSupp : Function.support ζ ⊆ localExchangeInset H δ)
    {x : Torus L} {y : Torus M} (hx : x ∈ localExchangeCell L o H) :
    exchangeFillingCrossTorusPairTest L M o p r ζ x y =
      exchangeTorusPairTest M r (localExchangeAngle M p ζ) (localExchangeTransport L M o p x) y := by
  let ζM := localExchangeAngle M p ζ
  by_cases hy : ζM y = 0
  · simp [exchangeFillingCrossTorusPairTest, exchangeTorusPairTest, show localExchangeAngle M p ζ y = 0 from hy]
  have hyInset : localExchangeLift M p y ∈ localExchangeInset H δ := hSupp hy
  have hyChart : y ∈ localExchangeCell M p H := localExchangeInset_subset (by linarith) hyInset
  have hxAux := localExchangeTransport_mem L M o p hM hx
  let xM := localExchangeTransport L M o p x
  let yL := localExchangeTransport M L p o y
  have hCmp {d : ℝ} (hd : d < δ) :
      torusDistance L yL x ≤ d ↔ torusDistance M y xM ≤ d := by
    have h := localExchangeTransport_torusDistance_le_iff M L p o hM hL hd hyInset hxAux
    simpa only [xM, yL, localExchangeTransport_inverse L M o p hM hx] using h
  by_cases hNear : torusDistance L yL x ≤ 3 * r
  · have hAux := (hCmp hMargin).mp hNear
    have hD : torusDistance L yL x = torusDistance M y xM := le_antisymm
      ((hCmp (hAux.trans_lt hMargin)).mpr le_rfl) ((hCmp (hNear.trans_lt hMargin)).mp le_rfl)
    have hCut : torusVacancyCutoff L r 0 (yL - x) =
        torusVacancyCutoff M r 0 (y - xM) := by
      unfold torusVacancyCutoff
      rw [exchangeTorusPair_distance, exchangeTorusPair_distance, hD]
    unfold exchangeFillingCrossTorusPairTest exchangeTorusPairTest
    change ζM y * (1 * (1 - torusVacancyCutoff L r 0 (yL - x))) =
      ζM y * (1 - torusVacancyCutoff M r 0 (y - xM))
    rw [hCut, one_mul]
  · have hAux : 3 * r ≤ torusDistance M y xM :=
      le_of_lt (lt_of_not_ge (fun h ↦ hNear ((hCmp hMargin).mpr h)))
    change ζM y * exchangeTorusPairTest L r (fun _ ↦ 1) x yL = exchangeTorusPairTest M r ζM xM y
    rw [exchangeTorusPairTest_eq_zero L hr _ (le_of_lt (lt_of_not_ge hNear)),
      exchangeTorusPairTest_eq_zero M hr _ hAux, mul_zero]

end
end BoseEinstein
