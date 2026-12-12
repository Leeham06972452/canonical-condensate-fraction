import BoseEinstein.CanonicalSubperiodTerminalNativeRejection

/-! # The subperiod rectangle with its physical acceptance event -/
namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Pos" => Torus b.side
local notation "ν[" cutoff "," hm "]" => canonicalSubperiodTerminalCellEnvironment b v l hr radius regularity
  clearance anchorCap visitorCap baseline fill T cutoff hm
local notation "L[" hm "," site "," Q "]" => canonicalSubperiodTerminalIntensity v hr radius regularity
  clearance anchorCap visitorCap baseline fill hm site (Measure.real (volume : Measure Pos) Q) Q
local notation "η[" cutoff "," hm "]" => canonicalSubperiodTerminalCellMarginal v l hr radius regularity clearance
  anchorCap visitorCap baseline fill cutoff hm
local notation "F[" j "]" => Subtype.val (Sigma.fst (Sigma.fst j))
local notation "D[" j "]" => subperiodSplitRecordedMarkSet b F[j] (Sigma.snd (Sigma.fst j))
local notation "τ[" j "]" => canonicalRecordedAnchorRepresentative D[j] (Sigma.fst (Sigma.snd j))
local notation "σ[" j "]" => canonicalRecordedAnchorRepresentative D[j] (Sigma.fst (Sigma.snd (Sigma.snd j)))
local notation "initial[" j "]" => canonicalRepresentativeFreeAnchors D[j] τ[j]
local notation "ac[" j "]" => Equiv.symm (canonicalFreeAssignmentPairNames D[j] τ[j] σ[j])
  (Sigma.snd (Sigma.snd (Sigma.snd j)), initial[j])
local notation "R[" k "]" => canonicalSubperiodPairCellNamedRetained b (Sigma.fst k) initial[Sigma.fst k] (Sigma.snd k)
local notation "out[" k "]" => canonicalSubperiodPairCellExteriorEquiv b (Sigma.fst k) initial[Sigma.fst k] (Sigma.snd k)
local notation "accept[" hm "," a "," x "," y "]" => canonicalSubperiodTerminalRouteAcceptance b hm a radius x y
local notation "accepted[" hm "," a "," x "," y "]" => canonicalSubperiodTerminalRouteAccepted b hm a radius x y

set_option maxHeartbeats 4400000 in
/-- The subperiod terminal rectangle with the measured physical
acceptance indicator. A balanced tail bound on actual retained counts
gives its rejection charge. The physical arm density bounds are used on
accepted strata. -/
theorem canonicalTerminalRectangle_ge_of_subperiodNativeAcceptance
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T)
    (hSide : r ≤ b.side.val ^ 2) (hN : 0 < b.particles) (hRange : confinementRange v ≤ radius)
    {ε cutoff : ℝ} (hε : 0 < ε) (hCutoff : 0 < cutoff) (hCutoffHalf : cutoff ≤ 1 / 2)
    (hScale : ε ≤ cutoff ^ (4 * (anchorCap + 1)))
    (hCutoffSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * cutoff ≤ 1 / 3)
    (hMean : ∀ (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
      (root : Fin b.particles) (hRoot : root ∉ F) (x y : Pos),
      SubperiodSplitDeficitBoundAE b root v l hr τ σ F hRoot radius regularity clearance
        anchorCap visitorCap baseline fill ε x y)
    {base : ℕ} (H J : ℕ) {x y : ℕ → Child base}
    (hb : 4 ≤ base) (hb30 : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    (hm : 0 < base ^ (H + (J + 1)))
    (hRadius : radius = torusMeshWidth b.side (base ^ (H + (J + 1))))
    (hLarge : 1 ≤ radius)
    (hDistinct : ancestor x (H + (J + 1)) ≠ ancestor y (H + (J + 1)))
    (hs : 0 ≤ clearance) (hsr : clearance ≤ radius)
    (hCell : ((visitorCap + anchorCap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) ≤ radius ^ 3 / 2)
    {lower upper a δ e D errU errV localU localV replU replV : ℝ}
    (hLowerPos : 0 < lower) (hUpperPos : 0 < upper) (ha : 0 < a)
    (hδ : 0 < δ) (hδe : δ ≤ e) (hD : 0 < D)
    {U V : Set Pos} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hvolU : 0 < (volume : Measure Pos).real U) (hvolV : 0 < (volume : Measure Pos).real V)
    (p : ℝ≥0∞) {R ζ : ℝ} (hR : R ≤ (base : ℝ) ^ (J + 1)) (hζ : 0 ≤ ζ) (hζb : (base : ℝ) ^ ζ = 2)
    (hBad : ∀ S : Finset GoodSiteWitness.Position,
      GoodSiteWitness.BalancedPeriodicSites (base ^ H) (base ^ (J + 1)) R ζ S →
      ν[cutoff,hm] {p | ∀ w ∈ S, canonicalSubperiodTerminalFineBad b hm a radius p w} ≤ p ^ S.card) :
    let siteU := ancestor x (H + (J + 1))
    let siteV := ancestor y (H + (J + 1))
    let p' := (base : ℝ≥0∞) ^ 6 * p
    let reject := rejectionBound base p'.toReal
    let vBall := 4 * Real.pi * clearance ^ 3
    let G := deletionRetainedUnaryDensityConstant lower upper
    let M := max G 2 / radius ^ 3
    let ratio := max 1 (2 * G)
    let d := 1 - M * (((visitorCap + anchorCap : ℕ) : ℝ) * vBall)
    let q := max ((2 / a) / radius) ((2 * (max G 2 / d) / δ) / radius)
    let κ := 14 * (4 * M * vBall) + q * (ratio / d - 1)
    let bound := Real.sqrt (Real.exp
      ((54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) *
        (κ * (379 * (base : ℝ) * 61 ^ 3))) - 1)
    let routeError := bound + 6 * M * (anchorCap : ℝ) * vBall + bound
    p' < 1 → (base : ℝ≥0∞) ^ 6 * p' ^ (1 / (61 ^ 3 : ℝ)) < 1 →
    M * (((visitorCap + anchorCap : ℕ) : ℝ) * vBall) ≤ 1 / 2 →
    M * (((2 * anchorCap : ℕ) : ℝ) * vBall) ≤ 1 / 4 → M * vBall ≤ 1 / 8 →
    κ * (379 * (base : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (base : ℝ)))⁻¹ →
    (∫ p, |L[hm,siteU,U] p - e| ∂ν[cutoff,hm]) ≤ errU →
    (∫ p, |L[hm,siteV,V] p - e| ∂ν[cutoff,hm]) ≤ errV →
    CanonicalSubperiodTerminalEndpointBounds b v T l hr radius regularity clearance anchorCap
      visitorCap baseline fill siteU U cutoff 1 D localU replU →
    CanonicalSubperiodTerminalEndpointBounds b v T l hr radius regularity clearance anchorCap
      visitorCap baseline fill siteV V cutoff 1 D localV replV →
    (∀ k, ∀ᵐ p ∂η[cutoff,hm] k, accepted[hm,a,x,y] ⟨k, p⟩ →
      let f := (out[k]).symm p
      let density := canonicalSubperiodRecordedArmDensity b v hr (ac[k.1]).1.val (ac[k.1]).2.val Finset.univ
        F[k.1] radius regularity clearance anchorCap visitorCap baseline fill
      let anchor := canonicalSubperiodRouteArmAnchor b (ac[k.1]).1.val (ac[k.1]).2.val F[k.1]
      (∀ (i : R[k]) d z, density (canonicalSubperiodRouteArm b F[k.1] i.val d) (f.1, z) ≤
        ENNReal.ofReal (upper / radius ^ 3)) ∧
      (∀ (i : R[k]) d z, z ∈ canonicalSubperiodFixedAllowed b F[k.1] clearance f.1 →
        torusDistance b.side (anchor f.1 i.val d) z ≤ 4 * radius →
        ENNReal.ofReal (lower / radius ^ 3) ≤ density (canonicalSubperiodRouteArm b F[k.1] i.val d) (f.1, z))) →
    let μ := uniformInsertedRoot b.side
    ENNReal.ofReal ((e - 2 * (errU + errV) - e * reject - e * routeError / 2 - replU - replV) / D) *
        (μ U * μ V) ≤ ∫⁻ p in U ×ˢ V, canonicalOpenCycleKernel b v T p.1 p.2 ∂μ.prod μ := by
  intro siteU siteV p' reject vBall G M ratio d q κ bound routeError hp hSmall hOuter hInner hOne hκ
    hErrU hErrV hBoundsU hBoundsV hDensity μ
  have hν : IsProbabilityMeasure ν[cutoff,hm] :=
    isProbabilityMeasure_canonicalSubperiodTerminalCellEnvironment b v l hr radius regularity clearance anchorCap
      visitorCap baseline fill T hl ht hZ hRange (zero_le_one.trans hLarge) hε hCutoff hCutoffHalf hScale hCutoffSmall
      (fun τ σ F root hRoot x ↦ hMean τ σ F root hRoot x x) hm
  have hReject := canonicalSubperiodTerminalRouteRejection_le b hb H (J + 1) hm a radius x y ν[cutoff,hm]
    p hR hζ hζb hBad hp hSmall
  have hRec := canonicalTerminalRectangle_ge_of_subperiodPhysicalRoutes b v T l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl ht hZ hSide hN hRange hε hCutoff hCutoffHalf hScale hCutoffSmall
    hMean hb (show H + J < H + (J + 1) by omega) hb30 hContract hm hRadius hLarge hDistinct hs hsr hCell
    hLowerPos hUpperPos ha hδ hδe hD hU hV hvolU hvolV accept[hm,a,x,y]
    (measurable_canonicalSubperiodTerminalRouteAcceptance b hm a radius x y)
    (Filter.Eventually.of_forall (canonicalSubperiodTerminalRouteAcceptance_mem_Icc b hm a radius x y))
    hOuter hInner hOne hκ hErrU hErrV hReject hBoundsU hBoundsV
  apply hRec
  intro k
  filter_upwards [hDensity k] with p hP
  intro hWeight
  have hAccept : accepted[hm,a,x,y] ⟨k, p⟩ := by
    by_contra hn
    have hn' : (⟨k, p⟩ : CanonicalSubperiodTerminalExterior b _) ∉ {p | accepted[hm,a,x,y] p} := hn
    have hz : accept[hm,a,x,y] ⟨k, p⟩ = 0 := indicator_of_notMem hn' _
    rw [hz, mul_zero] at hWeight
    exact lt_irrefl _ hWeight
  obtain ⟨hUpper, hLower⟩ := hP hAccept
  obtain ⟨Good, O, hAccepted, hChild, hSupply⟩ :=
    canonicalSubperiodTerminalRouteAccepted_supply b hm a radius x y ⟨k, p⟩ hAccept
  exact ⟨hUpper, hLower, Good, O, hAccepted, hChild, fun path w hw _ _ ↦ hSupply path w hw⟩

end
end BoseEinstein

