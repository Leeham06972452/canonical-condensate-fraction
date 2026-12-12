import BoseEinstein.CanonicalSubperiodTerminalNativeAcceptedRectangle
import BoseEinstein.CanonicalSubperiodTerminalIntensityBounds
import BoseEinstein.CanonicalSubperiodTerminalJointSiteBounds

/-! # The accepted subperiod rectangle with physical intensity estimates -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Pos" => Torus b.side
local notation "Label" => Fin b.particles
local notation "Cells[" m "]" => CanonicalSubperiodTerminalCellIndex b m
local notation "siteError" => canonicalSubperiodTerminalPhysicalIntensityError b v T l hr regularity clearance
  anchorCap visitorCap

set_option maxHeartbeats 1700000 in
/-- The rectangle error on two terminal cubes uses the explicit physical
population and site errors. The native arm bounds give both the intensity
replacement and the route comparison on the same measured law. -/
theorem canonicalTerminalRectangle_ge_of_subperiodPhysicalEstimates
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T)
    (hSide : r ≤ b.side.val ^ 2) (hN : 0 < b.particles)
    {ε cutoff : ℝ} (hε : 0 < ε) (hCutoff : 0 < cutoff) (hCutoffHalf : cutoff ≤ 1 / 2)
    (hScale : ε ≤ cutoff ^ (4 * (anchorCap + 1)))
    (hCutoffSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * cutoff ≤ 1 / 3)
    {base : ℕ} (H J : ℕ) {x y : ℕ → Child base}
    (hb : 4 ≤ base) (hb30 : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    (hm : 0 < base ^ (H + (J + 1)))
    (hDistinct : ancestor x (H + (J + 1)) ≠ ancestor y (H + (J + 1)))
    (hs : 0 ≤ clearance)
    {lower upper a δ e D localU localV replU replV : ℝ}
    (hLower : 0 < lower) (hUpper : 0 < upper) (ha : 0 < a) (hδ : 0 < δ) (hδe : δ ≤ e) (hD : 0 < D)
    {w : ℝ} (hw : 0 < w) {U V : Set Pos} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hvolU : 0 < (volume : Measure Pos).real U) (hvolV : 0 < (volume : Measure Pos).real V)
    {pTest : ℝ≥0∞} (hTestBase : pTest ≤ 1) {period ζ : ℝ} (hPeriod : period ≤ (base : ℝ) ^ (J + 1)) (hζ : 0 ≤ ζ)
    (hζb : (base : ℝ) ^ ζ = 2) :
    let m := base ^ (H + (J + 1))
    let radius := torusMeshWidth b.side m
    let siteU := ancestor x (H + (J + 1))
    let siteV := ancestor y (H + (J + 1))
    let quota := a * radius ^ 3 / 2
    let pSelection := ENNReal.ofReal (3 * (⌈quota⌉₊ : ℕ) * 2 * cutoff)
    let p := GoodSiteWitness.goodSiteJointFailureBase 7 (max pTest pSelection)
    let p' := (base : ℝ≥0∞) ^ 6 * p
    let reject := rejectionBound base p'.toReal
    let vBall := 4 * Real.pi * clearance ^ 3
    let G := deletionRetainedUnaryDensityConstant lower upper
    let M := max G 2 / radius ^ 3
    let d := 1 - M * (((visitorCap + anchorCap : ℕ) : ℝ) * vBall)
    let loss := M / d * (((2 * anchorCap : ℕ) : ℝ) * vBall)
    let q := max ((2 / a) / radius) ((2 * (max G 2 / d) / δ) / radius)
    let overlap := 14 * (4 * M * vBall) + q * (max 1 (2 * G) / d - 1)
    let bound := Real.sqrt (Real.exp
      ((54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) *
        (overlap * (379 * (base : ℝ) * 61 ^ 3))) - 1)
    let routeError := bound + 6 * M * (anchorCap : ℝ) * vBall + bound
    1 ≤ radius → clearance ≤ radius → confinementRange v ≤ radius →
    U ⊆ torusTrimmedMeshCell b.side siteU w → V ⊆ torusTrimmedMeshCell b.side siteV w →
    (∀ (τ σ : Equiv.Perm Label) (F : Finset Label) (i : Label) (hi : i ∉ F) (s t : Pos),
      SubperiodSplitDeficitBoundAE b i v l hr τ σ F hi radius regularity clearance
        anchorCap visitorCap baseline fill ε s t) →
    (∀ k : Cells[m], CanonicalSubperiodTerminalNativeArmDensityBounds b k.1 v l hr radius regularity clearance
      anchorCap visitorCap baseline fill cutoff lower upper hm k.2) →
    CanonicalSubperiodJointSiteBounds b r radius regularity clearance anchorCap visitorCap (m := m)
      (canonicalSubperiodLiftedMeasure b v T l hr) (base ^ H) (base ^ (J + 1)) period ζ quota pTest →
    pSelection ≤ 1 →
    p' < 1 → (base : ℝ≥0∞) ^ 6 * p' ^ (1 / (61 ^ 3 : ℝ)) < 1 →
    ((visitorCap + anchorCap : ℕ) : ℝ) * vBall ≤ radius ^ 3 / 2 →
    M * (((visitorCap + anchorCap : ℕ) : ℝ) * vBall) ≤ 1 / 2 →
    M * (((2 * anchorCap : ℕ) : ℝ) * vBall) ≤ 1 / 4 → M * vBall ≤ 1 / 8 →
    overlap * (379 * (base : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (base : ℝ)))⁻¹ →
    CanonicalSubperiodTerminalEndpointBounds b v T l hr radius regularity clearance anchorCap
      visitorCap baseline fill siteU U cutoff 1 D localU replU →
    CanonicalSubperiodTerminalEndpointBounds b v T l hr radius regularity clearance anchorCap
      visitorCap baseline fill siteV V cutoff 1 D localV replV →
    let errU := siteError siteU w U e cutoff loss
    let errV := siteError siteV w V e cutoff loss
    let μ := uniformInsertedRoot b.side
    ENNReal.ofReal ((e - 2 * (errU + errV) - e * reject - e * routeError / 2 - replU - replV) / D) *
        (μ U * μ V) ≤ ∫⁻ p in U ×ˢ V, canonicalOpenCycleKernel b v T p.1 p.2 ∂μ.prod μ := by
  intro m radius siteU siteV quota pSelection p p' reject vBall G M d loss q overlap bound routeError
    hLarge hsr hRange hCoreU hCoreV hMean hArm hTests hSelection hp hSmall hCell hOuter hInner hOne hOverlap
    hBoundsU hBoundsV errU errV μ
  let ν := canonicalSubperiodTerminalCellEnvironment b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill T cutoff hm
  have hd : 1 / 2 ≤ d := by dsimp only [d]; linarith only [hOuter]
  have hdPos : 0 < d := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hd
  have hLoss : loss < 1 := by
    have h : M * (((2 * anchorCap : ℕ) : ℝ) * vBall) / d ≤ 1 / 2 :=
      (div_le_iff₀ hdPos).mpr (by linarith only [hInner, hd])
    rw [mul_div_right_comm] at h
    exact h.trans_lt (by norm_num)
  have hIntensity (site : Child m) {Q : Set Pos} (hQ : MeasurableSet Q)
      (hCore : Q ⊆ torusTrimmedMeshCell b.side site w) (hVol : 0 < (volume : Measure Pos).real Q) :
      (∫ e', |canonicalSubperiodTerminalIntensity v hr radius regularity clearance anchorCap visitorCap
        baseline fill hm site ((volume : Measure Pos).real Q) Q e' - e| ∂ν) ≤ siteError site w Q e cutoff loss :=
    integral_abs_canonicalSubperiodTerminalIntensity_sub_le_of_nativeArmDensityBounds b v T l hr regularity
      clearance anchorCap visitorCap baseline fill hl ht hZ hSide hm site hs hsr hRange hw hQ hCore hVol e
      hε hCutoff hCutoffHalf hScale hCutoffSmall hLower hUpper
      (fun τ σ F i hi s ↦ hMean τ σ F i hi s s) hArm hCell hdPos hLoss
  have hBad (S : Finset GoodSiteWitness.Position)
      (hS : GoodSiteWitness.BalancedPeriodicSites (base ^ H) (base ^ (J + 1)) period ζ S) :
      ν {p | ∀ w ∈ S, canonicalSubperiodTerminalFineBad b hm a radius p w} ≤ p ^ S.card :=
    measure_canonicalSubperiodTerminalFineBad_le_of_actualSiteTests b v T l hr radius regularity clearance
      anchorCap visitorCap baseline fill hl ht hZ (zero_le_one.trans hLarge) hRange hε hCutoff hCutoffHalf hScale
      hCutoffSmall (fun τ σ F i hi s ↦ hMean τ σ F i hi s s) hm rfl hsr a S hS hTestBase hSelection
      hTests.visitor hTests.irregular hTests.close hTests.shortage
  exact canonicalTerminalRectangle_ge_of_subperiodNativeAcceptance b v T l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl ht hZ hSide hN hRange hε hCutoff hCutoffHalf hScale hCutoffSmall
    hMean H J hb hb30 hContract hm rfl hLarge hDistinct hs hsr hCell hLower hUpper ha hδ hδe hD
    hU hV hvolU hvolV p hPeriod hζ hζb hBad hp hSmall hOuter hInner hOne hOverlap
    (hIntensity siteU hU hCoreU hvolU) (hIntensity siteV hV hCoreV hvolV) hBoundsU hBoundsV
    (fun k ↦ (hArm k).mono fun _ hk _ ↦ hk)

end
end BoseEinstein
