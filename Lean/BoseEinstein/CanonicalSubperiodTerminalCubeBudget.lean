import BoseEinstein.CanonicalSubperiodTerminalFailureScales
import BoseEinstein.CanonicalSubperiodTerminalMesh
import BoseEinstein.CanonicalSubperiodTerminalRectangleEstimates

/-! # Uniform terminal-cube comparison on the native subperiod law -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting GoodSiteWitness OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

set_option maxHeartbeats 1800000 in
/-- The physical subperiod estimates give one coefficient for all distinct
terminal sites and all terminal cubes with the chosen subdivision. -/
theorem terminalCubeKernelLowerBound_of_subperiodPhysicalBudgets
    (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
    (regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : SubperiodSplitArm b) (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) (hSide : r ≤ b.side.val ^ 2) (hN : 0 < b.particles)
    {edge cutoff : ℝ} (hEdge : 0 < edge) (hCutoff : 0 < cutoff) (hCutoffHalf : cutoff ≤ 1 / 2)
    (hScale : edge ≤ cutoff ^ (4 * (anchorCap + 1)))
    (hCutoffSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * cutoff ≤ 1 / 3)
    {base : ℕ} (H J : ℕ) (hBase : 30 < base)
    (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {lower upper a δ e d ε : ℝ} (hLower : 0 < lower) (hUpper : 0 < upper) (ha : 0 < a)
    (hδ : 0 < δ) (hδe : δ ≤ e) (he : e ≤ 1) (hd : 0 ≤ d) (hε : ε ≤ 1) (hq : cutoff ≤ ε / 12)
    {w : ℝ} (hw : 0 < w) (hwHalf : w < 1 / 2) {n : ℕ} (hn : 0 < n)
    {pTest : ℝ≥0∞} (hTestBase : pTest ≤ 1) {period ζ : ℝ} (hPeriod : period ≤ (base : ℝ) ^ (J + 1))
    (hζ : 0 ≤ ζ) (hζb : (base : ℝ) ^ ζ = 2) :
    let m := base ^ (H + (J + 1))
    let hm : 0 < m := pow_pos (show 0 < base by omega) _
    let R := torusMeshWidth b.side m
    let quota := a * R ^ 3 / 2
    let pSelection := ENNReal.ofReal (3 * (⌈quota⌉₊ : ℕ) * 2 * cutoff)
    let p := (base : ℝ≥0∞) ^ 6 * goodSiteJointFailureBase 7 (max pTest pSelection)
    let vBall := 4 * Real.pi * clearance ^ 3
    let G := deletionRetainedUnaryDensityConstant lower upper
    let M := max G 2 / R ^ 3
    let floor := 1 - M * (((visitorCap + anchorCap : ℕ) : ℝ) * vBall)
    let loss := M / floor * (((2 * anchorCap : ℕ) : ℝ) * vBall)
    let atom := max ((2 / a) / R) ((2 * (max G 2 / floor) / δ) / R)
    let overlap := 14 * (4 * M * vBall) + atom * (max 1 (2 * G) / floor - 1)
    let bound := Real.sqrt (Real.exp
      ((54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) *
        (overlap * (379 * (base : ℝ) * 61 ^ 3))) - 1)
    let U (i : Child m) (k : Child n) := torusTerminalCube b.side i w k
    confinementRange v ≤ R →
    (∀ (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles)) (i : Fin b.particles)
      (hi : i ∉ F) (x y : Torus b.side), SubperiodSplitDeficitBoundAE b i v l hr τ σ F hi R regularity clearance
        anchorCap visitorCap baseline fill edge x y) →
    (∀ k : CanonicalSubperiodTerminalCellIndex b m,
      CanonicalSubperiodTerminalNativeArmDensityBounds b k.1 v l hr R regularity clearance
        anchorCap visitorCap baseline fill cutoff lower upper hm k.2) →
    CanonicalSubperiodJointSiteBounds b r R regularity clearance anchorCap visitorCap (m := m)
      (canonicalSubperiodLiftedMeasure b v T l hr) (base ^ H) (base ^ (J + 1)) period ζ quota pTest →
    pSelection ≤ 1 →
    (p < 1 ∧ (base : ℝ≥0∞) ^ 6 * p ^ (1 / (61 ^ 3 : ℝ)) < 1 ∧
      rejectionBound base p.toReal ≤ ε ∧ 5 * pTest.toReal ≤ ε) →
    (1 ≤ R ∧ 0 ≤ clearance ∧ clearance ≤ R ∧
      ((visitorCap + anchorCap : ℕ) : ℝ) * vBall ≤ R ^ 3 / 2 ∧
      M * (((visitorCap + anchorCap : ℕ) : ℝ) * vBall) ≤ 1 / 2 ∧
      M * (((2 * anchorCap : ℕ) : ℝ) * vBall) ≤ 1 / 4 ∧ M * vBall ≤ 1 / 8 ∧
      overlap * (379 * (base : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (base : ℝ)))⁻¹ ∧
      bound + 6 * M * (anchorCap : ℝ) * vBall + bound ≤ ε) →
    (∀ i k, canonicalSubperiodTerminalCountDeviation b v T (U i k) e ≤ ε) →
    (∀ i k, canonicalSubperiodTerminalTrimmedDiameterCost b v T l hr R w (U i k) ≤ ε) →
    (loss / torusTerminalCubeWidth b.side m n w ^ 3) *
      ((b.particles : ℝ) / b.side.val ^ 3 * (4 * Real.pi * (6 * R + R) ^ 3)) ≤ ε →
    (∀ i k, ∃ cellError, CanonicalSubperiodTerminalEndpointBounds b v T l hr R regularity clearance
      anchorCap visitorCap baseline fill i (U i k) cutoff 1 (1 + d) cellError ε) →
    TerminalCubeKernelLowerBound b v T m n w ((e - 28 * ε) / (1 + d)) := by
  intro m hm R quota pSelection p vBall G M floor loss atom overlap bound U
    hRange hMean hArm hTests hSelection hFailures hRoute hPop hDiam hExcl hEndpoint
  obtain ⟨hp, hSmall, hReject, hSite⟩ := hFailures
  obtain ⟨hLarge, hClear, hClearR, hCell, hOuter, hInner, hOne, hOverlap, hRouteErr⟩ := hRoute
  have hmProd : m = base ^ H * base ^ (J + 1) := pow_add _ _ _
  have hB₀ : 0 < base := by omega
  have hWidth := torusTerminalCubeWidth_pos b.side hm hn hwHalf
  have hVol (i : Child m) (k : Child n) : (volume : Measure (Torus b.side)).real (U i k) =
      torusTerminalCubeWidth b.side m n w ^ 3 := by
    rw [Measure.real, show U i k = torusTerminalCube b.side i w k from rfl,
      volume_torusTerminalCube b.side hm hn i k hw.le hwHalf.le, ENNReal.toReal_ofReal (by positivity)]
  have hError (i : Child m) (k : Child n) : canonicalSubperiodTerminalPhysicalIntensityError b v T l hr
      regularity clearance anchorCap visitorCap i w (U i k) e cutoff loss ≤ 6 * ε :=
    canonicalSubperiodTerminalPhysicalIntensityError_le_of_jointSiteBounds b v T l hr regularity clearance
      anchorCap visitorCap hmProd (pow_pos hB₀ _) hζ i w (U i k) hTestBase hSite hTests
      ⟨hδ.le.trans hδe, he⟩
      hε hCutoff.le hq (hPop i k) (hDiam i k) (by rwa [hVol])
  have hVolPos (i : Child m) (k : Child n) : 0 < (volume : Measure (Torus b.side)).real (U i k) :=
    (hVol i k).symm ▸ pow_pos hWidth 3
  intro i j hij k k'
  obtain ⟨x, rfl⟩ := surjective_ancestor hB₀ (H + (J + 1)) i
  obtain ⟨y, rfl⟩ := surjective_ancestor hB₀ (H + (J + 1)) j
  let i := ancestor x (H + (J + 1))
  let j := ancestor y (H + (J + 1))
  have hCore (s : Child m) (k : Child n) : U s k ⊆ torusTrimmedMeshCell b.side s w := by
    rw [← iUnion_torusTerminalCube_eq_trimmed b.side hn s hwHalf.le]
    exact subset_iUnion (torusTerminalCube b.side s w) k
  obtain ⟨localU, hEndU⟩ := hEndpoint i k
  obtain ⟨localV, hEndV⟩ := hEndpoint j k'
  have hD : 0 < 1 + d := by positivity
  have hRect := canonicalTerminalRectangle_ge_of_subperiodPhysicalEstimates b v T l hr regularity clearance
    anchorCap visitorCap baseline fill hl ht hZ hSide hN hEdge hCutoff hCutoffHalf hScale hCutoffSmall
    H J (by omega) hBase hContract hm hij hClear hLower hUpper ha hδ hδe hD hw
    (measurableSet_torusTerminalCube b.side i w k) (measurableSet_torusTerminalCube b.side j w k')
    (hVolPos i k) (hVolPos j k')
    hTestBase hPeriod hζ hζb hLarge hClearR hRange (hCore i k) (hCore j k') hMean hArm hTests
    hSelection hp hSmall hCell hOuter hInner hOne hOverlap hEndU hEndV
  dsimp only at hRect
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hD.le)) le_rfl).trans hRect
  have he₀ : 0 ≤ e := hδ.le.trans hδe
  have hε₀ : 0 ≤ ε := (mul_nonneg (by norm_num) ENNReal.toReal_nonneg).trans hSite
  have hRejBound := (mul_le_mul_of_nonneg_left hReject he₀).trans (mul_le_of_le_one_left hε₀ he)
  have hRouteBound := (mul_le_mul_of_nonneg_left hRouteErr he₀).trans (mul_le_of_le_one_left hε₀ he)
  change e - 28 * ε ≤ e - 2 * (
      canonicalSubperiodTerminalPhysicalIntensityError b v T l hr regularity clearance anchorCap visitorCap
        i w (U i k) e cutoff loss +
      canonicalSubperiodTerminalPhysicalIntensityError b v T l hr regularity clearance anchorCap visitorCap
        j w (U j k') e cutoff loss) - e * rejectionBound base p.toReal -
      e * (bound + 6 * M * (anchorCap : ℝ) * vBall + bound) / 2 - ε - ε
  linarith only [hError i k, hError j k', hRejBound, hRouteBound, hε₀]

end
end BoseEinstein
