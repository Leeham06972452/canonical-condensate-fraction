import BoseEinstein.WarmRoundedInclusiveDiameterBudget
import BoseEinstein.CanonicalWarmGoodSiteMarkScales
import BoseEinstein.CanonicalWarmShortProbeFiniteSites
import BoseEinstein.WarmTransportPhysicalRouteFailureBudget
import BoseEinstein.SparseFieldRepulsivePressureBarrier

/-! The physical mark reserves and the joint shortage on rounded half-cubes. -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set GoodSiteRouting GoodSiteWitness MarkedSegment OAI.HardSphere
open scoped Classical ENNReal Topology
open private coldProbeInterior_subset_trimmedCell from BoseEinstein.CanonicalColdTrimmedCut
open private torusDistance_le_of_coordinateDist_le from BoseEinstein.SparseProbeGeometry

noncomputable section

/-- The closed quarter-core field tested by the repulsive pressure on
the same fine cells as the terminal half-cubes. -/
def warmMarkQuarterUnion (L : SideLength) {m : ℕ} (S : Finset (Child m)) : Set (Torus L) :=
  coldProbeHalfRegion L S (torusMeshCenter L) (torusMeshWidth L m / 4)

theorem measurableSet_warmMarkQuarterUnion (L : SideLength) {m : ℕ} (S : Finset (Child m)) :
    MeasurableSet (warmMarkQuarterUnion L S) :=
  measurableSet_coldProbeHalfRegion _ _ _ _

theorem measureReal_warmMarkQuarterUnion (L : SideLength) {m : ℕ} (hm : 0 < m) (S : Finset (Child m)) :
    (volume : Measure (Torus L)).real (warmMarkQuarterUnion L S) =
      (S.card : ℝ) * (torusMeshWidth L m / 4) ^ 3 :=
  volume_real_coldProbeQuarterCells L hm S

private theorem warmMarkQuarterUnion_exists_close (L : SideLength) {m : ℕ} (S : Finset (Child m))
    {x : Torus L} (hx : x ∈ warmMarkQuarterUnion L S) :
    ∃ i ∈ S, ∀ j, dist (torusMeshCenter L i j) (x j) ≤ torusMeshWidth L m / 8 := by
  obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp hx
  refine ⟨i, hi, fun j ↦ ?_⟩
  rw [dist_comm]
  simpa only [div_div, show (4 : ℝ) * 2 = 8 by norm_num] using Metric.mem_closedBall.mp (mem_univ_pi.mp hx j)

/-- The closed probe and half-open terminal cubes have the same
one-eighth-side buffer used by the escape estimate. -/
theorem warmMarkQuarterUnion_clearance (L : SideLength) {m : ℕ} (hm : 0 < m)
    (S : Finset (Child m)) {x y : Torus L} (hx : x ∈ warmMarkQuarterUnion L S)
    (hy : y ∉ ⋃ j ∈ S, warmMarkHalfCore L j) :
    torusMeshWidth L m / 8 ≤ torusDistance L x y := by
  obtain ⟨i, hi, hNear⟩ := warmMarkQuarterUnion_exists_close L S hx
  by_contra! h
  refine hy (Set.mem_iUnion₂.mpr ⟨i, hi, coldProbeInterior_subset_trimmedCell L hm i ?_⟩)
  apply mem_univ_pi.mpr
  intro j
  apply Metric.mem_ball.mpr
  have hCoord := (coordinateDist_le_torusDistance L x y j).trans_lt h
  have hTri := dist_triangle (y j) (x j) (torusMeshCenter L i j)
  rw [dist_comm (y j) (x j), dist_comm (x j) (torusMeshCenter L i j)] at hTri
  linarith only [hCoord, hTri, hNear j]

theorem warmMarkQuarterUnion_cover (L : SideLength) {m : ℕ} (hm : 0 < m) (S : Finset (Child m))
    {x : Torus L} (hx : x ∈ warmMarkQuarterUnion L S) :
    ∃ j ∈ S, torusDistance L (torusMeshCenter L j) x ≤ torusMeshWidth L m := by
  obtain ⟨j, hj, hNear⟩ := warmMarkQuarterUnion_exists_close L S hx
  have hr : 0 ≤ torusMeshWidth L m := (div_pos L.property (Nat.cast_pos.mpr hm)).le
  have h := torusDistance_le_of_coordinateDist_le L (torusMeshCenter L j) x
    (div_nonneg hr (by norm_num : (0 : ℝ) ≤ 8)) hNear
  refine ⟨j, hj, h.trans ?_⟩
  have hRoot : Real.sqrt 3 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_right hRoot (show 0 ≤ torusMeshWidth L m / 8 by positivity), hr]

/-- The integer retained quota used in the route-goodness predicate. -/
def warmRoundedMarkQuota (unmarked α r : ℝ) : ℕ := ⌈α * (unmarked * r ^ 3) / 160⌉₊

private theorem warmMarkedCount_mul_cube_le_volume (b : Box) {m : ℕ} (hm : 0 < m)
    (S : Finset (Child m)) : (S.card : ℝ) * torusMeshWidth b.side m ^ 3 ≤ b.volume := by
  have hN : S.card ≤ m ^ 3 := by
    simpa only [Child, Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ S
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  calc
    _ ≤ (m : ℝ) ^ 3 * torusMeshWidth b.side m ^ 3 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (pow_nonneg (div_nonneg b.side.property.le hmR.le) _)
    _ = b.volume := by
      change (m : ℝ) ^ 3 * (b.side.val / m) ^ 3 = b.side.val ^ 3
      rw [← mul_pow, mul_div_cancel₀ _ hmR.ne']

set_option maxHeartbeats 2500000 in
/-- The reserves for escaping paths, eligible marks, and long windows
are compatible with the actual quota and the physical population. Once
the four analytic costs are bounded, the raw shortage in a balanced list
has the common exponential rate. -/
theorem measure_warmRoundedMarkShortage_le_of_rates
    (b : Box) (v : Interaction) (T : Temperature) {m : ℕ} (hm : 0 < m) (S : Finset (Child m))
    (hS : S.Nonempty) (hDensity : 1 / 2 ≤ b.density) (hZ : 0 < interactionPartitionFunction b v T)
    (Q k : ℕ) (hQ : halfPieces k ≤ Q) (η : ℝ) (hη : η ∈ Ioc 0 (1 / 8 : ℝ))
    {thermal margin unmarked field fieldShort rate : ℝ} (hu₁ : unmarked ≤ 1)
    (hMargin : unmarked ≤ margin / 256) (hField : 0 ≤ field) (hFieldShort : 0 ≤ fieldShort) :
    let r := torusMeshWidth b.side m
    let α := warmRoundedRouteMarkRate η ⟨hη.1, hη.2.trans (by norm_num)⟩ k
    let width := unmarked * r ^ 3
    let D := warmMarkQuarterUnion b.side S
    let A := ⋃ j ∈ S, warmMarkHalfCore b.side j
    let scale := (volume : Measure (Torus b.side)).real D
    let E := ENNReal.ofReal (Real.exp (-((S.card : ℝ) * rate)))
    4 ≤ width → 160 ≤ (α : ℝ) * width →
    (S.card : ℝ) * rate ≤ field * (margin * scale / 2) →
    (S.card : ℝ) * rate ≤ fieldShort * (margin * scale / 8) →
    rate ≤ (α : ℝ) * width / 160 → rate ≤ (α : ℝ) * width / 320 * Real.log 2 →
    canonicalStaticFieldPressure b v T (D.indicator 1) (-field * T.val) ≤
      T.val * (-field * ((thermal + margin) * scale)) →
    mgf (canonicalShortCycleProbeCount b T D Q) (canonicalLoopMeasure b v T) fieldShort ≤
      Real.exp (fieldShort * ((thermal + margin / 8) * scale)) →
    (∀ i : Bool, canonicalLoopMeasure b v T {p | S.card * ⌊width / 2⌋₊ ≤
      (canonicalProbeEscapingLabels b D A (canonicalLoopHalfPath b T i p)).card} ≤ E) →
    (∀ n : ℕ, n * halfPieces k ≤ b.particles →
      (∫⁻ p, ∑ J ∈ admissibleCollections p.1 (halfPieces k + 1) (k + 1)
        (canonicalTerminalLargeDiameterLabels b T A Q k (r / 8) p) n,
        ∏ _i ∈ J, (unitInterval.toNNReal α : ℝ≥0∞) ∂canonicalLoopMeasure b v T) ≤
      ENNReal.ofReal (Real.exp (Real.log 2 / 4 * n + (unmarked / 640 * Real.log 2) * (α : ℝ) *
        ((S.card : ℝ) * r ^ 3) - (n : ℝ) * Real.log 2))) →
    canonicalMarkedLoopMeasure b v T α {p | ∀ j ∈ S,
      ((canonicalTerminalShortDiameterEligibleLabels b T (warmMarkHalfCore b.side j) Q k (r / 8) p).card : ℝ≥0∞) <
        (warmRoundedMarkQuota unmarked α r : ℝ≥0∞)} ≤
      ENNReal.ofReal (6 * Real.exp (-rate)) ^ S.card := by
  intro r α width D A scale E hWidth hMarked hRateLong hRateShort hRateMark hRateDia hPressure hShort hEscape hDia
  have hr : 0 < r := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hP : 0 < (halfPieces k : ℝ) := by unfold halfPieces; positivity
  have hα : 0 < (α : ℝ) := div_pos hη.1 hP
  have hMark : (α : ℝ) * (halfPieces k : ℝ) = η := div_mul_cancel₀ _ hP.ne'
  have hαP : 4 * (halfPieces k : ℝ) * (α : ℝ) ≤ 1 / 2 := by
    rw [mul_assoc, mul_comm ((halfPieces k : ℕ) : ℝ), hMark]
    linarith only [hη.2]
  let quota := warmRoundedMarkQuota unmarked α r
  let u := fun _ : Child m ↦ (quota : ℝ)
  let e := S.card * ⌊width / 2⌋₊
  let n := S.card * ⌊(α : ℝ) * width / 80⌋₊
  have hnS : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hWidth₀ : 0 ≤ width := by linarith only [hWidth]
  have hαWidth : 0 ≤ (α : ℝ) * width := mul_nonneg hα.le hWidth₀
  have hVol : (S.card : ℝ) * width ≤ (margin / 4) * scale := by
    rw [show scale = (S.card : ℝ) * (r / 4) ^ 3 from measureReal_warmMarkQuarterUnion b.side hm S]
    calc
      _ ≤ (S.card : ℝ) * ((margin / 256) * r ^ 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMargin (by positivity)) hnS
      _ = _ := by ring
  have hQuota : (quota : ℝ) ≤ (α : ℝ) * width / 80 := by
    have h := Nat.ceil_lt_add_one (div_nonneg hαWidth (by norm_num : (0 : ℝ) ≤ 160))
    change (quota : ℝ) < (α : ℝ) * width / 160 + 1 at h
    linarith only [h, hMarked]
  have hRateEscape : rate ≤ width / 8 * Real.log 2 := by
    apply hRateDia.trans (mul_le_mul_of_nonneg_right ?_ hLog.le)
    have h := mul_le_of_le_one_left hWidth₀ α.property.2
    linarith only [h, hWidth₀]
  have hReserves := warmGoodSiteMark_countReserves S u hα hWidth hMarked hVol
    (fun _ _ ↦ hQuota) (escapeActivity := 0) (diameterCost := 0) (rate := rate)
    (by simpa only [mul_zero] using
      (mul_nonneg hnS (mul_nonneg (div_nonneg hWidth₀ (by norm_num : (0 : ℝ) ≤ 8)) hLog.le)))
    (mul_nonneg hnS (mul_nonneg (div_nonneg hαWidth (by norm_num)) hLog.le)) hRateEscape hRateDia hRateMark
  have hnPop : n * halfPieces k ≤ b.particles := by
    have hPop : b.volume / 2 ≤ (b.particles : ℝ) := by
      have h := (le_div_iff₀ b.volume_pos).mp hDensity
      linarith only [h]
    have hFloor := Nat.floor_le (div_nonneg hαWidth (by norm_num : (0 : ℝ) ≤ 80))
    have hCount := warmMarkedCount_mul_cube_le_volume b hm S
    have h1 : width ≤ r ^ 3 := mul_le_of_le_one_left (pow_nonneg hr.le _) hu₁
    have h2 : η ≤ 1 := hη.2.trans (by norm_num)
    have hLe : ((n * halfPieces k : ℕ) : ℝ) ≤ (b.particles : ℝ) := calc
      _ ≤ ((S.card : ℝ) * ((α : ℝ) * width / 80)) * (halfPieces k : ℝ) := by
        simp only [n, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFloor hnS) hP.le
      _ = (S.card : ℝ) * (η * width / 80) := by rw [← hMark]; ring
      _ ≤ (S.card : ℝ) * (r ^ 3 / 80) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right ((mul_le_of_le_one_left hWidth₀ h2).trans h1) (by norm_num)) hnS
      _ ≤ b.volume / 2 := by
        have h := div_le_div_of_nonneg_right hCount (by norm_num : (0 : ℝ) ≤ 80)
        have h' := div_le_div_of_nonneg_left b.volume_pos.le (by norm_num : (0 : ℝ) < 2)
          (by norm_num : (2 : ℝ) ≤ 80)
        rw [← mul_div_assoc]
        exact h.trans h'
      _ ≤ _ := hPop
    exact_mod_cast hLe
  have hDiaRate : E ≥ ENNReal.ofReal (Real.exp (Real.log 2 / 4 * n + (unmarked / 640 * Real.log 2) * (α : ℝ) *
      ((S.card : ℝ) * r ^ 3) - (n : ℝ) * Real.log 2)) := by
    have hFloor : (α : ℝ) * width / 160 ≤ (⌊(α : ℝ) * width / 80⌋₊ : ℝ) := by
      linarith only [Nat.lt_floor_add_one ((α : ℝ) * width / 80), hMarked]
    have hnFloor : (S.card : ℝ) * ((α : ℝ) * width / 160) ≤ (n : ℝ) := by
      simpa only [n, Nat.cast_mul] using mul_le_mul_of_nonneg_left hFloor hnS
    have hnLog := mul_le_mul_of_nonneg_right hnFloor hLog.le
    have hRate := mul_le_mul_of_nonneg_left hRateDia hnS
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    rw [show (unmarked / 640 * Real.log 2) * (α : ℝ) * ((S.card : ℝ) * r ^ 3) =
      (S.card : ℝ) * ((α : ℝ) * width / 640) * Real.log 2 by dsimp only [width]; ring]
    linarith only [hnLog, hRate]
  have hRaw := canonicalMarkedLoop_measure_jointGoodSiteMarkTail b v T hZ S (warmMarkHalfCore b.side)
    (fun j _ ↦ measurableSet_torusTrimmedMeshCell _ j _) (measurableSet_warmMarkQuarterUnion b.side S)
    Q k e n (r / 8) hQ α hα hαP hField hFieldShort hPressure hShort hReserves.1 u hReserves.2.1
    (fun _ ↦ E) hEscape E ((hDia n hnPop).trans hDiaRate)
  have hBase {x : ℝ} (hx : (S.card : ℝ) * rate ≤ x) : ENNReal.ofReal (Real.exp (-x)) ≤ E :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hx))
  refine (measure_mono (fun p hp j hj ↦ ?_)).trans (hRaw.trans ?_)
  · have h : ((canonicalTerminalShortDiameterEligibleLabels b T (warmMarkHalfCore b.side j) Q k (r / 8) p).card : ℝ≥0∞) <
        (quota : ℝ≥0∞) := hp j hj
    change (_ : ℝ) ≤ (quota : ℝ)
    exact_mod_cast h.le
  · rw [ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), Fintype.sum_bool]
    calc
      _ ≤ (E + E) + (E + E) + E + E := by
        refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) le_rfl) ?_) le_rfl
        · simpa only [neg_mul] using hBase hRateLong
        · simpa only [neg_mul] using hBase hRateShort
        · simpa only [neg_div] using hBase hReserves.2.2.1
      _ = 6 * E := by ring
      _ ≤ (6 * ENNReal.ofReal (Real.exp (-rate))) ^ S.card := by
        have h := mul_ofReal_exp_card_le_pow 6 (by norm_num) (-rate) (Finset.card_pos.mpr hS)
        simpa only [E, mul_neg] using h
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6), ENNReal.ofReal_ofNat]

end
end BoseEinstein
