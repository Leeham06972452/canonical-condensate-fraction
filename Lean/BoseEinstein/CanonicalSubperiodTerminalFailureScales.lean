import BoseEinstein.DeletionTransportSubperiodTerminalIntensityScales
import BoseEinstein.CanonicalSubperiodTerminalJointSiteBounds

/-! # Uniform recording and site-test tolerances for the subperiod comparison -/

namespace BoseEinstein

open Filter GoodSiteRouting GoodSiteWitness MeasureTheory Set
open scoped Classical ENNReal Topology

noncomputable section

/-- One tolerance for the physical tests and the selection loss guarantees
both the route-rejection budget and the single-site intensity budget. -/
theorem exists_subperiodTerminalFailureBase (base : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ pMax : ℝ≥0∞, 0 < pMax ∧ pMax ≤ 1 ∧
      ∀ pTest pSelection : ℝ≥0∞, pTest ≤ pMax → pSelection ≤ pMax →
        let p := (base : ℝ≥0∞) ^ 6 * goodSiteJointFailureBase 7 (max pTest pSelection)
        p < 1 ∧ (base : ℝ≥0∞) ^ 6 * p ^ (1 / (61 ^ 3 : ℝ)) < 1 ∧
          rejectionBound base p.toReal < ε ∧ 5 * pTest.toReal < ε := by
  let C : ℝ≥0∞ := (base : ℝ≥0∞) ^ 6
  let p (x : ℝ≥0∞) := C * goodSiteJointFailureBase 7 x
  let q (x : ℝ≥0∞) := C * (p x) ^ (1 / (61 ^ 3 : ℝ))
  have hC : C ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top base)
  have hp : Tendsto p (𝓝 0) (𝓝 0) := by
    simpa only [p, mul_zero] using ENNReal.Tendsto.const_mul (a := C)
      (tendsto_goodSiteJointFailureBase (by norm_num : 0 < 7)) (Or.inr hC)
  have hExp : 0 < (1 / (61 ^ 3 : ℝ)) := by norm_num
  have hq : Tendsto q (𝓝 0) (𝓝 0) := by
    have hPow := (ENNReal.continuous_rpow_const (y := 1 / (61 ^ 3 : ℝ))).continuousAt.tendsto.comp hp
    rw [ENNReal.zero_rpow_of_pos hExp] at hPow
    simpa only [q, Function.comp_def, mul_zero] using ENNReal.Tendsto.const_mul (a := C) hPow (Or.inr hC)
  have hReal : Tendsto ENNReal.toReal (𝓝 0) (𝓝 0) := by
    simpa only [ENNReal.toReal_zero] using ENNReal.tendsto_toReal ENNReal.zero_ne_top
  have hRejection := (tendsto_rejectionBound base).comp (hReal.comp hp)
  have hSite : Tendsto (fun x : ℝ≥0∞ ↦ 5 * x.toReal) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using hReal.const_mul (5 : ℝ)
  have hAll : ∀ᶠ x in 𝓝 (0 : ℝ≥0∞),
      p x < 1 ∧ q x < 1 ∧ rejectionBound base (p x).toReal < ε ∧ 5 * x.toReal < ε :=
    ((tendsto_order.1 hp).2 _ zero_lt_one).and (((tendsto_order.1 hq).2 _ zero_lt_one).and
      (((tendsto_order.1 hRejection).2 _ hε).and ((tendsto_order.1 hSite).2 _ hε)))
  obtain ⟨p₀, hp₀, hBound⟩ := ENNReal.nhds_zero_basis_Iic.eventually_iff.mp hAll
  refine ⟨min p₀ 1, lt_min hp₀ zero_lt_one, min_le_right _ _, ?_⟩
  intro pTest pSelection hTest hSelection
  let x := max pTest pSelection
  have hx : x ≤ min p₀ 1 := max_le hTest hSelection
  obtain ⟨hP, hQ, hRej, hSite'⟩ := hBound (show x ∈ Iic p₀ from hx.trans (min_le_left _ _))
  have hxTop : x ≠ ∞ := (hx.trans (min_le_right _ _)).trans_lt (by simp) |>.ne
  exact ⟨hP, hQ, hRej,
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hxTop (le_max_left _ _)) (by norm_num)).trans_lt hSite'⟩

/-- For the whole rounded band, one positive recording rate meets the joint
selection-loss probability and the interaction edge-deficit constraints. -/
theorem exists_subperiodTerminalRecordingScale_for_roundedBand (cap : ℕ) {B nominal a η : ℝ}
    (hNominal : 0 ≤ nominal) (ha : 0 ≤ a) (hη : 0 < η)
    {pMax : ℝ≥0∞} (hpMax : 0 < pMax) (hpMaxTop : pMax ≠ ∞) :
    ∃ q edge : ℝ, 0 < q ∧ q ≤ 1 / 2 ∧ q ≤ η ∧ 0 < edge ∧
      (∀ anchorCap ≤ cap, edge ≤ q ^ (4 * (anchorCap + 1)) ∧
        2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3) ∧
      ∀ R ∈ Ico nominal (B * nominal), ENNReal.ofReal (3 * (⌈a * R ^ 3 / 2⌉₊ : ℕ) * 2 * q) ≤ pMax := by
  let K := ⌈a * (B * nominal) ^ 3 / 2⌉₊
  let rate := pMax.toReal / (6 * ((K : ℝ) + 1))
  have hRate : 0 < rate := div_pos (ENNReal.toReal_pos hpMax.ne' hpMaxTop) (by positivity)
  obtain ⟨q, edge, hq, hqHalf, hqRate, hEdge, hCap⟩ :=
    exists_subperiodTerminalRecordingScale cap (lt_min hη hRate)
  refine ⟨q, edge, hq, hqHalf, hqRate.trans (min_le_left _ _), hEdge, hCap, ?_⟩
  intro R hR
  have hK : (⌈a * R ^ 3 / 2⌉₊ : ℝ) ≤ (K : ℝ) := by
    have hCube := pow_le_pow_left₀ (hNominal.trans hR.1) hR.2.le 3
    exact_mod_cast (Nat.ceil_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hCube ha) (by norm_num : (0 : ℝ) ≤ 2)))
  rw [← ENNReal.ofReal_toReal hpMaxTop]
  apply ENNReal.ofReal_le_ofReal
  calc
    3 * (⌈a * R ^ 3 / 2⌉₊ : ℕ) * 2 * q ≤ (6 * ((K : ℝ) + 1)) * q := by
      rw [show (3 : ℝ) * (⌈a * R ^ 3 / 2⌉₊ : ℕ) * 2 = 6 * ↑⌈a * R ^ 3 / 2⌉₊ by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hK]) (by norm_num)) hq.le
    _ ≤ pMax.toReal := by
      have h := (le_div_iff₀ (by positivity : 0 < (6 * ((K : ℝ) + 1)))).mp
        (hqRate.trans (min_le_right η rate))
      rwa [mul_comm] at h

/-- Joint site tests supply the discarded-site part of the physical
intensity error. The remaining costs apply on the actual endpoint cube. -/
theorem canonicalSubperiodTerminalPhysicalIntensityError_le_of_jointSiteBounds
    (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
    (regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
    {m n L : ℕ} (hMesh : m = n * L) (hL : 0 < L) {period ζ quota : ℝ} (hζ : 0 ≤ ζ)
    (site : Child m) (w : ℝ) (Q : Set (Torus b.side)) {e cutoff loss ε : ℝ}
    {pTest : ℝ≥0∞} (hpTest : pTest ≤ 1) (hSite : 5 * pTest.toReal ≤ ε)
    (hTests : CanonicalSubperiodJointSiteBounds b r (torusMeshWidth b.side m) regularity clearance
      anchorCap visitorCap (m := m) (canonicalSubperiodLiftedMeasure b v T l hr) n L period ζ quota pTest)
    (he : e ∈ Icc (0 : ℝ) 1) (hε : ε ≤ 1) (hCutoff : 0 ≤ cutoff) (hCutoffSmall : cutoff ≤ ε / 12)
    (hPop : canonicalSubperiodTerminalCountDeviation b v T Q e ≤ ε)
    (hDiameter : canonicalSubperiodTerminalTrimmedDiameterCost b v T l hr (torusMeshWidth b.side m) w Q ≤ ε)
    (hExclusion : (loss / (volume : Measure (Torus b.side)).real Q) *
      ((b.particles : ℝ) / b.side.val ^ 3 * (4 * Real.pi *
        (6 * torusMeshWidth b.side m + torusMeshWidth b.side m) ^ 3)) ≤ ε) :
    canonicalSubperiodTerminalPhysicalIntensityError b v T l hr regularity clearance anchorCap visitorCap
      site w Q e cutoff loss ≤ 6 * ε := by
  have hFailure := hTests.measureReal_sitePass_compl_le b r (torusMeshWidth b.side m) regularity clearance
    anchorCap visitorCap hMesh hL hζ site (canonicalSubperiodLiftedMeasure b v T l hr)
    (hpTest.trans_lt (by simp) |>.ne)
  have hε₀ : 0 ≤ ε := (mul_nonneg (by norm_num) ENNReal.toReal_nonneg).trans hSite
  have hFailed := (mul_le_mul_of_nonneg_left (hFailure.trans hSite) he.1).trans
    (mul_le_of_le_one_left hε₀ he.2)
  have hRecord : (6 * cutoff) * (e + canonicalSubperiodTerminalCountDeviation b v T Q e) ≤ ε := by
    refine (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hCutoff)).trans
      (show (6 * cutoff) * 2 ≤ ε by linarith only [hCutoffSmall])
    linarith only [he.2, hPop, hε]
  unfold canonicalSubperiodTerminalPhysicalIntensityError
  dsimp only
  linarith only [hPop, hDiameter, hFailed, hRecord, hExclusion]

end
end BoseEinstein
