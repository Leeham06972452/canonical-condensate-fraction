import BoseEinstein.SparseProbeWarmBathMeshClock

/-! Choose a physical bath mesh which is microscopic and respects the
midpoint of every warm replacement bridge. -/

namespace BoseEinstein

open MarkedSegment OAI.HardSphere.Wiener
open scoped NNReal

noncomputable section

/-- Round the number of bins per half-period up to an even integer. -/
def sparseProbeWarmBathEvenMesh (u t : ℝ) : ℕ := 2 * ⌈t / (2 * u ^ 2)⌉₊

theorem sparseProbeWarmBathEvenMesh_even (u t : ℝ) :
    Even (sparseProbeWarmBathEvenMesh u t) := even_two.mul_right _

theorem sparseProbeWarmBathEvenMesh_bounds {u t : ℝ} (hu : 0 < u) (ht : 4 * u ^ 2 ≤ t) :
    let m := sparseProbeWarmBathEvenMesh u t
    4 ≤ m ∧ t / u ^ 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * t / u ^ 2 := by
  intro m
  let r := t / (2 * u ^ 2)
  have hU : 0 < 2 * u ^ 2 := by positivity
  have hr : 2 ≤ r := by
    apply (le_div_iff₀ hU).mpr
    linarith only [ht]
  have hlo : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
  have hhi : (⌈r⌉₊ : ℝ) < r + 1 := Nat.ceil_lt_add_one (by linarith only [hr])
  have hm : (m : ℝ) = 2 * (⌈r⌉₊ : ℝ) := by
    unfold m sparseProbeWarmBathEvenMesh r
    push_cast
    rfl
  have hEq : 2 * r = t / u ^ 2 := by unfold r; field_simp
  refine ⟨?_, ?_, ?_⟩
  · have h : (4 : ℝ) ≤ m := by linarith only [hr, hlo, hm]
    exact_mod_cast h
  · rw [← hEq, hm]
    exact mul_le_mul_of_nonneg_left hlo (by norm_num)
  · rw [mul_div_assoc, ← hEq, hm]
    linarith only [hr, hhi]

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- The actual lifted proposal bin has the microscopic increment and
fluctuation scales needed for the normalized contact moments. -/
theorem sparseWholePeriodAnchorBin_reference_microscopic
    (a : s.Arm) (i : Fin (s.lengths.length + 1)) {u : ℝ} (hu : 0 < u)
    (ht : 4 * u ^ 2 ≤ s.halfTime.val)
    (j : Fin (sparseProbeWarmBathEvenMesh u s.halfTime.val)) :
    let d := (s.sparseWholePeriodAnchorBinEnd a i j : ℝ) - (s.sparseWholePeriodAnchorBinStart a i j : ℝ)
    let σ := Real.sqrt (2 * s.armDuration.val)
    let D := (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal (d * (1 - d))
    s.armDuration.val * d ≤ u ^ 2 ∧ 0 < d ∧ d ≤ 1 / 4 ∧
      Real.sqrt (4 * (D : ℝ)) ≤ 3 * u ∧ |σ * Real.sqrt d| ≤ 3 * u := by
  intro d σ D
  let m := sparseProbeWarmBathEvenMesh u s.halfTime.val
  let h := (halfPieces k : ℝ)
  have hh : 1 ≤ h := by
    unfold h halfPieces
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  obtain ⟨hm, hlo, _⟩ := sparseProbeWarmBathEvenMesh_bounds hu ht
  have hWidth : d = 1 / ((m : ℝ) * h) := s.sparseWholePeriodAnchorBin_width a i j
  have hPos : 0 < d := hWidth ▸ div_pos (by norm_num) (mul_pos hm₀ hh₀)
  have hDsmall : d ≤ 1 / 4 := by
    rw [hWidth]
    have hm' : 4 ≤ (m : ℝ) := by exact_mod_cast hm
    have hMu : 4 ≤ (m : ℝ) * h := by
      simpa only [mul_one] using mul_le_mul hm' hh (by norm_num : 0 ≤ (1 : ℝ)) hm₀.le
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hMu
  have hTime : s.armDuration.val * d ≤ u ^ 2 := by
    rw [s.armDuration_val, hWidth]
    change h * s.halfTime.val * (1 / ((m : ℝ) * h)) ≤ u ^ 2
    have hTimeEq : h * s.halfTime.val * (1 / ((m : ℝ) * h)) = s.halfTime.val / (m : ℝ) := by
      field_simp
    rw [hTimeEq]
    exact (div_le_iff₀ hm₀).mpr (by
      have h := (div_le_iff₀ (sq_pos_of_pos hu)).mp hlo
      linarith only [h])
  have hA : 0 ≤ σ := Real.sqrt_nonneg _
  have hPosTime : 0 ≤ 2 * s.armDuration.val := mul_nonneg (by norm_num) s.armDuration.property.le
  have hσ : σ ^ 2 = 2 * s.armDuration.val := Real.sq_sqrt hPosTime
  have hD : (D : ℝ) = σ ^ 2 * (d * (1 - d)) := by
    unfold D
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg hPos.le (by linarith only [hDsmall]))]
    rfl
  have hBig : (D : ℝ) ≤ 2 * u ^ 2 := by
    rw [hD, hσ]
    have h₁ := mul_le_mul_of_nonneg_left (show 1 - d ≤ 1 by linarith only [hPos]) hPos.le
    have h₂ := mul_le_mul_of_nonneg_left h₁ hPosTime
    nlinarith only [h₂, hTime]
  refine ⟨hTime, hPos, hDsmall, ?_, ?_⟩
  · rw [← Real.sqrt_sq (show 0 ≤ 3 * u by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith only [hBig, sq_nonneg u]
  · rw [abs_of_nonneg (mul_nonneg hA (Real.sqrt_nonneg _))]
    change Real.sqrt (2 * s.armDuration.val) * Real.sqrt d ≤ _
    rw [← Real.sqrt_mul hPosTime,
      ← Real.sqrt_sq (show 0 ≤ 3 * u by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hTime, sq_nonneg u])

/-- A bin whose anchor start precedes the buffer lies inside the buffer
extended by one microscopic bin. This permits an exact finite partition
between the localized initial estimate and the buffered majorants. -/
theorem sparseWholePeriodAnchorBin_before_buffer_covered (a : s.Arm)
    (i : Fin (s.lengths.length + 1)) {u buffer : ℝ} (hu : 0 < u)
    (ht : 4 * u ^ 2 ≤ s.halfTime.val) (j : Fin (sparseProbeWarmBathEvenMesh u s.halfTime.val))
    (hStart : s.armDuration.val * (s.sparseWholePeriodAnchorBinStart a i j : ℝ) ≤ buffer) :
    s.armDuration.val * (s.sparseWholePeriodAnchorBinEnd a i j : ℝ) ≤ buffer + u ^ 2 := by
  have h := (s.sparseWholePeriodAnchorBin_reference_microscopic a i hu ht j).1
  rw [mul_sub] at h
  linarith only [h, hStart]

end OpenArmWholePeriodStitch
end
end BoseEinstein
