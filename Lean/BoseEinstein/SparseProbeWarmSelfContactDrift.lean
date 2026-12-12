import BoseEinstein.SparseProbeWarmSelfContactScale
import BoseEinstein.SparseProbeWarmDriftScaling

/-! The self-contact coefficient is uniform when each microscopic bin
has bounded physical drift. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect
open private SparseWarmPiece from BoseEinstein.SparseProbeWarmSelfContactUnion
open private sparseWarmPhysicalMeshSize_bounds from BoseEinstein.SparseProbeWarmSelfContactScale

noncomputable section

set_option maxHeartbeats 1600000 in
/-- The coefficient of the actual self-contact probability is independent
of the full normalized pin distance. That distance enters the
volume-vanishing winding term. -/
theorem exists_sparseWholePeriodDirectSelfBad_dilute_le_of_pinSpeed {c₀ A : ℝ} (hc₀ : 0 < c₀) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) [Subsingleton s.Active]
        (root : s.Active) (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray)
        (x : Torus b.side),
      c₀ ≤ s.halfTime.val → ∀ {H : ℝ}, 0 ≤ H → H * Real.sqrt (2 * s.armDuration.val) ≤ s.armDuration.val →
      (∀ d, torusDistance b.side (s.sparseWholePeriodAnchor root z (sparseRootArmIndex s root d).2) x ≤
        (H / 2) * Real.sqrt (2 * s.armDuration.val)) →
      ∀ {u r : ℝ}, 0 < u → u ≤ 1 → 0 ≤ r → r ≤ A * u → 4 * u ^ 2 ≤ s.halfTime.val →
      let m := sparseWarmPhysicalMeshSize u s.halfTime.val
      let y := fun d ↦ s.sparseWholePeriodCenteredEnd root z d x
      (Bridge.law.prod Bridge.law) {β | s.sparseWholePeriodDirectSample root z ξ
        (fun _ ↦ y 0) (fun _ ↦ y 1) (x, β) ∈ s.sparseWholePeriodSelfBad r} ≤
        ENNReal.ofReal (C * u * s.armDuration.val) +
          ((m * (Fintype.card (SparseWarmPiece s)) ^ 2 : ℕ) : ℝ≥0∞) *
            sparseWarmSelfWindingTail b.side.val (Real.sqrt (2 * s.armDuration.val)) H := by
  obtain ⟨C, hC, hBound⟩ := exists_sparseWholePeriodDirectSelfBad_bound (add_nonneg hA zero_le_one)
  let K := C / (c₀ * Real.sqrt c₀)
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro b k s _ root z ξ x hHalf H hH hSpeed hPins u r hu hu₁ hr hR hSmall m y
  let t := s.halfTime.val
  let n := (halfPieces k : ℝ)
  let δ := 1 / ((m : ℝ) * n)
  let a := Real.sqrt (2 * s.armDuration.val)
  have ht : 0 < t := s.halfTime.property
  have hN : 1 ≤ n := by
    unfold n halfPieces
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hN₀ : 0 < n := zero_lt_one.trans_le hN
  obtain ⟨hm, hm₀, hm₁⟩ := sparseWarmPhysicalMeshSize_bounds hu hSmall
  change 4 ≤ m at hm
  change t / u ^ 2 ≤ (m : ℝ) at hm₀
  change (m : ℝ) ≤ 2 * t / u ^ 2 at hm₁
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : 0 < a := Real.sqrt_pos.2 (mul_pos (by norm_num) s.armDuration.property)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hDur : s.armDuration.val = n * t := s.armDuration_val
  have hRadiusScale : u ≤ a * Real.sqrt δ := by
    have hmU : (m : ℝ) * u ^ 2 ≤ 2 * t := (le_div_iff₀ (sq_pos_of_pos hu)).mp hm₁
    have hEq : (2 * s.armDuration.val) * δ = 2 * t / (m : ℝ) := by
      rw [hDur]
      unfold δ
      field_simp
    change u ≤ Real.sqrt (2 * s.armDuration.val) * Real.sqrt δ
    rw [← Real.sqrt_mul (mul_nonneg (by norm_num) s.armDuration.property.le), hEq, ← Real.sqrt_sq hu.le]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hm').mpr (by linarith only [hmU]))
  have hBinPhysical : s.armDuration.val * δ ≤ 1 := by
    rw [hDur]
    have hEq : n * t * δ = t / (m : ℝ) := by unfold δ; field_simp
    rw [hEq]
    have htU : t / (m : ℝ) ≤ u ^ 2 := (div_le_iff₀ hm').mpr (by
      have h := (div_le_iff₀ (sq_pos_of_pos hu)).mp hm₀
      linarith only [h])
    exact htU.trans (by nlinarith only [sq_nonneg u, mul_le_mul_of_nonneg_left hu₁ hu.le])
  have hDrift := sparseProbe_warmNormalizedDrift_le_one s.armDuration.property hH hδ hBinPhysical hSpeed
  have hDrift' : H * δ ≤ Real.sqrt δ := by
    have h := mul_le_mul_of_nonneg_right hDrift (Real.sqrt_nonneg δ)
    rw [one_mul, mul_assoc, ← pow_two, Real.sq_sqrt hδ] at h
    exact h
  have hRadius : r / a + H * δ ≤ (A + 1) * Real.sqrt δ := by
    rw [add_mul, one_mul]
    refine add_le_add ((div_le_iff₀ ha).mpr (hR.trans ?_)) hDrift'
    rw [show A * Real.sqrt δ * a = A * (a * Real.sqrt δ) by ring]
    exact mul_le_mul_of_nonneg_left hRadiusScale hA
  refine (hBound s root z ξ x y (fun d ↦ s.sparseWholePeriodCenteredEnd_project root z d x) hH
    (fun d ↦ (s.norm_sparseWholePeriodCenteredEnd_sub_le root z d x).trans (hPins d)) hm hr hRadius).trans ?_
  apply add_le_add _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  have hSqrt : Real.sqrt t ≤ u * Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_sq hu.le, ← Real.sqrt_mul (sq_nonneg u)]
    exact Real.sqrt_le_sqrt (by
      have h := (div_le_iff₀ (sq_pos_of_pos hu)).mp hm₀
      linarith only [h])
  have hs₀ : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsv : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm'
  have hk : ((k : ℝ) + 1) ≤ n := by
    unfold n halfPieces
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hDenom : c₀ * Real.sqrt c₀ ≤ t * Real.sqrt t :=
    mul_le_mul hHalf (Real.sqrt_le_sqrt hHalf) (Real.sqrt_nonneg _) ht.le
  change C * ((k : ℝ) + 1) / Real.sqrt (m : ℝ) ≤ K * u * s.armDuration.val
  calc
    _ ≤ C * ((k : ℝ) + 1) * (u / Real.sqrt t) := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (le_div_iff₀ hs₀).mpr (((inv_mul_le_iff₀ hsv).mpr (by simpa only [mul_comm] using hSqrt)))
    _ ≤ C * n * (u / Real.sqrt t) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk hC) (div_nonneg hu.le hs₀.le)
    _ = (C / (t * Real.sqrt t)) * u * s.armDuration.val := by rw [hDur]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hC (by positivity) hDenom) hu.le) s.armDuration.property.le

end
end BoseEinstein.OpenArmWholePeriodStitch
