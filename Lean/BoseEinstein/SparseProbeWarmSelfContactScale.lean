import BoseEinstein.SparseProbeWarmSelfContactBound

/-! Dilute physical scales for the complete warm self-contact estimate. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Finset MeasureTheory MarkedSegment
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect
open private SparseWarmPiece from BoseEinstein.SparseProbeWarmSelfContactUnion
open private staticProbeCenteredDisplacement staticProbeCenteredDisplacement_sq
  from BoseEinstein.StaticProbeRootCenteredGeometry

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- The direct endpoint pin uses the nearest coordinate displacement,
whose supremum norm is controlled by the physical torus distance. -/
theorem norm_sparseWholePeriodCenteredEnd_sub_le [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (d : Fin 2) (x : Torus b.side) :
    ‖localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z (sparseRootArmIndex s root d).2) -
      s.sparseWholePeriodCenteredEnd root z d x‖ ≤
      torusDistance b.side (s.sparseWholePeriodAnchor root z (sparseRootArmIndex s root d).2) x := by
  let a := s.sparseWholePeriodAnchor root z (sparseRootArmIndex s root d).2
  let p := staticProbeCenteredDisplacement b.side a x
  have hEq : localTorusPositionLift b.side a - s.sparseWholePeriodCenteredEnd root z d x = -p := by
    unfold sparseWholePeriodCenteredEnd
    change localTorusPositionLift b.side a - (localTorusPositionLift b.side a + p) = -p
    abel
  rw [hEq, norm_neg]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro j
  have hSq : (p j) ^ 2 ≤ (torusDistance b.side a x) ^ 2 := by
    rw [← staticProbeCenteredDisplacement_sq]
    exact Finset.single_le_sum (f := fun i ↦ (p i) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  rw [Real.norm_eq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by rwa [sq_abs])

/-- Use physical bins on the scale of the hard radius squared. -/
def sparseWarmPhysicalMeshSize (u t : ℝ) : ℕ := ⌈t / u ^ 2⌉₊

private theorem sparseWarmPhysicalMeshSize_bounds {u t : ℝ} (hu : 0 < u) (ht : 4 * u ^ 2 ≤ t) :
    let m := sparseWarmPhysicalMeshSize u t
    4 ≤ m ∧ t / u ^ 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * t / u ^ 2 := by
  intro m
  have hq : 4 ≤ t / u ^ 2 := (le_div_iff₀ (sq_pos_of_pos hu)).mpr ht
  have hlo : t / u ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hhi : (m : ℝ) < t / u ^ 2 + 1 := Nat.ceil_lt_add_one (by linarith only [hq])
  refine ⟨by exact_mod_cast (hq.trans hlo), hlo, ?_⟩
  rw [mul_div_assoc]
  linarith only [hhi, hq]

set_option maxHeartbeats 1600000 in
/-- On the actual rounded dilute mesh, the warm self-contact probability
is at most a uniform constant times u times the arm duration, plus the
volume-vanishing winding term. -/
theorem exists_sparseWholePeriodDirectSelfBad_dilute_le {c₀ A H : ℝ} (hc₀ : 0 < c₀) (hA : 0 ≤ A) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) [Subsingleton s.Active]
        (root : s.Active) (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray)
        (x : Torus b.side),
      c₀ ≤ s.halfTime.val →
      (∀ d, torusDistance b.side (s.sparseWholePeriodAnchor root z (sparseRootArmIndex s root d).2) x ≤
        (H / 2) * Real.sqrt (2 * s.armDuration.val)) →
      ∀ {u r : ℝ}, 0 < u → 0 ≤ r → r ≤ A * u → 4 * u ^ 2 ≤ s.halfTime.val →
      let m := sparseWarmPhysicalMeshSize u s.halfTime.val
      let y := fun d ↦ s.sparseWholePeriodCenteredEnd root z d x
      (Bridge.law.prod Bridge.law) {β | s.sparseWholePeriodDirectSample root z ξ
        (fun _ ↦ y 0) (fun _ ↦ y 1) (x, β) ∈ s.sparseWholePeriodSelfBad r} ≤
        ENNReal.ofReal (C * u * s.armDuration.val) +
          ((m * (Fintype.card (SparseWarmPiece s)) ^ 2 : ℕ) : ℝ≥0∞) *
            sparseWarmSelfWindingTail b.side.val (Real.sqrt (2 * s.armDuration.val)) H := by
  obtain ⟨C, hC, hBound⟩ := exists_sparseWholePeriodDirectSelfBad_bound (add_nonneg hA hH)
  let K := C / (c₀ * Real.sqrt c₀)
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro b k s _ root z ξ x hHalf hPins u r hu hr hR hSmall m y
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
  have hm₄ : 4 ≤ (m : ℝ) := by exact_mod_cast hm
  have ha : 0 < a := Real.sqrt_pos.2 (mul_pos (by norm_num) s.armDuration.property)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ₁ : δ ≤ 1 := (div_le_one (by positivity : 0 < (m : ℝ) * n)).mpr
    (by simpa only [one_mul] using mul_le_mul (show 1 ≤ (m : ℝ) by linarith only [hm₄]) hN (by norm_num) hm'.le)
  have hRootδ : δ ≤ Real.sqrt δ := Real.le_sqrt_of_sq_le (by nlinarith only [mul_le_mul_of_nonneg_left hδ₁ hδ])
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
  have hRadius : r / a + H * δ ≤ (A + H) * Real.sqrt δ := by
    rw [add_mul]
    refine add_le_add ((div_le_iff₀ ha).mpr (hR.trans ?_)) (mul_le_mul_of_nonneg_left hRootδ hH)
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
