import BoseEinstein.SparseFieldWholePeriodShortCycles
import BoseEinstein.SparseFieldWholePeriodCutWeight
import BoseEinstein.CanonicalTerminalShortCycleMean
import BoseEinstein.SparseFieldWholePeriodReturnCost

/-! Whole-period smoothing for each actual max-normalized signed-field sector. -/
namespace BoseEinstein

open Filter MeasureTheory Set Function
open OAI.HardSphere
open scoped ENNReal

open private sum_ite_subtype from BoseEinstein.CanonicalTerminalDistinctCycleKernels

noncomputable section

private theorem sum_rootedCycleLength_split {N : ℕ} (p : ℕ)
    (F : Fin N × Equiv.Perm (Fin N) → ℝ≥0∞) :
    (∑ j, F j) =
      (∑ n ∈ Finset.range (min p N),
        ∑ j : {j : Fin N × Equiv.Perm (Fin N) // rootedCycleLength j.2 j.1 = n + 1}, F j.val) +
      (∑ j : {j : Fin N × Equiv.Perm (Fin N) // p < rootedCycleLength j.2 j.1}, F j.val) := by
  classical
  simp_rw [← sum_ite_subtype]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let n := rootedCycleLength j.2 j.1
  have hPos : 0 < n := rootedCycleLength_pos j.2 j.1
  have hLen : n ≤ N := by
    dsimp only [n]
    rw [rootedCycleLength_eq_card_sameCycle]
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  by_cases hp : p < n
  · rw [ite_eq_left hp]
    have hZero : (∑ k ∈ Finset.range (min p N), if rootedCycleLength j.2 j.1 = k + 1 then F j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hLe := (Finset.mem_range.mp hk).trans_le (min_le_left p N)
      exact ite_eq_right (by omega)
    rw [hZero, zero_add]
  · rw [ite_eq_right hp, add_zero]
    have hn : n - 1 ∈ Finset.range (min p N) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem (n - 1) hn]
    · exact (ite_eq_left (by omega)).symm
    · intro k hk hneq
      exact ite_eq_right (by omega)

private theorem shortRootedCycleLength_sum_eq_zero_of_le {N p : ℕ} (hp : N ≤ p)
    (F : Fin N × Equiv.Perm (Fin N) → ℝ≥0∞) :
    (∑ j : {j : Fin N × Equiv.Perm (Fin N) // p < rootedCycleLength j.2 j.1}, F j.val) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  have hLen : rootedCycleLength j.val.2 j.val.1 ≤ N := by
    rw [rootedCycleLength_eq_card_sameCycle]
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  exact ((j.property.trans_le hLen).not_ge hp).elim

set_option maxHeartbeats 2200000 in
/-- At the many-period cutoff, the normalized tilted cut density is
bounded by the short return series and the convolution of the exact
remaining bath density, with the corresponding sector weight. -/
theorem lintegral_wholePeriod_sectorSmoothing (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T)
    (j : Fin (b.particles + 1)) (k : ℕ) (hk : 0 < k)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (μ : ℝ) (c : ℝ≥0∞)
    (hHeat : ∀ {s : ℝ}, 0 < s → s ≤ (2 * k : ℕ) * T.val⁻¹ → ∀ x y,
      wholePeriodOneParticleFieldKernel b.side s w (x, y) ≤ c * freeTorusHeatKernel b.side s x y)
    {f : Torus b.side → ℝ≥0∞} (hf : Measurable f) :
    let B (m : ℕ) := b.withParticles m
    let P := 2 * k
    let l := (k : ℝ) * T.val⁻¹
    let q (m : Fin (b.particles + 1)) := ENNReal.ofReal (staticFieldSectorWeight b v T w (-1) μ m)
    let n (m : ℕ) := canonicalStaticFieldCutOneBodyDensity (B m) v T w (-1)
    let m : Fin (b.particles + 1) := ⟨j.val - P, (Nat.sub_le _ _).trans_lt j.isLt⟩
    (∫⁻ x, f x * (q j * n j x)) ≤
      (c * c * wholePeriodShortReturnCost b.side T μ P) * (∫⁻ x, f x) +
      if P < j.val then
        (ENNReal.ofReal (Real.exp (μ * (P : ℝ) / T.val)) * q m) *
          (∫⁻ x, f x * (c * c * ∫⁻ y, freeTorusHeatKernel b.side l x y * n m y))
      else 0 := by
  classical
  intro B P l q n m
  let t := T.val⁻¹ / 2
  let Z (m : ℕ) := canonicalStaticFieldLoopMeasure (B m) v T w (-1) univ
  let F (p : Fin j.val × Equiv.Perm (Fin j.val)) := wholePeriodClosedFieldBranch (B j) v t w p.1 p.2 f
  let S (a : ℕ) :=
    ∑ p : {p : Fin j.val × Equiv.Perm (Fin j.val) // rootedCycleLength p.2 p.1 = a + 1}, F p.val
  let L :=
    ∑ p : {p : Fin j.val × Equiv.Perm (Fin j.val) // P < rootedCycleLength p.2 p.1}, F p.val
  let Q := q j * (Z j)⁻¹ * (j.val.factorial : ℝ≥0∞)⁻¹
  let Bath (a : ℕ) : Fin (b.particles + 1) := ⟨j.val - a, (Nat.sub_le _ _).trans_lt j.isLt⟩
  have hBpos (a : ℕ) (ha : a ≤ b.particles) : 0 < interactionPartitionFunction (B a) v T :=
    wholePeriod_partition_pos_withParticles_le b v T hZ ha
  have hJpos := hBpos j (Nat.le_of_lt_succ j.isLt)
  have hMpos := hBpos m (Nat.le_of_lt_succ m.isLt)
  have hZero : (∫⁻ x, f x * (q j * n j x)) = (∑ a ∈ Finset.range (min P j.val), Q * S a) + Q * L := by
    have hMeas : Measurable (fun x ↦ f x * n j x) := hf.mul
      (Finset.measurable_fun_sum _ fun root _ ↦
        ((measurable_canonicalStaticFieldCutConfigurationDensity (B j) v T hw (-1)).comp
          (splitRootConfiguration (B j) root).symm.measurable).lintegral_prod_right')
    calc
      _ = q j * ∫⁻ x, f x * n j x := by
        rw [← lintegral_const_mul (q j) hMeas]
        exact lintegral_congr fun _ ↦ by ac_rfl
      _ = Q * (∑ p, F p) := by
        rw [lintegral_wholePeriodCutDensity_eq_closedBranches (B j) v T hw hf]
        dsimp only [Q, Z, F, t]
        ac_rfl
      _ = _ := by
        rw [sum_rootedCycleLength_split P, mul_add, Finset.mul_sum]
  rw [hZero]
  have hShort : (∑ a ∈ Finset.range (min P j.val), Q * S a) ≤
      (c * c * wholePeriodShortReturnCost b.side T μ P) * (∫⁻ x, f x) := by
    let R (a : ℕ) := ENNReal.ofReal (Real.exp (μ * (a + 1 : ℕ) / T.val)) *
      freeTorusHeatKernel b.side ((a + 1 : ℕ) * T.val⁻¹) 0 0
    calc
      _ ≤ ∑ a ∈ Finset.range (min P j.val), ((c * c) * R a) * ∫⁻ x, f x := by
        apply Finset.sum_le_sum
        intro a ha
        have ha' := Finset.mem_range.mp ha
        have haJ : a + 1 ≤ j.val := ha'.trans_le (min_le_right _ _)
        have haP : a + 1 ≤ P := ha'.trans_le (min_le_left _ _)
        let h := Bath (a + 1)
        have hPos := hBpos h (Nat.le_of_lt_succ h.isLt)
        have hRaw := wholePeriod_shortFieldBranches_length_le (B j) v T a haJ hw hC hf c (fun hs hsa ↦
          hHeat hs (hsa.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast haP) (inv_nonneg.mpr T.property.le))))
        have hBound := mul_le_mul' (le_rfl (a := q j * (Z j)⁻¹)) hRaw
        change (q j * (Z j)⁻¹) * ((j.val.factorial : ℝ≥0∞)⁻¹ * S a) ≤
          (q j * (Z j)⁻¹) * (Z h * ((c * c * freeTorusHeatKernel b.side ((a + 1 : ℕ) * T.val⁻¹) 0 0) *
            ∫⁻ x, f x)) at hBound
        let U := (c * c * freeTorusHeatKernel b.side ((a + 1 : ℕ) * T.val⁻¹) 0 0) * ∫⁻ x, f x
        change (q j * (Z j)⁻¹) * ((j.val.factorial : ℝ≥0∞)⁻¹ * S a) ≤
          (q j * (Z j)⁻¹) * (Z h * U) at hBound
        have hReorder : (q j * (Z j)⁻¹) * (Z h * U) = (q j * ((Z j)⁻¹ * Z h)) * U := by ac_rfl
        rw [hReorder, staticFieldSectorWeight_mul_wholePeriodBathMassRatio_eq b v T hw hC μ j h hZ hJpos hPos] at hBound
        have hDiff : (j.val : ℝ) - h.val = (a + 1 : ℕ) := by
          dsimp only [h, Bath]
          rw [Nat.cast_sub haJ]
          ring
        rw [hDiff] at hBound
        have hWeight : q h ≤ 1 := by
          exact ENNReal.ofReal_le_one.mpr (staticFieldSectorWeight_nonneg_le_one b v T hw hC (-1) μ h hZ).2
        calc
          Q * S a = (q j * (Z j)⁻¹) * ((j.val.factorial : ℝ≥0∞)⁻¹ * S a) := by dsimp only [Q]; ac_rfl
          _ ≤ (ENNReal.ofReal (Real.exp (μ * (a + 1 : ℕ) / T.val)) * q h) * U := hBound
          _ ≤ (ENNReal.ofReal (Real.exp (μ * (a + 1 : ℕ) / T.val)) * 1) * U :=
            mul_le_mul' (mul_le_mul' le_rfl hWeight) le_rfl
          _ = _ := by dsimp only [R, U]; simp only [mul_one]; ac_rfl
      _ ≤ ∑ a ∈ Finset.range P, ((c * c) * R a) * ∫⁻ x, f x :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (min_le_left _ _))
      _ = _ := by simp only [wholePeriodShortReturnCost, Finset.mul_sum, Finset.sum_mul, R]
  apply add_le_add hShort
  split_ifs with hLong
  · let a := P - 1
    have hP : 0 < P := by dsimp only [P]; omega
    have ha : a + 1 = P := by dsimp only [a]; omega
    have hEq : m.val + (a + 1) = (B j).particles := by dsimp only [B, m]; rw [ha]; omega
    let mark : Fin (a + 1) := ⟨k, by rw [ha]; dsimp only [P]; omega⟩
    have hMark : mark ≠ 0 := fun h ↦ hk.ne' (congrArg Fin.val h)
    have hMid : mark.val = a + 1 - mark.val := by dsimp only [mark]; rw [ha]; dsimp only [P]; omega
    have hK : ∀ x y, wholePeriodOneParticleFieldKernel b.side l w (x, y) ≤ c * freeTorusHeatKernel b.side l x y :=
      hHeat (mul_pos (Nat.cast_pos.mpr hk) (inv_pos.mpr T.property))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ P by dsimp only [P]; omega))
          (inv_nonneg.mpr T.property.le))
    have hRaw := wholePeriod_longFieldBranches_normalized_le_smoothedDensity (B j) v T hEq mark
      hMark hMid hw hC hf c hK
    have hZmass := wholePeriod_staticFieldLoopMass_pos_lt_top (B m) v T hw hC hMpos
    have hMassCancel : Z m * (Z m)⁻¹ = 1 := ENNReal.mul_inv_cancel hZmass.1.ne' hZmass.2.ne
    have hWeight := mul_le_mul' (le_rfl (a := q j * ((Z j)⁻¹ * Z m))) hRaw
    change (q j * ((Z j)⁻¹ * Z m)) *
        ((Z m)⁻¹ * ((j.val.factorial : ℝ≥0∞)⁻¹ *
          ∑ p : {p : Fin j.val × Equiv.Perm (Fin j.val) // a + 1 < rootedCycleLength p.2 p.1}, F p.val)) ≤ _ at hWeight
    have hL : (∑ p : {p : Fin j.val × Equiv.Perm (Fin j.val) // a + 1 < rootedCycleLength p.2 p.1},
        F p.val) = L := by dsimp only [L]; rw [ha]
    have hCollapse (z : ℝ≥0∞) :
        (q j * ((Z j)⁻¹ * Z m)) * ((Z m)⁻¹ * ((j.val.factorial : ℝ≥0∞)⁻¹ * z)) = Q * z := by
      calc
        _ = (Z m * (Z m)⁻¹) * (Q * z) := by dsimp only [Q]; ac_rfl
        _ = _ := by rw [hMassCancel, one_mul]
    rw [hL, hCollapse] at hWeight
    have hRatio := staticFieldSectorWeight_mul_wholePeriodBathMassRatio_eq b v T hw hC μ j m hZ hJpos hMpos
    have hDiff : (j.val : ℝ) - m.val = (P : ℝ) := by
      dsimp only [m]
      rw [Nat.cast_sub hLong.le]
      ring
    change q j * ((Z j)⁻¹ * Z m) =
      ENNReal.ofReal (Real.exp (μ * ((j.val : ℝ) - m.val) / T.val)) * q m at hRatio
    rw [hDiff] at hRatio
    rw [hRatio] at hWeight
    exact hWeight
  · have hL : L = 0 := shortRootedCycleLength_sum_eq_zero_of_le (not_lt.mp hLong) F
    rw [hL, mul_zero]

end
end BoseEinstein
