import BoseEinstein.LongProbeIdealCycleCount
import BoseEinstein.LongProbeHeatTraceBridge
import BoseEinstein.LongProbeGrandCycleGenerating

/-! The physical free sectors and finiteness of the ideal massive grand partition. -/

namespace BoseEinstein

open Classical MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal NNReal
open private freePermutationLoopMeasure_empty_univ from BoseEinstein.CanonicalShortProbeFreeCycleFactorization
open private freeLoopMass_rootedCycleCombine sum_rootedCycle_at_length_eq_bathFunctional
  from BoseEinstein.LongProbeIdealCycleCount

noncomputable section

/-- Factorial-normalized free path mass at fixed particle number. -/
def longProbe_freeSectorPartition (b : Box) (T : Temperature) (N : ℕ) : ℝ≥0∞ :=
  (N.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
    freePermutationLoopMeasure (b.withParticles N) (T.val⁻¹ / 2) σ univ

/-- The full free heat trace of one cycle of length `k`. -/
def longProbe_freeCycleTrace (b : Box) (T : Temperature) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal b.volume * freeTorusHeatKernel b.side (k * T.val⁻¹) 0 0

@[simp] theorem longProbe_freeSectorPartition_zero (b : Box) (T : Temperature) :
    longProbe_freeSectorPartition b T 0 = 1 := by
  have h (σ : Equiv.Perm (Fin 0)) : freePermutationLoopMeasure (b.withParticles 0) (T.val⁻¹ / 2) σ univ = 1 :=
    freePermutationLoopMeasure_empty_univ b.side (T.val⁻¹ / 2) σ
  simp only [longProbe_freeSectorPartition, h, Nat.factorial_zero, Nat.cast_one, inv_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]

set_option maxHeartbeats 850000 in
/-- Removing the cycle through a fixed vertex gives the free-sector recursion. -/
theorem longProbe_freeSectorPartition_succ (b : Box) (T : Temperature) (N : ℕ) :
    ((N + 1 : ℕ) : ℝ≥0∞) * longProbe_freeSectorPartition b T (N + 1) =
      ∑ i : Fin (N + 1), longProbe_freeCycleTrace b T (i.val + 1) * longProbe_freeSectorPartition b T (N - i.val) := by
  let B := b.withParticles (N + 1)
  let t := T.val⁻¹ / 2
  let root : Fin (N + 1) := 0
  let F (σ : Equiv.Perm (Fin (N + 1))) := freePermutationLoopMeasure B t σ univ
  let Z := longProbe_freeSectorPartition b T
  let H := longProbe_freeCycleTrace b T
  have hsum (i : Fin (N + 1)) :
      (∑ σ : {σ : Equiv.Perm (Fin (N + 1)) // rootedCycleLength σ root = i.val + 1}, F σ.val) =
        (N.factorial : ℝ≥0∞) * (H (i.val + 1) * Z (N - i.val)) := by
    let W (τ : Equiv.Perm (Fin ((N + 1) - (i.val + 1)))) :=
      freePermutationLoopMeasure (B.withParticles ((N + 1) - (i.val + 1))) t τ univ
    have hroot := sum_rootedCycle_at_length_eq_bathFunctional root i.val F (fun τ ↦ W τ * H (i.val + 1))
      (fun l π ↦ freeLoopMass_rootedCycleCombine B T l π)
    rw [← Finset.sum_mul] at hroot
    have hm : (N + 1) - (i.val + 1) = N - i.val := Nat.succ_sub_succ_eq_sub ..
    have hfac : (N.descFactorial i.val : ℝ≥0∞) * ((N - i.val).factorial : ℝ≥0∞) = (N.factorial : ℝ≥0∞) := by
      exact_mod_cast (Nat.mul_comm _ _).trans (Nat.factorial_mul_descFactorial (Nat.le_of_lt_succ i.isLt))
    have hmass : (∑ τ, W τ) = ((N - i.val).factorial : ℝ≥0∞) * Z (N - i.val) := by
      change (∑ τ : Equiv.Perm (Fin ((N + 1) - (i.val + 1))),
        freePermutationLoopMeasure (b.withParticles ((N + 1) - (i.val + 1))) t τ univ) = _
      rw [hm]
      unfold Z longProbe_freeSectorPartition
      rw [← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]
    rw [Nat.add_sub_cancel, hmass] at hroot
    rw [hroot, ← hfac]
    ac_rfl
  have hF : (∑ σ, F σ) = (N.factorial : ℝ≥0∞) * ∑ i : Fin (N + 1), H (i.val + 1) * Z (N - i.val) := by
    rw [sum_rootedPermutations_by_length root F, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hsum i
  have hfac : ((N + 1).factorial : ℝ≥0∞) = ((N + 1 : ℕ) : ℝ≥0∞) * (N.factorial : ℝ≥0∞) := by
    exact_mod_cast Nat.factorial_succ N
  change ((N + 1 : ℕ) : ℝ≥0∞) * (((N + 1).factorial : ℝ≥0∞)⁻¹ * ∑ σ, F σ) = _
  calc
    _ = (((N + 1 : ℕ) : ℝ≥0∞) * (N.factorial : ℝ≥0∞) * ((N + 1).factorial : ℝ≥0∞)⁻¹) *
        (∑ i : Fin (N + 1), H (i.val + 1) * Z (N - i.val)) := by rw [hF]; ac_rfl
    _ = _ := by rw [← hfac, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]

/-- The normalization of the ideal count marginal is the massive sum of
the free sector partitions, independent of the observed cycle length. -/
theorem longProbe_idealMassivePartition_eq_sectorSum (b : Box) (T : Temperature) (mass : ℝ) (k : ℕ) :
    longProbe_idealMassivePartition b T mass k =
      ∑' j : ℕ, ENNReal.ofReal (Real.exp (-mass * j)) * longProbe_freeSectorPartition b T j := by
  rw [longProbe_idealMassivePartition, longProbe_idealMassiveCycleCountMass,
    Measure.sum_apply _ MeasurableSet.univ]
  apply tsum_congr
  intro j
  simp [longProbe_freeSectorPartition, Measure.smul_apply, Measure.finsetSum_apply, mul_assoc]

/-- The heat trace is bounded over every positive integer multiple of the
inverse temperature. -/
theorem exists_longProbe_freeCycleTrace_bound (b : Box) (T : Temperature) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n : ℕ, longProbe_freeCycleTrace b T (n + 1) ≤ C := by
  let β := 4 * Real.pi * T.val⁻¹
  have hβ : 0 < β := mul_pos (by positivity) (inv_pos.mpr T.property)
  let A := β ^ (-(3 / 2 : ℝ)) + 52 / b.side.val ^ 3
  refine ⟨ENNReal.ofReal b.volume * ENNReal.ofReal A,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ?_⟩
  intro n
  apply mul_le_mul' le_rfl
  let t := (n + 1 : ℕ) * β
  have ht : 0 < t := mul_pos (by positivity) hβ
  have hβt : β ≤ t := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (n + 1 : ℕ) by exact_mod_cast Nat.succ_pos n) hβ.le
  have htime : t / (4 * Real.pi) = (n + 1 : ℕ) * T.val⁻¹ := by
    dsimp only [t, β]
    field_simp [Real.pi_ne_zero]
  have hK := freeTorusHeatKernel_ne_top b.side (mul_pos (by positivity : 0 < ((n + 1 : ℕ) : ℝ))
    (inv_pos.mpr T.property)) 0 0
  change freeTorusHeatKernel b.side ((n + 1 : ℕ) * T.val⁻¹) 0 0 ≤ _
  rw [← ENNReal.ofReal_toReal hK, ← htime, freeTorusHeatKernel_zero_eq_rescaledHeatTraceDensity b.side ht]
  apply ENNReal.ofReal_le_ofReal
  have hTrace := rescaledHeatTraceDensity_sub_le_inv_volume b.side ht
  have hPow := Real.rpow_le_rpow_of_nonpos hβ hβt (by norm_num : (-(3 / 2) : ℝ) ≤ 0)
  dsimp only [A]
  linarith only [hTrace, hPow]

theorem longProbe_freeSectorPartition_ne_top (b : Box) (T : Temperature) (N : ℕ) :
    longProbe_freeSectorPartition b T N ≠ ∞ := by
  obtain ⟨C, hC, htrace⟩ := exists_longProbe_freeCycleTrace_bound b T
  induction N using Nat.strong_induction_on with
  | h N ih =>
    cases N with
    | zero => simp
    | succ N =>
      have hrec := longProbe_freeSectorPartition_succ b T N
      intro htop
      rw [htop, ENNReal.mul_top (by positivity)] at hrec
      refine (ENNReal.sum_ne_top.mpr fun i _ ↦ ENNReal.mul_ne_top ?_ ?_) hrec.symm
      · exact ne_top_of_le_ne_top hC (htrace i.val)
      · exact ih _ (by omega)

/-- For every base `R > 1`, the free canonical partitions grow at most
as fast as a constant times `R ^ N`. -/
theorem exists_longProbe_freeSectorPartition_le_pow (b : Box) (T : Temperature) {R : ℝ} (hR : 1 < R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, (longProbe_freeSectorPartition b T N).toReal ≤ A * R ^ N := by
  let Z (N : ℕ) := (longProbe_freeSectorPartition b T N).toReal
  have hZ₀ (N : ℕ) : 0 ≤ Z N := ENNReal.toReal_nonneg
  have hR₀ : 0 < R := zero_lt_one.trans hR
  have hR₁ : 1 ≤ R := hR.le
  obtain ⟨C, hC, htrace⟩ := exists_longProbe_freeCycleTrace_bound b T
  let B := C.toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  obtain ⟨M, hM⟩ := exists_nat_gt (B / (R - 1))
  let A := 1 + ∑ j ∈ Finset.range M, Z j
  have hA : 0 ≤ A := add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ hZ₀ i)
  have hrec (n : ℕ) : (n + 1 : ℝ) * Z (n + 1) ≤ B * ∑ i : Fin (n + 1), Z (n - i.val) := by
    have h := longProbe_freeSectorPartition_succ b T n
    apply_fun ENNReal.toReal at h
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one] at h
    rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top (ne_top_of_le_ne_top hC (htrace i.val))
      (longProbe_freeSectorPartition_ne_top b T _))] at h
    rw [h, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [ENNReal.toReal_mul]
      exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hC (htrace i.val)) (hZ₀ _)
  refine ⟨A, hA, fun N ↦ ?_⟩
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hNM : N < M
    · have hZsum : Z N ≤ ∑ j ∈ Finset.range M, Z j :=
        Finset.single_le_sum (fun j _ ↦ hZ₀ j) (Finset.mem_range.mpr hNM)
      have hpow : 1 ≤ R ^ N := one_le_pow₀ hR₁
      exact (hZsum.trans (le_add_of_nonneg_left zero_le_one)).trans
        (le_mul_of_one_le_right hA hpow)
    · cases N with
      | zero =>
        have hM₀ : (0 : ℝ) ≤ B / (R - 1) := div_nonneg hB (sub_nonneg.mpr hR.le)
        have h : 0 < M := Nat.cast_pos.mp (hM₀.trans_lt hM)
        omega
      | succ n =>
        have hn : B / (R - 1) ≤ (n + 1 : ℝ) := hM.le.trans (by exact_mod_cast Nat.le_of_not_gt hNM)
        have hgeom : (∑ i : Fin (n + 1), R ^ (n - i.val)) ≤ R ^ (n + 1) / (R - 1) := by
          rw [Fin.sum_univ_eq_sum_range (fun j ↦ R ^ (n - j))]
          simpa only [Nat.add_sub_cancel] using calc
            (∑ j ∈ Finset.range (n + 1), R ^ (n + 1 - 1 - j)) = ∑ j ∈ Finset.range (n + 1), R ^ j :=
              Finset.sum_range_reflect (fun j ↦ R ^ j) (n + 1)
            _ = (R ^ (n + 1) - 1) / (R - 1) := geom_sum_eq (ne_of_gt hR) _
            _ ≤ R ^ (n + 1) / (R - 1) :=
              div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_nonneg.mpr hR.le)
        apply le_of_mul_le_mul_left _ (show 0 < (n + 1 : ℝ) by positivity)
        calc
          _ ≤ B * ∑ i : Fin (n + 1), Z (n - i.val) := hrec n
          _ ≤ B * ∑ i : Fin (n + 1), A * R ^ (n - i.val) := by
            apply mul_le_mul_of_nonneg_left _ hB
            exact Finset.sum_le_sum fun i _ ↦ ih _ (by omega)
          _ ≤ B * (A * (R ^ (n + 1) / (R - 1))) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom hA) hB
          _ = (B / (R - 1)) * (A * R ^ (n + 1)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hn (mul_nonneg hA (pow_nonneg hR₀.le _))

/-- Positive mass makes the grand-canonical sum of the physical free
closed path masses finite. -/
theorem longProbe_idealMassivePartition_ne_top (b : Box) (T : Temperature) {mass : ℝ}
    (hmass : 0 < mass) (k : ℕ) : longProbe_idealMassivePartition b T mass k ≠ ∞ := by
  let R := Real.exp (mass / 2)
  let z := Real.exp (-mass)
  have hR : 1 < R := Real.one_lt_exp_iff.mpr (by positivity)
  obtain ⟨A, hA, hbound⟩ := exists_longProbe_freeSectorPartition_le_pow b T hR
  have hzR : z * R = Real.exp (-mass / 2) := by rw [← Real.exp_add]; congr 1; ring
  have hzR₀ : 0 ≤ z * R := by rw [hzR]; positivity
  have hzR₁ : z * R < 1 := by rw [hzR]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hsum := (hasSum_geometric_of_lt_one hzR₀ hzR₁).summable.mul_left A
  have hfin : (∑' j : ℕ, ENNReal.ofReal (A * (z * R) ^ j)) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg hA (pow_nonneg hzR₀ j)) hsum]
    exact ENNReal.ofReal_ne_top
  rw [longProbe_idealMassivePartition_eq_sectorSum]
  apply ne_top_of_le_ne_top hfin
  apply ENNReal.tsum_le_tsum
  intro j
  rw [← ENNReal.ofReal_toReal (longProbe_freeSectorPartition_ne_top b T j), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hzpow : Real.exp (-mass * j) = z ^ j := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hzpow, mul_pow, ← mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hbound j) (pow_nonneg (Real.exp_nonneg _) _)

/-- For positive mass the ideal cycle count law is Poisson without a
separate hypothesis on normalization. -/
theorem longProbe_idealMassiveCycleCountLaw_eq_poisson_of_mass_pos (b : Box) (T : Temperature)
    {mass : ℝ} (hmass : 0 < mass) (n : ℕ) :
    longProbe_idealMassiveCycleCountLaw b T mass (n + 1) = ProbabilityTheory.poissonMeasure
      (Real.toNNReal (longProbe_freeCycleCoefficient b T (n + 1) * Real.exp (-(mass * (n + 1 : ℕ))))) :=
  longProbe_idealMassiveCycleCountLaw_eq_poisson b T mass n
    (zero_lt_one.trans_le (one_le_longProbe_idealMassivePartition b T mass (n + 1))).ne'
    (longProbe_idealMassivePartition_ne_top b T hmass (n + 1))

set_option maxHeartbeats 1300000 in
/-- The logarithm of the ideal massive path normalization equals the
spectral ideal log partition in the physical temperature convention. -/
theorem log_longProbe_idealMassivePartition_eq (b : Box) (T : Temperature) {mass : ℝ}
    (hmass : 0 < mass) (k : ℕ) :
    Real.log (longProbe_idealMassivePartition b T mass k).toReal =
      massiveIdealLogPartition b.side (4 * Real.pi / T.val) (mass / (4 * Real.pi / T.val)) := by
  let A (n : ℕ) := (longProbe_freeSectorPartition b T n).toReal
  let C (n : ℕ) := (longProbe_freeCycleTrace b T (n + 1)).toReal
  let z := Real.exp (-mass)
  let r := Real.exp (-mass / 2)
  let R := Real.exp (mass / 4)
  let q := R * r
  have hr : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hR : 1 < R := Real.one_lt_exp_iff.mpr (by positivity)
  have hz : z ∈ Ioo (-r) r := ⟨(neg_lt_zero.mpr hr).trans (Real.exp_pos _), Real.exp_lt_exp.mpr (by linarith)⟩
  have hq : q = Real.exp (-mass / 4) := by dsimp only [q, R, r]; rw [← Real.exp_add]; congr 1; ring
  have hq₀ : 0 ≤ q := by rw [hq]; positivity
  have hq₁ : q < 1 := by rw [hq]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hA₀ : A 0 = 1 := by simp [A]
  have hApos (n : ℕ) : 0 ≤ A n := ENNReal.toReal_nonneg
  have hCpos (n : ℕ) : 0 ≤ C n := ENNReal.toReal_nonneg
  obtain ⟨a, ha₀, ha⟩ := exists_longProbe_freeSectorPartition_le_pow b T hR
  obtain ⟨c, hc, htrace⟩ := exists_longProbe_freeCycleTrace_bound b T
  have hA : Summable (fun n : ℕ ↦ |A n| * r ^ n) := by
    refine ((hasSum_geometric_of_lt_one hq₀ hq₁).summable.mul_left a).of_nonneg_of_le (fun n ↦ by positivity) ?_
    intro n
    rw [abs_of_nonneg (hApos n), show q ^ n = R ^ n * r ^ n from mul_pow R r n, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha n) (pow_nonneg hr.le n)
  have hAD : Summable (fun n : ℕ ↦ (n : ℝ) * |A n| * r ^ (n - 1)) := by
    have hs := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (show ‖q‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hq₀])).mul_left (a / r)
    refine hs.of_nonneg_of_le (fun n ↦ by positivity) ?_
    intro n
    rw [abs_of_nonneg (hApos n)]
    calc
      _ ≤ (n : ℝ) * (a * R ^ n) * r ^ (n - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha n) (Nat.cast_nonneg _)) (pow_nonneg hr.le _)
      _ = (a / r) * ((n : ℝ) ^ 1 * q ^ n) := by
        cases n with
        | zero => simp
        | succ n =>
          rw [pow_one, show q ^ (n + 1) = R ^ (n + 1) * r ^ (n + 1) from mul_pow R r _,
            pow_succ r n, Nat.add_sub_cancel]
          field_simp [hr.ne']
  have hC : Summable (fun n : ℕ ↦ |C n| * r ^ n) := by
    refine ((hasSum_geometric_of_lt_one hr.le hr₁).summable.mul_left c.toReal).of_nonneg_of_le
      (fun n ↦ by positivity) ?_
    intro n
    rw [abs_of_nonneg (hCpos n)]
    exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hc (htrace n)) (pow_nonneg hr.le _)
  have hrec (n : ℕ) : ((n : ℝ) + 1) * A (n + 1) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, C p.1 * A p.2 := by
    have h := congrArg ENNReal.toReal (longProbe_freeSectorPartition_succ b T n)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one,
      ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top (ne_top_of_le_ne_top hc (htrace i.val))
        (longProbe_freeSectorPartition_ne_top b T _))] at h
    simp_rw [ENNReal.toReal_mul] at h
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ C i * A j),
      ← Fin.sum_univ_eq_sum_range (fun j ↦ C j * A (n - j))]
    exact h
  have hgen := grandCycleGenerating_eq_exp_of_renewal A C hr hz hA₀ hA hAD hC hrec
  have hzpow (j : ℕ) : z ^ j = Real.exp (-mass * j) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hgrand : (longProbe_idealMassivePartition b T mass k).toReal = ∑' j : ℕ, A j * z ^ j := by
    rw [longProbe_idealMassivePartition_eq_sectorSum, ENNReal.tsum_toReal_eq
      (fun j ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (longProbe_freeSectorPartition_ne_top b T j))]
    apply tsum_congr
    intro j
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), hzpow, mul_comm]
  rw [hgrand, hgen, Real.log_exp]
  let β := 4 * Real.pi / T.val
  have hβ : 0 < β := div_pos (by positivity) T.property
  have hpressure := massiveIdealLogPartition_div_volume_eq_physicalCycleSeries b.side hβ hmass
  have hV : b.side.val ^ 3 ≠ 0 := pow_ne_zero _ b.side.property.ne'
  calc
    _ = b.side.val ^ 3 * (∑' j : ℕ, Real.exp (-(mass * ((j : ℝ) + 1))) / ((j : ℝ) + 1) *
        (freeTorusHeatKernel b.side ((((j : ℝ) + 1) * β) / (4 * Real.pi)) 0 0).toReal) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro j
      have ht : (((j : ℝ) + 1) * β) / (4 * Real.pi) = (j + 1 : ℕ) * T.val⁻¹ := by
        dsimp only [β]
        push_cast
        field_simp [Real.pi_ne_zero, T.property.ne']
      rw [hzpow, ht]
      unfold C longProbe_freeCycleTrace
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal b.volume_pos.le, Nat.cast_add, Nat.cast_one, neg_mul]
      change (b.side.val ^ 3 * _) / _ * _ = _
      ring
    _ = _ := by rw [← hpressure, mul_div_cancel₀ _ hV]

end
end BoseEinstein
