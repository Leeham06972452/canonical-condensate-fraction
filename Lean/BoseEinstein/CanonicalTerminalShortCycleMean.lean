import BoseEinstein.CanonicalTerminalCountMean
import BoseEinstein.PhysicalCycleInsertion

/-! # The local first moment of physical short cycles -/

namespace BoseEinstein

open Classical MeasureTheory Set
open scoped ENNReal Nat

noncomputable section

/-- The canonical probability of a permutation event is the normalized sum
of the corresponding fixed-permutation loop masses. -/
theorem canonicalLoopMeasure_closingPermutation (b : Box) (v : Interaction) (T : Temperature)
    (C : Set (Equiv.Perm (Fin b.particles))) :
    canonicalLoopMeasure b v T (Prod.fst ⁻¹' C) =
      (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
        (b.particles.factorial : ℝ≥0∞)⁻¹ *
          ∑ σ ∈ Finset.univ.filter (fun σ ↦ σ ∈ C),
            fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ univ := by
  simp only [canonicalLoopMeasure, permutationLoopMeasure, Measure.smul_apply, Measure.finsetSum_apply,
    smul_eq_mul, ← mul_assoc, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
    ENNReal.ofReal_natCast, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  have hM : Measurable (fun p : LoopPathSample b ↦ (σ, p)) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply hM (measurable_fst MeasurableSet.of_discrete)]
  by_cases h : σ ∈ C
  · have hPre : (fun p : LoopPathSample b ↦ (σ, p)) ⁻¹' (Prod.fst ⁻¹' C) = univ := by ext p; simp [h]
    rw [hPre, ite_eq_left h]
  · have hPre : (fun p : LoopPathSample b ↦ (σ, p)) ⁻¹' (Prod.fst ⁻¹' C) = ∅ := by ext p; simp [h]
    rw [hPre, measure_empty, ite_eq_right h]

theorem rootedCycleLength_eq_card_sameCycle {N : ℕ} (σ : Equiv.Perm (Fin N)) (root : Fin N) :
    rootedCycleLength σ root = (Finset.univ.filter (σ.SameCycle root)).card := by
  have hSet : (rootedCycleWord σ root).toFinset = Finset.univ.filter (σ.SameCycle root) := by
    ext j
    simp [mem_rootedCycleWord_iff]
  rw [← hSet, List.toFinset_card_of_nodup (rootedCycleWord_nodup σ root)]

/-- Cycle inclusion at one length in the canonical loop law. The factorial
of the rooted tail cancels all but the particle-number factor. -/
theorem canonicalLoopMeasure_rootedCycleLength_ge
    (b : Box) (v : Interaction) (T : Temperature) (root : Fin b.particles)
    (n : ℕ) (hn : n + 1 ≤ b.particles)
    (hZ : 0 < interactionPartitionFunction b v T)
    (hBath : 0 < interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T)
    {q : ℝ} (hq : 0 ≤ q)
    (hAccept : ENNReal.ofReal q ≤ cycleInsertionAcceptance b v T (b.particles - (n + 1)) (Nat.succ_pos n)) :
    (euclideanCycleReturnWeight b T (n + 1) *
      interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T * q) /
      ((b.particles : ℝ) * interactionPartitionFunction b v T) ≤
      (canonicalLoopMeasure b v T).real (Prod.fst ⁻¹' {σ | rootedCycleLength σ root = n + 1}) := by
  let N := b.particles
  let t := T.val⁻¹ / 2
  let k := n + 1
  let bath := b.withParticles (N - k)
  let Z := interactionPartitionFunction b v T
  let Zbath := interactionPartitionFunction bath v T
  let d := euclideanCycleReturnWeight b T k
  let H : Set (Equiv.Perm (Fin N)) := {σ | rootedCycleLength σ root = k}
  let μ := canonicalLoopMeasure b v T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hd : 0 ≤ d := mul_nonneg b.volume_pos.le (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _)
  have hN : 0 < N := Nat.zero_lt_of_lt root.isLt
  have hWeight := zeroWindingCycleLaw_le_freePermutationLoopMeasure b ht (Nat.succ_pos n)
  have hL := cycleInsertion_at_length b v T root n hn hBath (ENNReal.ofReal d)
    (zeroWindingCycleLaw b t (Nat.succ_pos n)) hWeight
    (measurableSet_separatedBathAndCycle b v t (N - k) k)
    (fun σ e _ τ hBath hCycle p hp ↦
      (mem_separatedBathAndCycle_iff_separatedLoopInsertion b v t e σ τ hBath hCycle p.1 p.2).mp hp)
  change (N.pred.factorial : ℝ≥0∞) * (ENNReal.ofReal d * ENNReal.ofReal Zbath *
      cycleInsertionAcceptance b v T (N - k) (Nat.succ_pos n)) ≤
    ∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ root = k},
      fixedPermutationLoopMeasure b v t σ.val univ at hL
  have hL' : (N.pred.factorial : ℝ≥0∞) * (ENNReal.ofReal d * ENNReal.ofReal Zbath * ENNReal.ofReal q) ≤ _ :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAccept zero_le) zero_le).trans hL
  have hMass : μ (Prod.fst ⁻¹' H) = (ENNReal.ofReal Z)⁻¹ * (N.factorial : ℝ≥0∞)⁻¹ *
      ∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ root = k},
        fixedPermutationLoopMeasure b v t σ.val univ := by
    rw [canonicalLoopMeasure_closingPermutation]
    congr 1
    apply Finset.sum_subtype
    intro σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hFact : (N.factorial : ℝ≥0∞) = (N : ℝ≥0∞) * (N.pred.factorial : ℝ≥0∞) := by
    have hN' : N.pred + 1 = N := Nat.succ_pred_eq_of_pos hN
    exact_mod_cast show N.factorial = N * N.pred.factorial from
      hN' ▸ Nat.factorial_succ N.pred
  have hFact₀ : (N.pred.factorial : ℝ≥0∞) ≠ 0 := by positivity
  have hScale : (ENNReal.ofReal Z)⁻¹ * (N.factorial : ℝ≥0∞)⁻¹ * (N.pred.factorial : ℝ≥0∞) =
      (ENNReal.ofReal ((N : ℝ) * Z))⁻¹ := by
    rw [hFact, ENNReal.mul_inv (by simp) (by simp), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.mul_inv (by simp) (by simp)]
    calc
      _ = ((ENNReal.ofReal Z)⁻¹ * (N : ℝ≥0∞)⁻¹) *
          ((N.pred.factorial : ℝ≥0∞)⁻¹ * (N.pred.factorial : ℝ≥0∞)) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hFact₀ (by simp), mul_one, mul_comm]
  have hENN : ENNReal.ofReal ((d * Zbath * q) / ((N : ℝ) * Z)) ≤ μ (Prod.fst ⁻¹' H) := by
    have hDen : 0 < (N : ℝ) * Z := mul_pos (Nat.cast_pos.mpr hN) hZ
    rw [hMass, ENNReal.ofReal_div_of_pos hDen, ENNReal.ofReal_mul (mul_nonneg hd hBath.le),
      ENNReal.ofReal_mul hd, div_eq_mul_inv, ← hScale]
    have h := mul_le_mul_of_nonneg_left hL'
      (show 0 ≤ (ENNReal.ofReal Z)⁻¹ * (N.factorial : ℝ≥0∞)⁻¹ from zero_le)
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  have hR := ENNReal.toReal_mono (measure_ne_top μ _) hENN
  have hQ : 0 ≤ (d * Zbath * q) / ((N : ℝ) * Z) :=
    div_nonneg (mul_nonneg (mul_nonneg hd hBath.le) hq) (mul_nonneg (Nat.cast_nonneg _) hZ.le)
  rwa [ENNReal.toReal_ofReal hQ] at hR

/-- The mean count of phase-zero vertices in a terminal region at one cycle
length is bounded below by the accepted Euclidean return weight and the
canonical partition ratio, with exact scaling by the region volume. -/
theorem integral_canonicalTerminalCount_rootedCycleLength_ge
    (b : Box) (v : Interaction) (T : Temperature) {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (n : ℕ) (hn : n + 1 ≤ b.particles)
    (hZ : 0 < interactionPartitionFunction b v T)
    (hBath : 0 < interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T)
    {q : ℝ} (hq : 0 ≤ q)
    (hAccept : ENNReal.ofReal q ≤ cycleInsertionAcceptance b v T (b.particles - (n + 1)) (Nat.succ_pos n)) :
    ((volume : Measure (Torus b.side)).real A / b.side.val ^ 3) *
      (euclideanCycleReturnWeight b T (n + 1) *
        interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T * q /
        interactionPartitionFunction b v T) ≤
      ∫ p, canonicalTerminalCount b A (fun j ↦ {σ | rootedCycleLength σ j = n + 1}) p
        ∂canonicalLoopMeasure b v T := by
  let N := b.particles
  let Z := interactionPartitionFunction b v T
  let H (j : Fin N) : Set (Equiv.Perm (Fin N)) := {σ | rootedCycleLength σ j = n + 1}
  let μ := canonicalLoopMeasure b v T
  let c := euclideanCycleReturnWeight b T (n + 1) *
    interactionPartitionFunction (b.withParticles (N - (n + 1))) v T * q
  let U := (volume : Measure (Torus b.side)).real A / b.side.val ^ 3
  let f (j : Fin N) := (Prod.fst ⁻¹' H j).indicator (1 : CanonicalLoopSample b → ℝ)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  have hf (j : Fin N) : Integrable (f j) μ :=
    (integrable_const (1 : ℝ)).indicator (measurable_fst MeasurableSet.of_discrete)
  have hGlobal : (∫ p, canonicalTerminalCount b univ H p ∂μ) = ∑ j, μ.real (Prod.fst ⁻¹' H j) := by
    simpa only [canonicalTerminalCount, preimage_univ, univ_inter, f] using
      (integral_finsetSum Finset.univ (fun j _ ↦ hf j)).trans
        (Finset.sum_congr rfl (fun j _ ↦ integral_indicator_one (measurable_fst MeasurableSet.of_discrete)))
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  have hU : 0 ≤ U := div_nonneg measureReal_nonneg (pow_nonneg b.side.property.le _)
  rw [integral_canonicalTerminalCount b v T hZ hA H, hGlobal]
  apply mul_le_mul_of_nonneg_left _ hU
  calc
    c / Z = (N : ℝ) * (c / ((N : ℝ) * Z)) := by field_simp
    _ = ∑ _j : Fin N, c / ((N : ℝ) * Z) := by simp [nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ ↦
      canonicalLoopMeasure_rootedCycleLength_ge b v T j n hn hZ hBath hq hAccept

private theorem canonicalTerminalCount_shortCycle_eq_sum (b : Box) (A : Set (Torus b.side))
    (P : ℕ) (p : CanonicalLoopSample b) :
    canonicalTerminalCount b A (fun j ↦ {σ | rootedCycleLength σ j ≤ P}) p =
      ∑ n ∈ Finset.range (min b.particles P),
        canonicalTerminalCount b A (fun j ↦ {σ | rootedCycleLength σ j = n + 1}) p := by
  unfold canonicalTerminalCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let k := rootedCycleLength p.1 j
  have hk : 0 < k := rootedCycleLength_pos p.1 j
  have hkN : k ≤ b.particles := rootedCycleLength_le p.1 j
  simp only [Set.indicator, mem_inter_iff, mem_preimage, mem_ofPred_eq, Pi.one_apply]
  change (if canonicalPhaseZeroPosition b j p ∈ A ∧ k ≤ P then (1 : ℝ) else 0) =
    ∑ n ∈ Finset.range (min b.particles P),
      if canonicalPhaseZeroPosition b j p ∈ A ∧ k = n + 1 then 1 else 0
  by_cases hx : canonicalPhaseZeroPosition b j p ∈ A
  · simp only [hx, true_and]
    by_cases hp : k ≤ P
    · rw [ite_eq_left hp, Finset.sum_eq_single (k - 1)]
      · rw [ite_eq_left (by omega)]
      · intro n _ hne
        rw [ite_eq_right (by omega)]
      · intro hMiss
        exact (hMiss (Finset.mem_range.mpr (by omega))).elim
    · rw [ite_eq_right hp]
      symm
      apply Finset.sum_eq_zero
      intro n hn
      have hn' := Finset.mem_range.mp hn
      rw [ite_eq_right (by omega)]
  · simp [hx]

/-- A fixed cutoff in the physical canonical count has a lower first moment
given by the truncated sum of accepted return weights. The bound holds for
every measurable terminal region, with no boundary error. -/
theorem integral_canonicalTerminalShortCycleCount_ge
    (b : Box) (v : Interaction) (T : Temperature) {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (P : ℕ) (q : ℕ → ℝ) (hZ : 0 < interactionPartitionFunction b v T)
    (hBath : ∀ n < min b.particles P,
      0 < interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T)
    (hq : ∀ n < min b.particles P, 0 ≤ q n)
    (hAccept : ∀ n < min b.particles P,
      ENNReal.ofReal (q n) ≤ cycleInsertionAcceptance b v T (b.particles - (n + 1)) (Nat.succ_pos n)) :
    ((volume : Measure (Torus b.side)).real A / b.side.val ^ 3) *
      (∑ n ∈ Finset.range (min b.particles P), euclideanCycleReturnWeight b T (n + 1) *
        interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T * q n /
        interactionPartitionFunction b v T) ≤
      ∫ p, ((terminalShortCycleLabels p.1
        (Finset.univ.filter fun j ↦ canonicalPhaseZeroPosition b j p ∈ A) P).card : ℝ)
        ∂canonicalLoopMeasure b v T := by
  let μ := canonicalLoopMeasure b v T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let f (n : ℕ) := canonicalTerminalCount b A (fun j ↦ {σ | rootedCycleLength σ j = n + 1})
  have hInt (n : ℕ) : Integrable (f n) μ := canonicalTerminalCount_integrable b A hA _ μ
  have hCount (p : CanonicalLoopSample b) :
      ((terminalShortCycleLabels p.1
        (Finset.univ.filter fun j ↦ canonicalPhaseZeroPosition b j p ∈ A) P).card : ℝ) =
        ∑ n ∈ Finset.range (min b.particles P), f n p := by
    rw [← canonicalTerminalCount_shortCycle_eq_card, ← canonicalTerminalCount_shortCycle_eq_sum]
    simp only [rootedCycleLength_eq_card_sameCycle]
  simp_rw [hCount]
  rw [Finset.mul_sum, integral_finsetSum _ (fun n _ ↦ hInt n)]
  apply Finset.sum_le_sum
  intro n hn
  have hn' := Finset.mem_range.mp hn
  exact integral_canonicalTerminalCount_rootedCycleLength_ge b v T hA n
    (lt_of_lt_of_le hn' (min_le_left _ _)) hZ (hBath n hn') (hq n hn') (hAccept n hn')

end
end BoseEinstein
