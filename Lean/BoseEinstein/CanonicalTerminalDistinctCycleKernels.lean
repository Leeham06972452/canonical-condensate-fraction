import BoseEinstein.DistinctRootedCycleCoordinates
import BoseEinstein.FreeClosedCycleRootMass

/-! # Two successive cycle removals with specified terminal roots -/

namespace BoseEinstein

open Classical MeasureTheory Set OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- The indicator that a given phase-zero vertex lies in the terminal region. -/
def closedTerminalRootWeight (b : Box) (A : Set (Torus b.side)) (j : Fin b.particles)
    (p : LoopPathSample b) : ℝ≥0∞ :=
  (closedCycleRootPosition b j ⁻¹' A).indicator 1 p

theorem measurable_closedTerminalRootWeight (b : Box) {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (j : Fin b.particles) : Measurable (closedTerminalRootWeight b A j) :=
  measurable_const.indicator (measurable_closedCycleRootPosition b j hA)

/-- A return at full cycle duration, with the root integrated only on the terminal region. -/
def closedTerminalReturn (L : SideLength) (A : Set (Torus L)) (t : ℝ) (n : ℕ) : ℝ≥0∞ :=
  (volume : Measure (Torus L)) A * freeTorusHeatKernel L ((n + 1 : ℕ) * (2 * t)) 0 0

private theorem lintegral_free_closedTerminalRootWeight (b : Box) {A : Set (Torus b.side)}
    (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (∫⁻ p, closedTerminalRootWeight (b.withParticles (n + 1)) A 0 p
      ∂freePermutationLoopMeasure (b.withParticles (n + 1)) t (finRotate (n + 1))) =
      closedTerminalReturn b.side A t n := by
  unfold closedTerminalRootWeight
  rw [lintegral_indicator_one (measurable_closedCycleRootPosition (b.withParticles (n + 1)) 0 hA)]
  exact freePermutationLoopMeasure_finRotate_root b ht n 0 hA

private theorem splitLoopPathSample_root_inl (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (A : Set (Torus b.side)) (j : Fin m) (p : LoopPathSample b) :
    closedTerminalRootWeight (b.withParticles m) A j (splitLoopPathSample b e p).1 =
      closedTerminalRootWeight b A (e (.inl j)) p := by
  have hPos : closedCycleRootPosition (b.withParticles m) j (splitLoopPathSample b e p).1 =
      closedCycleRootPosition b (e (.inl j)) p := by
    change (splitLoopEndpoints b e p.1).1.2 j = _
    rw [splitLoopEndpoints_fst]
    rfl
  simp only [closedTerminalRootWeight, Set.indicator, mem_preimage, hPos, Pi.one_apply]

private theorem splitLoopPathSample_root_inr (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (A : Set (Torus b.side)) (j : Fin k) (p : LoopPathSample b) :
    closedTerminalRootWeight (b.withParticles k) A j (splitLoopPathSample b e p).2 =
      closedTerminalRootWeight b A (e (.inr j)) p := by
  have hPos : closedCycleRootPosition (b.withParticles k) j (splitLoopPathSample b e p).2 =
      closedCycleRootPosition b (e (.inr j)) p := by
    change (splitLoopEndpoints b e p.1).2.2 j = _
    rw [splitLoopEndpoints_snd]
    rfl
  simp only [closedTerminalRootWeight, Set.indicator, mem_preimage, hPos, Pi.one_apply]

/-- The terminal count on cycles of exactly one length in a closed sample. -/
def closedTerminalLengthWeight (b : Box) (σ : Equiv.Perm (Fin b.particles))
    (A : Set (Torus b.side)) (k : ℕ) (p : LoopPathSample b) : ℝ≥0∞ :=
  ∑ j, if rootedCycleLength σ j = k then closedTerminalRootWeight b A j p else 0

theorem measurable_closedTerminalLengthWeight (b : Box) (σ : Equiv.Perm (Fin b.particles))
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (k : ℕ) :
    Measurable (closedTerminalLengthWeight b σ A k) := by
  apply Finset.measurable_fun_sum
  intro i _
  by_cases hi : rootedCycleLength σ i = k
  · simpa only [ite_eq_left hi] using measurable_closedTerminalRootWeight b hA i
  · simpa only [ite_eq_right hi] using (measurable_const : Measurable (fun _ : LoopPathSample b ↦ (0 : ℝ≥0∞)))

private theorem sum_ite_subtype {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℝ≥0∞) : (∑ i, if P i then f i else 0) = ∑ i : Subtype P, f i.val := by
  rw [← Finset.sum_filter]
  apply Finset.sum_subtype
  intro i
  simp

/-- An unnormalized one-length count bound with the entire terminal
volume on its selected cycle and the full interacting bath left intact. -/
theorem sum_closedTerminalLengthWeight_le (b : Box) (v : Interaction) (T : Temperature)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (n : ℕ) (hn : n + 1 ≤ b.particles) :
    (∑ σ, ∫⁻ p, closedTerminalLengthWeight b σ A (n + 1) p
        ∂fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ) ≤
      (b.particles.factorial : ℝ≥0∞) *
        (ENNReal.ofReal (interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T) *
          closedTerminalReturn b.side A (T.val⁻¹ / 2) n) := by
  let N := b.particles
  let t := T.val⁻¹ / 2
  let Z := ENNReal.ofReal (interactionPartitionFunction (b.withParticles (N - (n + 1))) v T)
  let V := closedTerminalReturn b.side A t n
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hOne (j : Fin N) :
      (∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ j = n + 1},
        ∫⁻ p, closedTerminalRootWeight b A j p ∂fixedPermutationLoopMeasure b v t σ.val) ≤
      (N.pred.factorial : ℝ≥0∞) * (Z * V) := by
    refine sum_rootedCycle_at_length_le b v T j n hn
      (fun σ ↦ ∫⁻ p, closedTerminalRootWeight b A j p ∂fixedPermutationLoopMeasure b v t σ) V ?_
    intro σ e hr τ hb hc
    let B := b.withParticles (n + 1)
    have h := lintegral_fixedPermutationLoopMeasure_deleted_test_le b v ht.le e σ τ (finRotate (n + 1)) hb hc
      (closedTerminalRootWeight B A 0) (measurable_closedTerminalRootWeight B hA 0)
    have hEq : (fun p ↦ closedTerminalRootWeight B A 0 (splitLoopPathSample b e p).2) =
        closedTerminalRootWeight b A j := by
      funext p
      rw [show closedTerminalRootWeight B A 0 (splitLoopPathSample b e p).2 =
        closedTerminalRootWeight b A (e (.inr 0)) p from splitLoopPathSample_root_inr b e A 0 p, hr]
    rw [hEq] at h
    exact h.trans_eq (congrArg _ (lintegral_free_closedTerminalRootWeight b hA ht n))
  have hInt (σ : Equiv.Perm (Fin N)) :
      (∫⁻ p, closedTerminalLengthWeight b σ A (n + 1) p ∂fixedPermutationLoopMeasure b v t σ) =
        ∑ j, if rootedCycleLength σ j = n + 1 then
          ∫⁻ p, closedTerminalRootWeight b A j p ∂fixedPermutationLoopMeasure b v t σ else 0 := by
    unfold closedTerminalLengthWeight
    rw [lintegral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      by_cases hj : rootedCycleLength σ j = n + 1 <;> simp only [hj, ite_true, ite_false, lintegral_zero]
    · intro j _
      by_cases hj : rootedCycleLength σ j = n + 1
      · simpa only [ite_eq_left hj] using measurable_closedTerminalRootWeight b hA j
      · simpa only [ite_eq_right hj] using (measurable_const : Measurable (fun _ : LoopPathSample b ↦ (0 : ℝ≥0∞)))
  have hFact : (N : ℝ≥0∞) * (N.pred.factorial : ℝ≥0∞) = (N.factorial : ℝ≥0∞) := by
    have hN : 0 < N := Nat.zero_lt_of_lt hn
    have hEq : N.pred + 1 = N := Nat.succ_pred_eq_of_pos hN
    exact_mod_cast (show N.factorial = N * N.pred.factorial from hEq ▸ Nat.factorial_succ N.pred).symm
  calc
    _ = ∑ σ : Equiv.Perm (Fin N), ∑ j : Fin N, if rootedCycleLength σ j = n + 1 then
        ∫⁻ p, closedTerminalRootWeight b A j p ∂fixedPermutationLoopMeasure b v t σ else 0 :=
      Finset.sum_congr rfl fun σ _ ↦ hInt σ
    _ = ∑ j : Fin N, ∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ j = n + 1},
        ∫⁻ p, closedTerminalRootWeight b A j p ∂fixedPermutationLoopMeasure b v t σ.val := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ sum_ite_subtype _ _
    _ ≤ ∑ _j : Fin N, (N.pred.factorial : ℝ≥0∞) * (Z * V) := Finset.sum_le_sum fun j _ ↦ hOne j
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hFact]

/-- The companion vertices for a fixed first root are on distinct cycles
of the prescribed second length. -/
def closedTerminalCompanionWeight (b : Box) (σ : Equiv.Perm (Fin b.particles))
    (A : Set (Torus b.side)) (i : Fin b.particles) (k : ℕ) (p : LoopPathSample b) : ℝ≥0∞ :=
  ∑ j, if ¬ σ.SameCycle i j ∧ rootedCycleLength σ j = k then closedTerminalRootWeight b A j p else 0

private theorem closedTerminalCompanionWeight_eq_bath (b : Box) (A : Set (Torus b.side))
    {root : Fin b.particles} {n : ℕ} (l : RootedTail root (n + 1))
    (π : Equiv.Perm {i : Fin b.particles // i ∉ root :: l.val}) (k : ℕ) (p : LoopPathSample b) :
    let σ := rootedCycleCombine ⟨l.val, l.property.1, π⟩
    let τ := (rootedTailBathIndexEquiv l).symm.permCongr π
    let e := rootedTailLabelEquiv l
    closedTerminalCompanionWeight b σ A root k p =
      closedTerminalLengthWeight (b.withParticles (b.particles - (n + 1))) τ A k (splitLoopPathSample b e p).1 := by
  intro σ τ e
  let g (j : Fin b.particles) :=
    if ¬ σ.SameCycle root j ∧ rootedCycleLength σ j = k then closedTerminalRootWeight b A j p else 0
  change (∑ j, g j) = _
  rw [← e.sum_comp g, Fintype.sum_sum_type]
  have hRight (j : Fin (n + 1)) : g (e (.inr j)) = 0 := by
    have hSame := rootedTail_sameCycle_inr l π j
    exact ite_eq_right fun h ↦ h.1 hSame
  simp only [hRight, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  have hDiff : ¬ σ.SameCycle root (e (.inl j)) := by
    intro h
    have hm := (mem_rootedCycleWord_iff σ root (e (.inl j))).mpr h
    change _ ∈ rootedCycleWord (rootedCycleCombine ⟨l.val, l.property.1, π⟩) root at hm
    rw [rootedCycleWord_combine] at hm
    exact (rootedTailBathIndexEquiv l j).property hm
  have hk : rootedCycleLength σ (e (.inl j)) = rootedCycleLength τ j := by
    simpa only [e, τ, σ, rootedTail_loopPermutationOfBlocks_eq] using
      rootedCycleLength_loopPermutationOfBlocks_inl e τ (finRotate (n + 1)) j
  simp only [g, hDiff, not_false_eq_true, true_and, hk, splitLoopPathSample_root_inl]

/-- Remove the first rooted cycle, keeping an observable of all companion
roots in the bath. The terminal-region restriction factors on the first cycle. -/
theorem sum_closedTerminalRootCompanion_le (b : Box) (v : Interaction) (T : Temperature)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (root : Fin b.particles) (n k : ℕ) :
    let B := b.withParticles (b.particles - (n + 1))
    let t := T.val⁻¹ / 2
    (∑ σ : {σ : Equiv.Perm (Fin b.particles) // rootedCycleLength σ root = n + 1},
      ∫⁻ p, closedTerminalRootWeight b A root p * closedTerminalCompanionWeight b σ.val A root k p
        ∂fixedPermutationLoopMeasure b v t σ.val) ≤
      ((b.particles - 1).descFactorial n : ℝ≥0∞) *
        ((∑ τ, ∫⁻ q, closedTerminalLengthWeight B τ A k q ∂fixedPermutationLoopMeasure B v t τ) *
          closedTerminalReturn b.side A t n) := by
  intro B t
  let V := closedTerminalReturn b.side A t n
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  rw [Finset.sum_mul]
  refine sum_rootedCycle_at_length_le_bathFunctional root n
    (fun σ ↦ ∫⁻ p, closedTerminalRootWeight b A root p * closedTerminalCompanionWeight b σ A root k p
      ∂fixedPermutationLoopMeasure b v t σ)
    (fun τ ↦ (∫⁻ q, closedTerminalLengthWeight B τ A k q ∂fixedPermutationLoopMeasure B v t τ) * V) ?_
  intro l π
  let σ := rootedCycleCombine ⟨l.val, l.property.1, π⟩
  let τ := (rootedTailBathIndexEquiv l).symm.permCongr π
  let e := rootedTailLabelEquiv l
  let E := splitLoopPathSample b e
  let C := b.withParticles (n + 1)
  let W := closedTerminalLengthWeight B τ A k
  let R := closedTerminalRootWeight C A 0
  let G (q : LoopPathSample B × LoopPathSample C) := W q.1 * R q.2
  have hW := measurable_closedTerminalLengthWeight B τ hA k
  have hR := measurable_closedTerminalRootWeight C hA 0
  have hG : Measurable G := (hW.comp measurable_fst).mul (hR.comp measurable_snd)
  let _ := sfinite_loopPathReference C
  let _ : SFinite (freePermutationLoopMeasure C t (finRotate (n + 1))) := by
    unfold freePermutationLoopMeasure
    infer_instance
  have hDom := map_fixedPermutationLoopMeasure_le_bath_prod_free b v ht.le e σ τ (finRotate (n + 1))
    (rootedTailLabelEquiv_bath_apply l π) (rootedTailLabelEquiv_cycle_apply l π)
  have hP (p : LoopPathSample b) :
      closedTerminalRootWeight b A root p * closedTerminalCompanionWeight b σ A root k p = G (E p) := by
    rw [closedTerminalCompanionWeight_eq_bath b A l π k p]
    dsimp only [G, R, W, E]
    rw [splitLoopPathSample_root_inr, rootedTailLabelEquiv_root, mul_comm]
  calc
    _ = ∫⁻ q, G q ∂(fixedPermutationLoopMeasure b v t σ).map E := by
      rw [lintegral_map hG E.measurable]
      exact lintegral_congr hP
    _ ≤ ∫⁻ q, G q ∂(fixedPermutationLoopMeasure B v t τ).prod
        (freePermutationLoopMeasure C t (finRotate (n + 1))) := lintegral_mono' hDom (fun _ ↦ le_rfl)
    _ = _ := by
      rw [lintegral_prod_mul hW.aemeasurable hR.aemeasurable]
      exact congrArg _ (lintegral_free_closedTerminalRootWeight b hA ht n)

end
end BoseEinstein
