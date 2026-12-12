import BoseEinstein.CanonicalTerminalShortCycleMean
import BoseEinstein.FreeClosedCycleMass
import BoseEinstein.LongPathLowerBoundCycleDeletion
import BoseEinstein.NormalCycleRatios
import BoseEinstein.OpenCycleRatio

/-! # The canonical terminal short-cycle first-moment upper bound -/

namespace BoseEinstein

open Classical MeasureTheory Set
open scoped ENNReal Nat
open private canonicalTerminalCount_shortCycle_eq_sum from BoseEinstein.CanonicalTerminalShortCycleMean

noncomputable section

/-- An upper bound on the canonical probability of an exact rooted cycle
length, obtained by removing that cycle and retaining the full bath law. -/
theorem canonicalLoopMeasure_rootedCycleLength_le
    (b : Box) (v : Interaction) (T : Temperature) (root : Fin b.particles)
    (n : ℕ) (hn : n + 1 ≤ b.particles) (hZ : 0 < interactionPartitionFunction b v T) :
    (canonicalLoopMeasure b v T).real (Prod.fst ⁻¹' {σ | rootedCycleLength σ root = n + 1}) ≤
      b.volume * (freeTorusHeatKernel b.side ((n + 1 : ℕ) * T.val⁻¹) 0 0).toReal *
        interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T /
        ((b.particles : ℝ) * interactionPartitionFunction b v T) := by
  let N := b.particles
  let t := T.val⁻¹ / 2
  let k := n + 1
  let bath := b.withParticles (N - k)
  let Z := interactionPartitionFunction b v T
  let Zbath := interactionPartitionFunction bath v T
  let K := freeTorusHeatKernel b.side (k * T.val⁻¹) 0 0
  let V := ENNReal.ofReal b.volume * K
  let H : Set (Equiv.Perm (Fin N)) := {σ | rootedCycleLength σ root = k}
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hN : 0 < N := Nat.zero_lt_of_lt root.isLt
  have hK : K ≠ ∞ := freeTorusHeatKernel_ne_top b.side (mul_pos (by positivity) (inv_pos.mpr T.property)) 0 0
  have hV : freePermutationLoopMeasure (b.withParticles k) t (finRotate k) univ = V := by
    have hTime : 2 * t = T.val⁻¹ := by dsimp [t]; ring
    rw [freePermutationLoopMeasure_finRotate_univ b ht n, hTime]
  have hL := sum_rootedCycle_at_length_le b v T root n hn
    (fun σ ↦ fixedPermutationLoopMeasure b v t σ univ) V (by
      intro σ e _ τ hb hc
      have h := map_fixedPermutationLoopMeasure_le_bath_prod_free b v ht.le e σ τ (finRotate k) hb hc univ
      let _ := sfinite_loopPathReference (b.withParticles k)
      let _ : SFinite (freePermutationLoopMeasure (b.withParticles k) t (finRotate k)) := by
        unfold freePermutationLoopMeasure
        infer_instance
      rw [Measure.map_apply (splitLoopPathSample b e).measurable MeasurableSet.univ,
        preimage_univ, Measure.prod_apply MeasurableSet.univ] at h
      simp only [preimage_univ, lintegral_const] at h
      change _ ≤ (fixedPermutationLoopMeasure bath v t τ) univ * _
      rw [← hV, mul_comm]
      exact h)
  have hFact : (N.factorial : ℝ≥0∞) = (N : ℝ≥0∞) * (N.pred.factorial : ℝ≥0∞) := by
    have hEq : N.pred + 1 = N := Nat.succ_pred_eq_of_pos hN
    exact_mod_cast show N.factorial = N * N.pred.factorial from hEq ▸ Nat.factorial_succ N.pred
  have hDen : 0 < (N : ℝ) * Z := mul_pos (Nat.cast_pos.mpr hN) hZ
  have hBath : 0 ≤ Zbath := interactionPartitionFunction_nonneg bath v T
  have hScale : (ENNReal.ofReal Z)⁻¹ * (N.factorial : ℝ≥0∞)⁻¹ * (N.pred.factorial : ℝ≥0∞) =
      (ENNReal.ofReal ((N : ℝ) * Z))⁻¹ := by
    rw [hFact, ENNReal.mul_inv (by simp) (by simp), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.mul_inv (by simp) (by simp)]
    calc
      _ = ((ENNReal.ofReal Z)⁻¹ * (N : ℝ≥0∞)⁻¹) *
          ((N.pred.factorial : ℝ≥0∞)⁻¹ * (N.pred.factorial : ℝ≥0∞)) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel (by positivity) (by simp), mul_one, mul_comm]
  have hMass : canonicalLoopMeasure b v T (Prod.fst ⁻¹' H) =
      (ENNReal.ofReal Z)⁻¹ * (N.factorial : ℝ≥0∞)⁻¹ *
        ∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ root = k},
          fixedPermutationLoopMeasure b v t σ.val univ := by
    rw [canonicalLoopMeasure_closingPermutation]
    congr 1
    apply Finset.sum_subtype
    intro σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hENN : canonicalLoopMeasure b v T (Prod.fst ⁻¹' H) ≤
      ENNReal.ofReal (b.volume * K.toReal * Zbath / ((N : ℝ) * Z)) := by
    rw [hMass, ENNReal.ofReal_div_of_pos hDen,
      ENNReal.ofReal_mul (mul_nonneg b.volume_pos.le ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul b.volume_pos.le, ENNReal.ofReal_toReal hK]
    conv_rhs => rw [div_eq_mul_inv, ← hScale]
    have h := mul_le_mul_of_nonneg_left hL
      (show 0 ≤ (ENNReal.ofReal Z)⁻¹ * (N.factorial : ℝ≥0∞)⁻¹ from zero_le)
    simpa only [V, mul_assoc, mul_left_comm, mul_comm] using h
  have hp : 0 ≤ b.volume * K.toReal * Zbath / ((N : ℝ) * Z) :=
    div_nonneg (mul_nonneg (mul_nonneg b.volume_pos.le ENNReal.toReal_nonneg) hBath) hDen.le
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
  rwa [ENNReal.toReal_ofReal hp] at h

/-- A single cycle length contributes at most the free torus return
density times the canonical partition ratio and the region volume. -/
theorem integral_canonicalTerminalCount_rootedCycleLength_le
    (b : Box) (v : Interaction) (T : Temperature) {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (n : ℕ) (hn : n + 1 ≤ b.particles) (hZ : 0 < interactionPartitionFunction b v T) :
    (∫ p, canonicalTerminalCount b A (fun j ↦ {σ | rootedCycleLength σ j = n + 1}) p
        ∂canonicalLoopMeasure b v T) ≤
      (volume : Measure (Torus b.side)).real A *
        ((freeTorusHeatKernel b.side ((n + 1 : ℕ) * T.val⁻¹) 0 0).toReal *
          interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T /
          interactionPartitionFunction b v T) := by
  let N := b.particles
  let Z := interactionPartitionFunction b v T
  let Zbath := interactionPartitionFunction (b.withParticles (N - (n + 1))) v T
  let K := (freeTorusHeatKernel b.side ((n + 1 : ℕ) * T.val⁻¹) 0 0).toReal
  let H (j : Fin N) : Set (Equiv.Perm (Fin N)) := {σ | rootedCycleLength σ j = n + 1}
  let μ := canonicalLoopMeasure b v T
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
  calc
    _ ≤ U * ∑ _j : Fin N, b.volume * K * Zbath / ((N : ℝ) * Z) := by
      apply mul_le_mul_of_nonneg_left _ hU
      exact Finset.sum_le_sum fun j _ ↦ canonicalLoopMeasure_rootedCycleLength_le b v T j n hn hZ
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (volume : Measure (Torus b.side)).real A / b.volume *
        ((N : ℝ) * (b.volume * K * Zbath / ((N : ℝ) * Z))) = volume.real A * (K * Zbath / Z)
      field_simp [b.volume_pos.ne', hN.ne', hZ.ne']

/-- The complete short-cycle mean bound summed up to the cutoff. All
positions of the terminal region use the same return-density upper bound. -/
theorem integral_canonicalTerminalShortCycleCount_le
    (b : Box) (v : Interaction) (T : Temperature) {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (P : ℕ) (hZ : 0 < interactionPartitionFunction b v T) :
    (∫ p, ((terminalShortCycleLabels p.1
        (Finset.univ.filter fun j ↦ canonicalPhaseZeroPosition b j p ∈ A) P).card : ℝ)
        ∂canonicalLoopMeasure b v T) ≤
      (volume : Measure (Torus b.side)).real A *
        (∑ n ∈ Finset.range (min b.particles P),
          (freeTorusHeatKernel b.side ((n + 1 : ℕ) * T.val⁻¹) 0 0).toReal *
          interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T /
          interactionPartitionFunction b v T) := by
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
  exact integral_canonicalTerminalCount_rootedCycleLength_le b v T hA n
    (lt_of_lt_of_le (Finset.mem_range.mp hn) (min_le_left _ _)) hZ

end
end BoseEinstein
