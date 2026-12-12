import BoseEinstein.ConfinementKernel
import BoseEinstein.PermutationTrace

/-!
# Restricting the canonical trace to confined cells

In the identity permutation the two half-period kernels enter as a square.
Each set of separated thermal rectangles makes a positive contribution
to that identity-permutation term, and disjoint rectangles can be summed.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem identityKernelTrace_le_partitionFunction (b : Box) (v : Interaction) (T : Temperature) :
    let t := T.val⁻¹ / 2
    ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) *
      (∫⁻ p, (bridgeEndpointKernel b t (interactionPathWeight b v t) p) ^ 2 ∂EndpointVolume b)
      ≤ ENNReal.ofReal (interactionPartitionFunction b v T) := by
  let t := T.val⁻¹ / 2
  let K := bridgeEndpointKernel b t (interactionPathWeight b v t)
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  obtain ⟨C, hC, hB⟩ := bridgeEndpointKernel_bounded b ht
    (interactionPathWeight_le_one b v ht.le)
  have hE :
      (∫⁻ p, K p ^ 2 ∂EndpointVolume b) =
      ENNReal.ofReal (∫ p, permutationLoopPair b v t 1 p ∂EndpointVolume b) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_permutationLoopPair b v ht 1)
      (Filter.Eventually.of_forall (fun p ↦
        mul_nonneg (interactionKernel_nonneg b v t _) (interactionKernel_nonneg b v t _)))]
    apply lintegral_congr
    intro p
    have hp : K p ≠ ∞ := (lt_of_le_of_lt (hB p) (lt_top_iff_ne_top.mpr hC)).ne
    have hrel : relabelConfiguration b 1 p.2 = p.2 := by
      funext i
      rw [relabelConfiguration_apply, Equiv.Perm.one_apply]
    unfold permutationLoopPair
    rw [hrel]
    change K p ^ 2 = ENNReal.ofReal ((K p).toReal * (K p).toReal)
    rw [pow_two, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp]
  change ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) * (∫⁻ p, K p ^ 2 ∂EndpointVolume b) ≤ _
  rw [hE, ← ENNReal.ofReal_mul (by positivity), interactionPartitionFunction_eq_symmetrizedCycleTrace,
    symmetrizedCycleTrace]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin b.particles) ↦
    ∫ p, permutationLoopPair b v t σ p ∂EndpointVolume b)
    (fun σ _ ↦ integral_nonneg (fun p ↦
      mul_nonneg (interactionKernel_nonneg b v t _) (interactionKernel_nonneg b v t _)))
    (Finset.mem_univ 1)

/-- Per-label mass contributed by a single confined thermal subcube. -/
def confinedCellMass : ℝ≥0∞ :=
  (ENNReal.ofReal (confinementGaussianConstant / 800) * confinementNoiseMass) ^ 6

theorem confinedCellMass_pos : 0 < confinedCellMass := by
  unfold confinedCellMass
  exact ENNReal.pow_pos
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
      (div_pos confinementGaussianConstant_pos (by norm_num))).ne' confinementNoiseMass_pos.ne') _

theorem confinedCellMass_ne_top : confinedCellMass ≠ ∞ :=
  ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top confinementNoiseMass_ne_top)

/-- A collection of separated and disjoint confinement placements gives
a factorial-normalized canonical trace lower bound. -/
theorem partitionFunction_ge_confinedPlacements (b : Box) (v : Interaction) (T : Temperature)
    {ι : Type*} [Fintype ι] (c : ι → LiftedConfiguration b)
    (hI : ∀ i, confinementInterior b (T.val⁻¹ / 2) (c i))
    (hS : ∀ i, confinementSeparated b v (T.val⁻¹ / 2) (c i))
        (hD : Pairwise fun i j ↦ Disjoint (confinementLeft b (T.val⁻¹ / 2) (c i))
      (confinementLeft b (T.val⁻¹ / 2) (c j))) :
    (Fintype.card ι : ℝ≥0∞) * confinedCellMass ^ b.particles /
      (b.particles.factorial : ℝ≥0∞) ≤ ENNReal.ofReal (interactionPartitionFunction b v T) := by
  classical
  let t := T.val⁻¹ / 2
  let E (i : ι) := confinementLeft b t (c i) ×ˢ confinementRight b t (c i)
  let μ := EndpointVolume b
  let K := bridgeEndpointKernel b t (interactionPathWeight b v t)
  let A := ENNReal.ofReal (confinementGaussianConstant / Real.sqrt (2 * t)) * confinementNoiseMass
  let B := ENNReal.ofReal (confinementWidth t / 8)
  let k := b.particles * 3
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  have hE (i : ι) : MeasurableSet (E i) :=
    (measurableSet_confinementLeft b t (c i)).prod (measurableSet_confinementRight b t (c i))
  have hpair : Pairwise fun i j ↦ Disjoint (E i) (E j) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun p hi hj ↦ (Set.disjoint_left.mp (hD hij)) hi.1 hj.1)
  have hB (i : ι) : μ (E i) = (B ^ k) ^ 2 := volume_confinementEndpointRectangle b ht (c i) (hI i)
  have hK (i : ι) (p : LabelledEndpoints b) (hp : p ∈ E i) : A ^ k ≤ K p :=
    bridgeEndpointKernel_confinement_lower b v ht (c i) (hS i) hp.1 hp.2
  have hC : A * B = ENNReal.ofReal (confinementGaussianConstant / 800) * confinementNoiseMass := by
    let r := Real.sqrt (2 * t)
    have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
    change (ENNReal.ofReal (confinementGaussianConstant / r) * confinementNoiseMass) *
      ENNReal.ofReal ((r / 100) / 8) = _
    rw [mul_right_comm, ← ENNReal.ofReal_mul (div_nonneg confinementGaussianConstant_pos.le hr.le)]
    congr 2
    field_simp [hr.ne']
    ring
  have hfactor (i : ι) : (A ^ k) ^ 2 * μ (E i) = confinedCellMass ^ b.particles := by
    rw [hB, ← mul_pow, ← mul_pow, hC, ← pow_mul, confinedCellMass, ← pow_mul]
    congr 1
    dsimp only [k]
    omega
  have hInt : ∑ i : ι, confinedCellMass ^ b.particles ≤ ∫⁻ p, K p ^ 2 ∂μ := by
    calc
      _ = ∑ i : ι, ∫⁻ p, (E i).indicator (fun _ ↦ (A ^ k) ^ 2) p ∂μ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [lintegral_indicator_const (hE i), hfactor]
      _ = ∫⁻ p, ∑ i : ι, (E i).indicator (fun _ ↦ (A ^ k) ^ 2) p ∂μ := by
        rw [lintegral_finsetSum' _ (fun i _ ↦ (measurable_const.indicator (hE i)).aemeasurable)]
      _ ≤ _ := by
        apply lintegral_mono
        intro p
        change (∑ i : ι, (E i).indicator (fun _ ↦ (A ^ k) ^ 2) p) ≤ K p ^ 2
        by_cases hp : ∃ i : ι, p ∈ E i
        · obtain ⟨i, hi⟩ := hp
          rw [Finset.sum_eq_single i, Set.indicator_of_mem hi]
          · exact pow_le_pow_left' (hK i p hi) _
          · intro j _ hji
            exact Set.indicator_of_notMem (fun hj ↦ (Set.disjoint_left.mp (hpair hji)) hj hi) _
          · simp
        · have hn (i : ι) : p ∉ E i := fun hi ↦ hp ⟨i, hi⟩
          simp only [Set.indicator_of_notMem (hn _), Finset.sum_const_zero]
          exact bot_le
  have hcoef :
      ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) = (b.particles.factorial : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.factorial_pos b.particles)]
    simp
  rw [div_eq_mul_inv, mul_comm, ← hcoef]
  have hsum : (Fintype.card ι : ℝ≥0∞) * confinedCellMass ^ b.particles ≤ ∫⁻ p, K p ^ 2 ∂μ := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hInt
  exact (mul_le_mul' le_rfl hsum).trans (identityKernelTrace_le_partitionFunction b v T)

end
end BoseEinstein
