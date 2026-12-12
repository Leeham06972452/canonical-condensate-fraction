import BoseEinstein.WarmTransportVisitorSplice
import BoseEinstein.WarmTransportVisitorFreeMass
import BoseEinstein.DistinctRootedCycleCoordinates

/-! Model-independent first-moment domination through whole-leg removal. -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private sum_bathLoopMass from BoseEinstein.LongPathLowerBoundCycleDeletion

noncomputable section

private theorem sum_closed_or_open_leg {N : ℕ} (F : Fin N → Equiv.Perm (Fin N) → ℝ≥0∞) :
    (∑ i, ∑ σ, F i σ) =
      (∑ p : {p : Fin N × Equiv.Perm (Fin N) // 1 < rootedCycleLength p.2 p.1}, F p.1.1 p.1.2) +
        ∑ i, ∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ i = 1}, F i σ.1 := by
  let U : Finset (Fin N × Equiv.Perm (Fin N)) := Finset.univ
  let long (p : Fin N × Equiv.Perm (Fin N)) := 1 < rootedCycleLength p.2 p.1
  let H (p : Fin N × Equiv.Perm (Fin N)) := F p.1 p.2
  have hLong :
      (∑ p : {p : Fin N × Equiv.Perm (Fin N) // long p}, H p) = ∑ p ∈ U.filter long, H p := by
    have hU : (Finset.univ : Finset {p // long p}) = U.subtype long := by
      ext p
      simp [U]
    rw [hU, Finset.sum_subtype_eq_sum_filter]
  have hShort (i : Fin N) :
      (∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ i = 1}, F i σ) =
        ∑ σ, if rootedCycleLength σ i = 1 then F i σ else 0 := by
    let short (σ : Equiv.Perm (Fin N)) := rootedCycleLength σ i = 1
    have hU : (Finset.univ : Finset {σ // short σ}) = Finset.univ.subtype short := by ext σ; simp
    change (∑ σ : {σ // short σ}, F i σ) = ∑ σ, if short σ then F i σ else 0
    rw [hU, Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
  have hFilt : (U.filter fun p ↦ rootedCycleLength p.2 p.1 = 1) = U.filter (fun p ↦ ¬long p) := by
    ext p
    simp only [Finset.mem_filter, long]
    exact and_congr_right fun _ ↦ by have hp := rootedCycleLength_pos p.2 p.1; omega
  have hShortSum :
      (∑ i, ∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ i = 1}, F i σ) =
        ∑ p ∈ U.filter (fun p ↦ ¬long p), H p := by
    simp_rw [hShort]
    change (∑ i, ∑ σ, if rootedCycleLength σ i = 1 then F i σ else 0) = _
    rw [← Fintype.sum_prod_type (f := fun p : Fin N × Equiv.Perm (Fin N) ↦
      if rootedCycleLength p.2 p.1 = 1 then H p else 0), ← Finset.sum_filter, ← hFilt]
  rw [← Fintype.sum_prod_type (f := H), hShortSum]
  change (∑ p ∈ U, H p) = (∑ p : {p // long p}, H p) + _
  rw [hLong, Finset.sum_filter_add_sum_filter_not]

private theorem firstHalfFactorial_eq_sum_closedBranches (b : Box) (v : Interaction) (T : Temperature)
    {g : ConfigurationPath 1 b.side → ℝ≥0∞} (hg : Measurable g) :
    let t := T.val⁻¹ / 2
    let Z := ENNReal.ofReal (interactionPartitionFunction b v T)
    (∫⁻ ω, g ω ∂canonicalHalfFactorialPathMeasure b v T 1) =
      Z⁻¹ * (b.particles.factorial : ℝ≥0∞)⁻¹ *
        ∑ i, ∑ σ : Equiv.Perm (Fin b.particles), ∫⁻ p,
          g (singleSegment (canonicalLoopHalfPath b T false (σ, p)) i) ∂fixedPermutationLoopMeasure b v t σ := by
  intro t Z
  let μ := canonicalLoopMeasure b v T
  let N (ω : ConfigurationPath b.particles b.side) := ∑ i, g (singleSegment ω i)
  have hTest (i : Fin b.particles) : Measurable (fun ω : ConfigurationPath b.particles b.side ↦ g (singleSegment ω i)) :=
    hg.comp (continuous_restrictConfigurationPath b (fun _ : Fin 1 ↦ i)).measurable
  have hN : Measurable N := Finset.measurable_fun_sum _ fun i _ ↦ hTest i
  have hPow := lintegral_canonicalHalfFactorialPathMeasure_segmentWeightProduct b v T 1 hg
  simp only [Fin.prod_univ_one] at hPow
  have hSelf (ω : ConfigurationPath 1 b.side) : singleSegment ω 0 = ω := by
    ext s j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  let E : (Fin 1 ↪ Fin b.particles) ≃ Fin b.particles :=
    ⟨fun e ↦ e 0, fun i ↦ ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      fun e ↦ Function.Embedding.ext fun j ↦ congrArg e (Subsingleton.elim 0 j), fun _ ↦ rfl⟩
  have hSum (ω : ConfigurationPath b.particles b.side) :
      (∑ e : Fin 1 ↪ Fin b.particles, g (singleSegment ω (e 0))) = N ω :=
    Equiv.sum_comp E (fun i ↦ g (singleSegment ω i))
  simp_rw [hSelf, hSum] at hPow
  rw [hPow, ← (measurePreserving_canonicalLoopHalfPath b v T false).lintegral_comp hN]
  let G (i : Fin b.particles) (p : CanonicalLoopSample b) := g (singleSegment (canonicalLoopHalfPath b T false p) i)
  have hG (i : Fin b.particles) : Measurable (G i) :=
    (hTest i).comp (measurable_canonicalLoopHalfPath b T false)
  change (∫⁻ p, ∑ i, G i p ∂μ) = _
  rw [lintegral_finsetSum _ (fun i _ ↦ hG i)]
  have hEach (i : Fin b.particles) :
      (∫⁻ p, G i p ∂μ) = Z⁻¹ * (b.particles.factorial : ℝ≥0∞)⁻¹ *
        ∑ σ : Equiv.Perm (Fin b.particles), ∫⁻ p, G i (σ, p) ∂fixedPermutationLoopMeasure b v t σ := by
    unfold μ
    rw [canonicalLoopMeasure, permutationLoopMeasure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_finsetSum_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast, ← mul_assoc]
    change Z⁻¹ * (b.particles.factorial : ℝ≥0∞)⁻¹ * _ = _
    apply congrArg (fun a : ℝ≥0∞ ↦ Z⁻¹ * (b.particles.factorial : ℝ≥0∞)⁻¹ * a)
    apply Finset.sum_congr rfl
    intro σ _
    exact lintegral_map (hG i) (measurable_const.prodMk measurable_id)
  simp_rw [hEach, ← Finset.mul_sum, G]

set_option maxHeartbeats 2100000 in
/-- The full law of one labelled half in factorial normalization costs
only the one-leg partition ratio, the bath density and the free return cap. -/
theorem lintegral_canonicalHalfFactorialPathMeasure_one_le_removedLeg
    (b : Box) (v : Interaction) (T : Temperature) (hN : 1 ≤ b.particles)
    (hBath : 0 < interactionPartitionFunction (b.withParticles (b.particles - 1)) v T)
    {g : ConfigurationPath 1 b.side → ℝ≥0∞} (hg : Measurable g) {C : ℝ≥0∞}
    (hHeat : ∀ x y : Torus b.side, freeTorusHeatKernel b.side (T.val⁻¹ / 2) x y ≤ C) :
    let A := b.withParticles (b.particles - 1)
    (∫⁻ ω, g ω ∂canonicalHalfFactorialPathMeasure b v T 1) ≤
      (ENNReal.ofReal (interactionPartitionFunction A v T) / ENNReal.ofReal (interactionPartitionFunction b v T)) *
        ((A.particles : ℝ≥0∞) / (volume : Measure (Torus b.side)) univ + C) *
        ∫⁻ ω, g ω ∂freePathLaw 1 b.side (T.val⁻¹ / 2) := by
  intro A
  let m := b.particles - 1
  let t := T.val⁻¹ / 2
  let Z := ENNReal.ofReal (interactionPartitionFunction b v T)
  let Y := ENNReal.ofReal (interactionPartitionFunction A v T)
  let Nf : ℝ≥0∞ := b.particles.factorial
  let Mf : ℝ≥0∞ := m.factorial
  let D : ℝ≥0∞ := (A.particles : ℝ≥0∞) / (volume : Measure (Torus b.side)) univ
  let Q := ∫⁻ ω, g ω ∂freePathLaw 1 b.side t
  let f := warmVisitorLegKernel b.side t g
  let F (i : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) :=
    ∫⁻ p, g (singleSegment (canonicalLoopHalfPath b T false (σ, p)) i) ∂fixedPermutationLoopMeasure b v t σ
  let L (p : Fin m × Equiv.Perm (Fin m)) :=
    ∫⁻ x : Torus b.side, ∫⁻ y : Torus b.side, openRootDensity A v t p.1 p.2 y x * f x y
  let S (τ : Equiv.Perm (Fin m)) := fixedPermutationLoopMeasure A v t τ univ * ∫⁻ x, f x x
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hf : Measurable (Function.uncurry f) := measurable_warmVisitorLegKernel b.side t hg
  have hCount : m + 1 = b.particles := Nat.sub_add_cancel hN
  have hProper := wholePeriod_sum_longBranches_le hCount (0 : Fin 1)
    (fun p ↦ F p.1.1 p.1.2) L (by
      intro a p
      rw [wholePeriodSpliceEquivAt_apply]
      let e := wholePeriodLabels hCount a
      let σ := wholePeriodSplicePermutation (k := 0) e p.2 p.1
      change F (a 0) σ ≤ L p
      rw [← wholePeriodLabels_inr hCount a 0]
      exact (lintegral_fixedPermutationLoopMeasure_singleHalf_le_legKernel b v T e σ hg).trans_eq
        (lintegral_warmVisitorLeg_splice_eq_openRoot b v ht e p.2 p.1 hf))
  have hClosed (i : Fin b.particles) :
      (∑ σ : {σ : Equiv.Perm (Fin b.particles) // rootedCycleLength σ i = 1}, F i σ.1) ≤ ∑ τ, S τ := by
    have h := sum_rootedCycle_at_length_le_bathFunctional i 0 (F i) S (by
      intro l π
      let τ := (rootedTailBathIndexEquiv l).symm.permCongr π
      let e := rootedTailLabelEquiv l
      rw [← rootedTail_loopPermutationOfBlocks_eq l π]
      have hi : e (.inr 0) = i := rootedTailLabelEquiv_root l
      have hRot : finRotate 1 = (1 : Equiv.Perm (Fin 1)) := Subsingleton.elim _ _
      rw [hRot]
      let σ := loopPermutationOfBlocks e τ 1
      change F i σ ≤ S τ
      exact (congrArg (fun j ↦ F j σ) hi).symm.le.trans
        ((lintegral_fixedPermutationLoopMeasure_singleHalf_le_legKernel b v T e σ hg).trans_eq
          (lintegral_warmVisitorLeg_fixed_eq_closed b v ht e τ hf)))
    simpa only [Nat.descFactorial_zero, Nat.cast_one, one_mul] using h
  have hLongSum : (∑ p : Fin m × Equiv.Perm (Fin m), L p) ≤ Mf * Y * D * Q := by
    rw [Fintype.sum_prod_type]
    have h := sum_openBath_integrated_mark_le A v T hBath hf
    rw [lintegral_warmVisitorLegKernel_eq_freePathLaw b.side ht hg] at h
    exact h
  have hShortSum : (∑ τ, S τ) ≤ Mf * Y * (C * Q) := by
    simp only [S, ← Finset.sum_mul]
    rw [sum_bathLoopMass A v T]
    exact mul_le_mul' le_rfl (lintegral_warmVisitorLegKernel_diagonal_le_freePathLaw b.side ht hg hHeat)
  have hMf : Mf ≠ 0 := by dsimp [Mf]; positivity
  have hNf : Nf ≠ 0 := by dsimp [Nf]; positivity
  have hFactor : (b.particles : ℝ≥0∞) * Mf = Nf := by
    calc
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * Mf := by rw [hCount]
      _ = ((m + 1).factorial : ℝ≥0∞) := by rw [Nat.factorial_succ, Nat.cast_mul]
      _ = _ := by rw [hCount]
  have hProperBound := hProper.trans (mul_le_mul' le_rfl hLongSum)
  have hShortBound : Nf⁻¹ * (∑ i : Fin b.particles,
      ∑ σ : {σ : Equiv.Perm (Fin b.particles) // rootedCycleLength σ i = 1}, F i σ.1) ≤ Y * C * Q := by
    calc
      _ ≤ Nf⁻¹ * ((b.particles : ℝ≥0∞) * (Mf * Y * (C * Q))) := by
        apply mul_le_mul' le_rfl
        calc
          _ ≤ ∑ _ : Fin b.particles, Mf * Y * (C * Q) :=
            Finset.sum_le_sum fun i _ ↦ (hClosed i).trans hShortSum
          _ = _ := by simp
      _ = _ := by
        rw [show Nf⁻¹ * ((b.particles : ℝ≥0∞) * (Mf * Y * (C * Q))) =
          (Nf⁻¹ * ((b.particles : ℝ≥0∞) * Mf)) * (Y * C * Q) by ac_rfl, hFactor,
          ENNReal.inv_mul_cancel hNf (ENNReal.natCast_ne_top _), one_mul]
  rw [firstHalfFactorial_eq_sum_closedBranches b v T hg]
  change Z⁻¹ * Nf⁻¹ * (∑ i, ∑ σ, F i σ) ≤ Y / Z * (D + C) * Q
  rw [sum_closed_or_open_leg, mul_assoc, mul_add]
  apply (mul_le_mul' le_rfl (add_le_add hProperBound hShortBound)).trans_eq
  rw [show Mf⁻¹ * (Mf * Y * D * Q) = (Mf⁻¹ * Mf) * (Y * D * Q) by ac_rfl,
    ENNReal.inv_mul_cancel hMf (ENNReal.natCast_ne_top _), one_mul, div_eq_mul_inv]
  simp only [mul_add, add_mul]
  ac_rfl

end
end BoseEinstein
