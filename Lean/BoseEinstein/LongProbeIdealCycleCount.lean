import BoseEinstein.LongProbePhysicalNumberRatio
import BoseEinstein.LongPathLowerBoundFreeCycles
import BoseEinstein.CanonicalShortProbeFreeCycleFactorization

/-! Exact positive-length cycle counts under the massive ideal path law. -/

namespace BoseEinstein

open Classical MeasureTheory ProbabilityTheory Set
open OAI.HardSphere
open scoped ENNReal NNReal
open private card_exactLengthLabels from BoseEinstein.LongProbePhysicalNumberRatio
open private canonicalCycleLabels_eq_of_sameCycle from BoseEinstein.CanonicalShortProbeCycleExpansion
open private freePermutationLoopMeasure_empty_univ from BoseEinstein.CanonicalShortProbeFreeCycleFactorization

noncomputable section

set_option maxHeartbeats 850000 in
private theorem exactLengthCount_rootedCycleCombine {N n : ℕ} {root : Fin N}
    (l : RootedTail root (n + 1)) (π : Equiv.Perm {i : Fin N // i ∉ root :: l.val}) :
    (canonicalFullCycleType (rootedCycleCombine ⟨l.val, l.property.1, π⟩)).count (n + 1) =
      (canonicalFullCycleType ((rootedTailBathIndexEquiv l).symm.permCongr π)).count (n + 1) + 1 := by
  let σ := rootedCycleCombine ⟨l.val, l.property.1, π⟩
  let τ := (rootedTailBathIndexEquiv l).symm.permCongr π
  let e := rootedTailLabelEquiv l
  let k := n + 1
  have hlen : rootedCycleLength σ root = k := by
    change (rootedCycleWord σ root).length = n + 1
    have hl : l.val.length = n := by simpa only [Nat.add_sub_cancel] using l.property.2
    rw [rootedCycleWord_combine, List.length_cons, hl]
  have hright (i : Fin k) : rootedCycleLength σ (e (.inr i)) = k := by
    have h := congrArg Finset.card (canonicalCycleLabels_eq_of_sameCycle (rootedTail_sameCycle_inr l π i))
    rwa [canonicalCycleLabels, canonicalCycleLabels, ← rootedCycleLength_eq_card_sameCycle,
      ← rootedCycleLength_eq_card_sameCycle, hlen, eq_comm] at h
  have hleft (i : Fin (N - k)) : rootedCycleLength σ (e (.inl i)) = rootedCycleLength τ i := by
    have hperm : loopPermutationOfBlocks e τ (finRotate k) = σ := rootedTail_loopPermutationOfBlocks_eq l π
    rw [← hperm]
    exact rootedCycleLength_loopPermutationOfBlocks_inl e τ (finRotate k) i
  have H {M : ℕ} (ρ : Equiv.Perm (Fin M)) :
      (∑ i : Fin M, if rootedCycleLength ρ i = k then (1 : ℕ) else 0) = k * (canonicalFullCycleType ρ).count k := by
    rw [← Finset.card_filter, card_exactLengthLabels]
  let f (i : Fin N) := if rootedCycleLength σ i = k then (1 : ℕ) else 0
  have hsplit := e.sum_comp f
  rw [Fintype.sum_sum_type] at hsplit
  have hcount : k * ((canonicalFullCycleType τ).count k + 1) = k * (canonicalFullCycleType σ).count k := by
    rw [Nat.mul_add, Nat.mul_one]
    simp only [f, hleft, hright, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, H] at hsplit
    exact hsplit
  exact (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hcount).symm

private theorem freeLoopMass_rootedCycleCombine (b : Box) (T : Temperature) {n : ℕ} {root : Fin b.particles}
    (l : RootedTail root (n + 1)) (π : Equiv.Perm {i : Fin b.particles // i ∉ root :: l.val}) :
    freePermutationLoopMeasure b (T.val⁻¹ / 2) (rootedCycleCombine ⟨l.val, l.property.1, π⟩) univ =
      freePermutationLoopMeasure (b.withParticles (b.particles - (n + 1))) (T.val⁻¹ / 2)
        ((rootedTailBathIndexEquiv l).symm.permCongr π) univ *
          (ENNReal.ofReal b.volume * freeTorusHeatKernel b.side ((n + 1 : ℕ) * T.val⁻¹) 0 0) := by
  let t := T.val⁻¹ / 2
  let e := rootedTailLabelEquiv l
  let σ := rootedCycleCombine ⟨l.val, l.property.1, π⟩
  let τ := (rootedTailBathIndexEquiv l).symm.permCongr π
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have h := lintegral_freePermutationLoopMeasure_prod_test b t e σ τ (finRotate (n + 1))
    (rootedTailLabelEquiv_bath_apply l π) (rootedTailLabelEquiv_cycle_apply l π)
    (fun _ ↦ 1) (fun _ ↦ 1) measurable_const measurable_const
  have htime : 2 * t = T.val⁻¹ := by dsimp only [t]; ring
  simp only [mul_one, lintegral_const, one_mul, freePermutationLoopMeasure_finRotate_univ b ht n, htime] at h
  exact h

private theorem sum_rootedCycle_at_length_eq_bathFunctional {N : ℕ} (root : Fin N) (n : ℕ)
    (F : Equiv.Perm (Fin N) → ℝ≥0∞) (G : Equiv.Perm (Fin (N - (n + 1))) → ℝ≥0∞)
    (hF : ∀ (l : RootedTail root (n + 1)) (π : Equiv.Perm {i : Fin N // i ∉ root :: l.val}),
      F (rootedCycleCombine ⟨l.val, l.property.1, π⟩) = G ((rootedTailBathIndexEquiv l).symm.permCongr π)) :
    (∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ root = n + 1}, F σ.val) =
      ((N - 1).descFactorial n : ℝ≥0∞) * ∑ τ, G τ := by
  let L := RootedTail root (n + 1)
  let P (l : L) := Equiv.Perm {i : Fin N // i ∉ root :: l.val}
  let e := rootedPermutationTailEquiv root (Nat.zero_lt_succ n)
  calc
    _ = ∑ p : Sigma P, F (rootedCycleCombine ⟨p.1.val, p.1.property.1, p.2⟩) := by
      refine (e.symm.sum_comp (fun σ ↦ F σ.val)).symm.trans ?_
      apply Finset.sum_congr rfl
      rintro ⟨l, π⟩ _
      exact congrArg F (rootedPermutationTailEquiv_symm_val root (Nat.zero_lt_succ n) l π)
    _ = ∑ l : L, ∑ π : P l, F (rootedCycleCombine ⟨l.val, l.property.1, π⟩) :=
      Fintype.sum_sigma' (fun (l : L) (π : P l) ↦ F (rootedCycleCombine ⟨l.val, l.property.1, π⟩))
    _ = ∑ _l : L, ∑ τ, G τ := by
      simp_rw [hF]
      exact Finset.sum_congr rfl fun l _ ↦ ((rootedTailBathIndexEquiv l).symm.permCongr).sum_comp G
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_rootedTail, Nat.add_sub_cancel]

/-- The unnormalized atom of the ideal length-`k` cycle count at fixed
particle number, after integrating out all path coordinates. -/
def longProbe_freeCycleCountSectorAtom (b : Box) (T : Temperature) (k count : ℕ) : ℝ≥0∞ :=
  (b.particles.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin b.particles),
    if (canonicalFullCycleType σ).count k = count then freePermutationLoopMeasure b (T.val⁻¹ / 2) σ univ else 0

/-- The exact one-cycle insertion and deletion identity in the ideal
sector. The factor `count + 1` counts which of the equal-length cycles
was removed. -/
theorem longProbe_freeCycleCountSectorAtom_succ (b : Box) (T : Temperature) (n count : ℕ)
    (hn : n + 1 ≤ b.particles) :
    ((count + 1 : ℕ) : ℝ≥0∞) * longProbe_freeCycleCountSectorAtom b T (n + 1) (count + 1) =
      ENNReal.ofReal (longProbe_freeCycleCoefficient b T (n + 1)) *
        longProbe_freeCycleCountSectorAtom (b.withParticles (b.particles - (n + 1))) T (n + 1) count := by
  let N := b.particles
  let k := n + 1
  let A := b.withParticles (N - k)
  let t := T.val⁻¹ / 2
  let K := freeTorusHeatKernel b.side (k * T.val⁻¹) 0 0
  let V := ENNReal.ofReal b.volume * K
  let F (σ : Equiv.Perm (Fin N)) :=
    if (canonicalFullCycleType σ).count k = count + 1 then freePermutationLoopMeasure b t σ univ else 0
  let G (τ : Equiv.Perm (Fin (N - k))) :=
    if (canonicalFullCycleType τ).count k = count then freePermutationLoopMeasure A t τ univ else 0
  have hroot (i : Fin N) : (∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ i = k}, F σ.val) =
      ((N - 1).descFactorial n : ℝ≥0∞) * ((∑ τ, G τ) * V) := by
    rw [Finset.sum_mul]
    exact sum_rootedCycle_at_length_eq_bathFunctional i n F (fun τ ↦ G τ * V) fun l π ↦ by
      have hcount : (canonicalFullCycleType (rootedCycleCombine ⟨l.val, l.property.1, π⟩)).count k =
          (canonicalFullCycleType ((rootedTailBathIndexEquiv l).symm.permCongr π)).count k + 1 :=
        exactLengthCount_rootedCycleCombine l π
      simp only [F, G, hcount, Nat.add_right_cancel_iff]
      split_ifs
      · exact freeLoopMass_rootedCycleCombine b T l π
      · rw [zero_mul]
  have hsum : (∑ i : Fin N, ∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ i = k}, F σ.val) =
      (k : ℝ≥0∞) * ((count + 1 : ℕ) : ℝ≥0∞) * ∑ σ, F σ := by
    have hfilter (i : Fin N) : (∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ i = k}, F σ.val) =
        ∑ σ : Equiv.Perm (Fin N), if rootedCycleLength σ i = k then F σ else 0 := by
      let s := Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ rootedCycleLength σ i = k)
      calc
        _ = ∑ σ ∈ s, F σ := (Finset.sum_subtype s (by simp [s]) F).symm
        _ = _ := Finset.sum_filter _ _
    simp_rw [hfilter]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_exactLengthLabels, Nat.cast_mul]
    by_cases hσ : (canonicalFullCycleType σ).count k = count + 1
    · rw [hσ]
    · simp only [F, hσ, ite_false, mul_zero]
  have hfac : N * (N - 1).descFactorial n * (N - k).factorial = N.factorial := by
    rw [mul_assoc, show N - k = N - 1 - n by dsimp only [k]; omega,
      mul_comm ((N - 1).descFactorial n), Nat.factorial_mul_descFactorial (by omega)]
    have hN : N - 1 + 1 = N := by omega
    exact hN ▸ (Nat.factorial_succ (N - 1)).symm
  have hfac' : (N : ℝ≥0∞) * ((N - 1).descFactorial n : ℝ≥0∞) * ((N - k).factorial : ℝ≥0∞) =
      (N.factorial : ℝ≥0∞) := by exact_mod_cast hfac
  have hsum' := hsum.symm
  simp_rw [hroot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum'
  have hK : K ≠ ∞ := freeTorusHeatKernel_ne_top b.side (mul_pos (by positivity) (inv_pos.mpr T.property)) 0 0
  have hcoef : ENNReal.ofReal (longProbe_freeCycleCoefficient b T k) = V * (k : ℝ≥0∞)⁻¹ := by
    unfold longProbe_freeCycleCoefficient
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul b.volume_pos.le,
      ENNReal.ofReal_toReal hK, ENNReal.ofReal_natCast, div_eq_mul_inv]
  change ((count + 1 : ℕ) : ℝ≥0∞) * ((N.factorial : ℝ≥0∞)⁻¹ * ∑ σ, F σ) =
    ENNReal.ofReal (longProbe_freeCycleCoefficient b T k) * (((N - k).factorial : ℝ≥0∞)⁻¹ * ∑ τ, G τ)
  rw [hcoef]
  have hk : (k : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞) = 1 := ENNReal.inv_mul_cancel (by positivity) (by simp)
  have hm : ((N - k).factorial : ℝ≥0∞) * ((N - k).factorial : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by positivity) (by simp)
  have hN : (N.factorial : ℝ≥0∞)⁻¹ * (N.factorial : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel (by positivity) (by simp)
  calc
    _ = ((N.factorial : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞)⁻¹) *
        ((k : ℝ≥0∞) * ((count + 1 : ℕ) : ℝ≥0∞) * ∑ σ, F σ) := by
      calc
        _ = ((k : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞)) *
            (((count + 1 : ℕ) : ℝ≥0∞) * ((N.factorial : ℝ≥0∞)⁻¹ * ∑ σ, F σ)) := by rw [hk, one_mul]
        _ = _ := by ac_rfl
    _ = ((N.factorial : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞)⁻¹) *
        ((N : ℝ≥0∞) * ((N - 1).descFactorial n : ℝ≥0∞) * ((N - k).factorial : ℝ≥0∞) *
          ((N - k).factorial : ℝ≥0∞)⁻¹ * (∑ τ, G τ) * V) := by
      rw [hsum', mul_assoc (_ * _) ((N - k).factorial : ℝ≥0∞) _, hm, mul_one]
      simp only [mul_assoc]
    _ = _ := by
      rw [hfac']
      calc
        _ = ((N.factorial : ℝ≥0∞)⁻¹ * (N.factorial : ℝ≥0∞)) *
            (V * (k : ℝ≥0∞)⁻¹ * (((N - k).factorial : ℝ≥0∞)⁻¹ * ∑ τ, G τ)) := by ac_rfl
        _ = _ := by rw [hN, one_mul]

private theorem longProbe_freeCycleCountSectorAtom_succ_eq_zero (b : Box) (T : Temperature)
    {k : ℕ} (hk : b.particles < k) (count : ℕ) : longProbe_freeCycleCountSectorAtom b T k (count + 1) = 0 := by
  unfold longProbe_freeCycleCountSectorAtom
  suffices hsum : (∑ σ : Equiv.Perm (Fin b.particles),
      if (canonicalFullCycleType σ).count k = count + 1 then freePermutationLoopMeasure b (T.val⁻¹ / 2) σ univ else 0) = 0 by
    rw [hsum, mul_zero]
  apply Finset.sum_eq_zero
  intro σ _
  have hlabels : (Finset.univ.filter fun i ↦ rootedCycleLength σ i = k) = ∅ :=
    Finset.filter_false_of_mem fun i _ hi ↦ (not_le_of_gt hk) (hi ▸ rootedCycleLength_le σ i)
  have hcount := card_exactLengthLabels σ k
  rw [hlabels, Finset.card_empty] at hcount
  obtain hopen | hcount := Nat.mul_eq_zero.mp hcount.symm
  · omega
  · simp only [hcount, Nat.zero_ne_add_one, ite_false]

private theorem longProbe_idealMassiveCycleCountMass_atom (b : Box) (T : Temperature)
    (mass : ℝ) (k count : ℕ) : longProbe_idealMassiveCycleCountMass b T mass k {count} =
      ∑' j : ℕ, ENNReal.ofReal (Real.exp (-mass * j)) * longProbe_freeCycleCountSectorAtom (b.withParticles j) T k count := by
  rw [longProbe_idealMassiveCycleCountMass, Measure.sum_apply _ (measurableSet_singleton _)]
  apply tsum_congr
  intro j
  simp only [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul,
    longProbe_freeCycleCountSectorAtom, mul_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro σ _
  rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
  by_cases h : (canonicalFullCycleType σ).count k = count
  · simp only [h, Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one, ite_true]
  · have hnot : (canonicalFullCycleType σ).count k ∉ ({count} : Set ℕ) := h
    simp only [h, Set.indicator_of_notMem hnot, mul_zero, ite_false]

set_option maxHeartbeats 900000 in
/-- The unnormalized atoms of the physical ideal massive law obey the
Poisson recurrence. The fugacity for the removed cycle is exactly
`exp (-mass * k)`. -/
theorem longProbe_idealMassiveCycleCountMass_succ (b : Box) (T : Temperature)
    (mass : ℝ) (n count : ℕ) :
    ((count + 1 : ℕ) : ℝ≥0∞) * longProbe_idealMassiveCycleCountMass b T mass (n + 1) {count + 1} =
      ENNReal.ofReal (longProbe_freeCycleCoefficient b T (n + 1) * Real.exp (-mass * (n + 1 : ℕ))) *
        longProbe_idealMassiveCycleCountMass b T mass (n + 1) {count} := by
  let k := n + 1
  let c := longProbe_freeCycleCoefficient b T k
  let F (j q : ℕ) := ENNReal.ofReal (Real.exp (-mass * j)) * longProbe_freeCycleCountSectorAtom (b.withParticles j) T k q
  have hzero : (∑ j ∈ Finset.range k, F j (count + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : (b.withParticles j).particles < k := Finset.mem_range.mp hj
    simp only [F, longProbe_freeCycleCountSectorAtom_succ_eq_zero _ _ hj', mul_zero]
  have hshift : (∑' j, F j (count + 1)) = ∑' j, F (j + k) (count + 1) := by
    have hsum : HasSum (fun j ↦ F (j + k) (count + 1)) (∑' j, F (j + k) (count + 1)) := ENNReal.summable.hasSum
    have h := (HasSum.sum_range_add (f := fun j : ℕ ↦ F j (count + 1)) (k := k) hsum).tsum_eq
    rwa [hzero, zero_add] at h
  rw [longProbe_idealMassiveCycleCountMass_atom b T mass k (count + 1),
    longProbe_idealMassiveCycleCountMass_atom b T mass k count]
  change ((count + 1 : ℕ) : ℝ≥0∞) * (∑' j, F j (count + 1)) =
    ENNReal.ofReal (c * Real.exp (-mass * k)) * (∑' j, F j count)
  rw [hshift, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  have hc : 0 ≤ c := div_nonneg (mul_nonneg b.volume_pos.le ENNReal.toReal_nonneg) (Nat.cast_nonneg _)
  have hsector := longProbe_freeCycleCountSectorAtom_succ (b.withParticles (j + k)) T n count (by change k ≤ j + k; omega)
  change _ = ENNReal.ofReal c * longProbe_freeCycleCountSectorAtom (b.withParticles (j + k - k)) T k count at hsector
  rw [Nat.add_sub_cancel] at hsector
  have hmass : ENNReal.ofReal (Real.exp (-mass * (j + k : ℕ))) =
      ENNReal.ofReal (Real.exp (-mass * j)) * ENNReal.ofReal (Real.exp (-mass * k)) := by
    rw [Nat.cast_add, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  dsimp only [F]
  rw [hmass, ENNReal.ofReal_mul hc]
  calc
    _ = (ENNReal.ofReal (Real.exp (-mass * j)) * ENNReal.ofReal (Real.exp (-mass * k))) *
        (((count + 1 : ℕ) : ℝ≥0∞) * longProbe_freeCycleCountSectorAtom (b.withParticles (j + k)) T k (count + 1)) := by ac_rfl
    _ = _ := by rw [hsector]; ac_rfl

private theorem eq_poissonMeasure_of_atom_succ (P : Measure ℕ) [IsProbabilityMeasure P] (rate : ℝ≥0)
    (hP : ∀ q : ℕ, ((q + 1 : ℕ) : ℝ≥0∞) * P {q + 1} = (rate : ℝ≥0∞) * P {q}) :
    P = poissonMeasure rate := by
  let Q := poissonMeasure rate
  let _ : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (poissonMeasure rate))
  have hQ (q : ℕ) : ((q + 1 : ℕ) : ℝ≥0∞) * Q {q + 1} = (rate : ℝ≥0∞) * Q {q} := by
    change _ * poissonMeasure rate {q + 1} = _ * poissonMeasure rate {q}
    rw [poissonMeasure_singleton, poissonMeasure_singleton, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul rate.coe_nonneg]
    congr 1
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hq : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  let a := P {0} / Q {0}
  have hQ₀ : Q {0} ≠ 0 := by
    change poissonMeasure rate {0} ≠ 0
    rw [poissonMeasure_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hscale (q : ℕ) : P {q} = a * Q {q} := by
    induction q with
    | zero =>
      dsimp only [a]
      rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hQ₀ (measure_ne_top Q _), mul_one]
    | succ q ih =>
      apply (ENNReal.mul_right_inj (a := ((q + 1 : ℕ) : ℝ≥0∞)) (by positivity) (ENNReal.natCast_ne_top _)).mp
      calc
        _ = (rate : ℝ≥0∞) * P {q} := hP q
        _ = a * (((q + 1 : ℕ) : ℝ≥0∞) * Q {q + 1}) := by rw [ih, hQ]; ac_rfl
        _ = _ := by ac_rfl
  have hmeasure : P = a • Q := Measure.ext_of_singleton hscale
  have ha := congrArg (fun M : Measure ℕ ↦ M univ) hmeasure
  rw [measure_univ, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] at ha
  rwa [← ha, one_smul] at hmeasure

/-- The vacuum sector gives unit mass to the grand partition function. -/
theorem one_le_longProbe_idealMassivePartition (b : Box) (T : Temperature) (mass : ℝ) (k : ℕ) :
    1 ≤ longProbe_idealMassivePartition b T mass k := by
  let F (j : ℕ) : Measure ℕ :=
    let B := b.withParticles j
    (ENNReal.ofReal (Real.exp (-mass * j)) * (j.factorial : ℝ≥0∞)⁻¹) •
      ∑ σ : Equiv.Perm (Fin j), freePermutationLoopMeasure B (T.val⁻¹ / 2) σ univ •
        Measure.dirac ((canonicalFullCycleType σ).count k)
  have h := Measure.le_sum F 0 univ
  change F 0 univ ≤ longProbe_idealMassivePartition b T mass k at h
  have h0 : F 0 univ = 1 := by
    have hFree (σ : Equiv.Perm (Fin 0)) : freePermutationLoopMeasure (b.withParticles 0) (T.val⁻¹ / 2) σ univ = 1 :=
      freePermutationLoopMeasure_empty_univ b.side (T.val⁻¹ / 2) σ
    simp [F, hFree]
  rwa [h0] at h

/-- For every positive length, the actual ideal massive grand-canonical
cycle count is Poisson, with rate given by its free heat trace and the
fugacity of the cycle. -/
theorem longProbe_idealMassiveCycleCountLaw_eq_poisson (b : Box) (T : Temperature) (mass : ℝ) (n : ℕ)
    (hZ : longProbe_idealMassivePartition b T mass (n + 1) ≠ 0)
    (hZtop : longProbe_idealMassivePartition b T mass (n + 1) ≠ ∞) :
    longProbe_idealMassiveCycleCountLaw b T mass (n + 1) = poissonMeasure
      (Real.toNNReal (longProbe_freeCycleCoefficient b T (n + 1) * Real.exp (-(mass * (n + 1 : ℕ))))) := by
  let Z := longProbe_idealMassivePartition b T mass (n + 1)
  let M := longProbe_idealMassiveCycleCountMass b T mass (n + 1)
  let P := longProbe_idealMassiveCycleCountLaw b T mass (n + 1)
  let rate := longProbe_freeCycleCoefficient b T (n + 1) * Real.exp (-(mass * (n + 1 : ℕ)))
  have hrate' : (Real.toNNReal rate : ℝ≥0∞) = ENNReal.ofReal rate := rfl
  let _ : IsProbabilityMeasure P := ⟨by
    change (Z⁻¹ • M) univ = 1
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hZ hZtop⟩
  apply eq_poissonMeasure_of_atom_succ P (Real.toNNReal rate)
  intro q
  change ((q + 1 : ℕ) : ℝ≥0∞) * (Z⁻¹ • M) {q + 1} = (Real.toNNReal rate : ℝ≥0∞) * (Z⁻¹ • M) {q}
  simp only [Measure.smul_apply, smul_eq_mul, hrate']
  have h := longProbe_idealMassiveCycleCountMass_succ b T mass n q
  rw [neg_mul] at h
  change ((q + 1 : ℕ) : ℝ≥0∞) * M {q + 1} = ENNReal.ofReal rate * M {q} at h
  calc
    _ = Z⁻¹ * (((q + 1 : ℕ) : ℝ≥0∞) * M {q + 1}) := by ac_rfl
    _ = _ := by rw [h]; ac_rfl

end
end BoseEinstein
