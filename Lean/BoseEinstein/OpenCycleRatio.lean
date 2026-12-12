import BoseEinstein.OpenCycleBathBound
import BoseEinstein.RootedTailCoordinates

/-!
# The canonical open-cycle partition-ratio bound

At fixed length the ordered cycle labels contribute a descending
factorial. The bath permutation sum supplies its own partition function.
After the root sum, these factorials cancel those in the open-path law.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal Nat

noncomputable section

set_option maxHeartbeats 500000

private theorem sum_fixedPermutationLoopMeasure_univ (b : Box) (v : Interaction) (T : Temperature) :
    (∑ σ : Equiv.Perm (Fin b.particles), fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ univ) =
      (b.particles.factorial : ℝ≥0∞) * ENNReal.ofReal (interactionPartitionFunction b v T) := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  let d := (b.particles.factorial : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr (Nat.factorial_pos b.particles)
  let s := ∑ σ : Equiv.Perm (Fin b.particles), fixedPermutationLoopMeasure b v t σ univ
  have h : ENNReal.ofReal (interactionPartitionFunction b v T) = (ENNReal.ofReal d)⁻¹ * s := by
    rw [interactionPartitionFunction_eq_symmetrizedCycleTrace b v T, symmetrizedCycleTrace,
      ENNReal.ofReal_mul (inv_nonneg.mpr hd.le), ENNReal.ofReal_inv_of_pos hd]
    congr 1
    have hn (σ : Equiv.Perm (Fin b.particles)) : 0 ≤
        ∫ p, permutationLoopPair b v t σ p ∂EndpointVolume b :=
      integral_nonneg (fun p ↦ mul_nonneg (interactionKernel_nonneg b v t _)
        (interactionKernel_nonneg b v t _))
    rw [ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ hn σ)]
    exact Finset.sum_congr rfl (fun σ _ ↦ (fixedPermutationLoopMeasure_univ b v ht σ).symm)
  rw [← ENNReal.ofReal_natCast, h, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top, one_mul]

theorem sum_rootedCycle_at_length_le (b : Box) (v : Interaction) (T : Temperature)
    (root : Fin b.particles) (n : ℕ) (hn : n + 1 ≤ b.particles)
    (F : Equiv.Perm (Fin b.particles) → ℝ≥0∞) (V : ℝ≥0∞)
    (hF : ∀ (σ : Equiv.Perm (Fin b.particles))
      (e : Fin (b.particles - (n + 1)) ⊕ Fin (n + 1) ≃ Fin b.particles),
      e (.inr 0) = root → ∀ (τ : Equiv.Perm (Fin (b.particles - (n + 1)))),
      (∀ i, σ (e (.inl i)) = e (.inl (τ i))) →
      (∀ i, σ (e (.inr i)) = e (.inr (finRotate (n + 1) i))) →
      F σ ≤ (fixedPermutationLoopMeasure (b.withParticles (b.particles - (n + 1))) v
        (T.val⁻¹ / 2) τ) univ * V) :
    (∑ σ : {σ : Equiv.Perm (Fin b.particles) // rootedCycleLength σ root = n + 1}, F σ.val) ≤
      (b.particles.pred.factorial : ℝ≥0∞) *
        (ENNReal.ofReal (interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T) * V) := by
  classical
  let t := T.val⁻¹ / 2
  let N := b.particles
  let A := b.withParticles (N - (n + 1))
  let L := RootedTail root (n + 1)
  let P (l : L) := Equiv.Perm {i : Fin N // i ∉ root :: l.val}
  let e := rootedPermutationTailEquiv root (Nat.zero_lt_succ n)
  let G (τ : Equiv.Perm (Fin (N - (n + 1)))) := (fixedPermutationLoopMeasure A v t τ) univ * V
  let R (l : L) := (rootedTailBathIndexEquiv l).symm.permCongr
  have hfac : (N - 1).descFactorial n * (N - (n + 1))! = (N - 1)! := by
    have hd : N - (n + 1) = N - 1 - n := by omega
    rw [hd, mul_comm]
    exact Nat.factorial_mul_descFactorial (by omega)
  have hfac' : ((N - 1).descFactorial n : ℝ≥0∞) * ((N - (n + 1))! : ℝ≥0∞) =
      ((N - 1)! : ℝ≥0∞) := by exact_mod_cast hfac
  calc
    _ = ∑ p : Sigma P, F (rootedCycleCombine ⟨p.1.val, p.1.property.1, p.2⟩) := by
      refine (e.symm.sum_comp (fun σ ↦ F σ.val)).symm.trans ?_
      apply Finset.sum_congr rfl
      rintro ⟨l, π⟩ _
      exact congrArg F (rootedPermutationTailEquiv_symm_val root (Nat.zero_lt_succ n) l π)
    _ = ∑ l : L, ∑ π : P l, F (rootedCycleCombine ⟨l.val, l.property.1, π⟩) :=
      Fintype.sum_sigma' (fun (l : L) (π : P l) ↦ F (rootedCycleCombine ⟨l.val, l.property.1, π⟩))
    _ ≤ ∑ l : L, ∑ π : P l, G (R l π) := by
      apply Finset.sum_le_sum
      intro l _
      apply Finset.sum_le_sum
      intro π _
      exact hF (rootedCycleCombine ⟨l.val, l.property.1, π⟩)
        (rootedTailLabelEquiv l) (rootedTailLabelEquiv_root l) (R l π)
        (rootedTailLabelEquiv_bath_apply l π) (rootedTailLabelEquiv_cycle_apply l π)
    _ = ∑ _l : L, ∑ τ : Equiv.Perm (Fin (N - (n + 1))), G τ :=
      Finset.sum_congr rfl (fun l _ ↦ (R l).sum_comp G)
    _ = ((N - 1).descFactorial n : ℝ≥0∞) *
        (((N - (n + 1))! : ℝ≥0∞) * ENNReal.ofReal (interactionPartitionFunction A v T) * V) := by
      have hS : (∑ τ : Equiv.Perm (Fin (N - (n + 1))), G τ) =
          (((N - (n + 1))! : ℝ≥0∞) * ENNReal.ofReal (interactionPartitionFunction A v T)) * V := by
        unfold G
        rw [← Finset.sum_mul]
        exact congrArg (fun x : ℝ≥0∞ ↦ x * V) (sum_fixedPermutationLoopMeasure_univ A v T)
      rw [hS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_rootedTail, Nat.add_sub_cancel]
    _ = _ := by
      change _ = ((N - 1)! : ℝ≥0∞) * (ENNReal.ofReal (interactionPartitionFunction A v T) * V)
      rw [← hfac']
      ac_rfl

private theorem sum_openRootMass_at_length_le (b : Box) (v : Interaction) (T : Temperature)
    (root : Fin b.particles) (n : ℕ) (hn : n + 1 ≤ b.particles) :
    (∑ σ : {σ : Equiv.Perm (Fin b.particles) // rootedCycleLength σ root = n + 1},
      openRootMass b v (T.val⁻¹ / 2) root σ.val) ≤
      (b.particles.pred.factorial : ℝ≥0∞) *
        (ENNReal.ofReal (interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T) *
          (volume : Measure (Torus b.side)) univ) :=
  sum_rootedCycle_at_length_le b v T root n hn (openRootMass b v (T.val⁻¹ / 2) root) _
    (fun σ e hr τ hb hc ↦ openRootMass_le_bath b v
      (div_pos (inv_pos.mpr T.property) (by positivity)) root σ e hr τ hb hc)

theorem sum_rootedPermutations_by_length {N : ℕ} (root : Fin N)
    (F : Equiv.Perm (Fin N) → ℝ≥0∞) :
    (∑ σ : Equiv.Perm (Fin N), F σ) =
      ∑ k : Fin N, ∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ root = k.val + 1}, F σ.val := by
  let a (σ : Equiv.Perm (Fin N)) : Fin N := ⟨rootedCycleLength σ root - 1, by
    have h₁ := rootedCycleLength_pos σ root
    have h₂ := rootedCycleLength_le σ root
    omega⟩
  let e := Equiv.sigmaFiberEquiv a
  calc
    _ = ∑ p : Σ k : Fin N, {σ : Equiv.Perm (Fin N) // a σ = k}, F p.2.val :=
      (e.sum_comp F).symm
    _ = ∑ k : Fin N, ∑ σ : {σ : Equiv.Perm (Fin N) // a σ = k}, F σ.val :=
      Fintype.sum_sigma' (fun (k : Fin N) (σ : {σ : Equiv.Perm (Fin N) // a σ = k}) ↦ F σ.val)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      have hI (σ : Equiv.Perm (Fin N)) : a σ = k ↔ rootedCycleLength σ root = k.val + 1 := by
        rw [← Fin.val_inj]
        change rootedCycleLength σ root - 1 = k.val ↔ _
        have h := rootedCycleLength_pos σ root
        omega
      let I : {σ : Equiv.Perm (Fin N) // a σ = k} ≃
          {σ : Equiv.Perm (Fin N) // rootedCycleLength σ root = k.val + 1} :=
        (Equiv.refl (Equiv.Perm (Fin N))).subtypeEquiv hI
      exact I.sum_comp (fun σ ↦ F σ.val)

private theorem torus_volume_univ (b : Box) :
    (volume : Measure (Torus b.side)) univ = ENNReal.ofReal b.volume := by
  let e := MeasurableEquiv.funUnique (Fin 1) (Torus b.side)
  have h := congrArg (fun μ : Measure (Torus b.side) ↦ μ univ)
    (volume_preserving_funUnique (Fin 1) (Torus b.side)).map_eq
  rw [Measure.map_apply e.measurable MeasurableSet.univ, preimage_univ] at h
  have hConf : (volume : Measure (Fin 1 → Torus b.side)) univ = ENNReal.ofReal (b.volume ^ 1) :=
    configuration_volume_univ (b.withParticles 1)
  exact h.symm.trans (hConf.trans (by rw [pow_one]))

/-- Integrated upper bound of the open-cycle expansion. It is uniform in
the observed momentum and uses the physical interacting partition functions. -/
theorem canonicalModeMean_mul_partition_le_sum_partitions
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    (root : Fin b.particles) (q : Mode) :
    ENNReal.ofReal (interactionPartitionFunction b v T) *
      (∫⁻ n, ENNReal.ofReal (n.counts q : ℝ) ∂
        (canonicalOccupationLaw v b T : Measure (Occupation b.particles))) ≤
      ∑ k : Fin b.particles, ENNReal.ofReal
        (interactionPartitionFunction (b.withParticles (b.particles - (k.val + 1))) v T) := by
  let N := b.particles
  let S (k : Fin N) := ENNReal.ofReal (interactionPartitionFunction (b.withParticles (N - (k.val + 1))) v T)
  let V := ENNReal.ofReal b.volume
  let W := (N.factorial : ℝ≥0∞)
  let A := (N.pred.factorial : ℝ≥0∞)
  have hV₀ : V ≠ 0 := (ENNReal.ofReal_pos.mpr b.volume_pos).ne'
  have hVt : V ≠ ∞ := ENNReal.ofReal_ne_top
  have hW₀ : W ≠ 0 := by
    change (N.factorial : ℝ≥0∞) ≠ 0
    exact_mod_cast (Nat.factorial_pos N).ne'
  have hWt : W ≠ ∞ := ENNReal.natCast_ne_top _
  have hNp : 0 < N := Nat.zero_lt_of_lt root.isLt
  have hW : (N : ℝ≥0∞) * A = W := by
    have h := Nat.factorial_succ N.pred
    rw [show N.pred + 1 = N from Nat.succ_pred_eq_of_pos hNp] at h
    change (N : ℝ≥0∞) * (N.pred.factorial : ℝ≥0∞) = (N.factorial : ℝ≥0∞)
    exact_mod_cast h.symm
  have hCoeff : ENNReal.ofReal ((N.factorial : ℝ)⁻¹) = W⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.factorial_pos N), ENNReal.ofReal_natCast]
  have hSrc := canonicalModeMean_mul_partition_le_openRootMass b v T hZ root q
  refine hSrc.trans ?_
  rw [hCoeff, ENNReal.ofReal_inv_of_pos b.volume_pos]
  change (W⁻¹ * V⁻¹) * (∑ i : Fin N, ∑ σ : Equiv.Perm (Fin N),
    openRootMass b v (T.val⁻¹ / 2) i σ) ≤ ∑ k : Fin N, S k
  calc
    _ ≤ (W⁻¹ * V⁻¹) * ∑ _i : Fin N, ∑ k : Fin N, A * (S k * V) := by
      apply mul_le_mul_of_nonneg_left _ zero_le
      apply Finset.sum_le_sum
      intro i _
      rw [sum_rootedPermutations_by_length i]
      apply Finset.sum_le_sum
      intro k _
      simpa only [S, A, V, torus_volume_univ] using
        sum_openRootMass_at_length_le b v T i k.val k.isLt
    _ = _ := by
      have hS (k : Fin N) : A * (S k * V) = (A * V) * S k := by ac_rfl
      simp only [hS, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      calc
        _ = ((W⁻¹ * ((N : ℝ≥0∞) * A)) * (V⁻¹ * V)) * ∑ k : Fin N, S k := by ac_rfl
        _ = _ := by rw [hW, ENNReal.inv_mul_cancel hW₀ hWt, ENNReal.inv_mul_cancel hV₀ hVt, one_mul, one_mul]


end
end BoseEinstein
