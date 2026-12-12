import BoseEinstein.CuttingRetainedDerivative
import BoseEinstein.BosonicInteraction

/-!
# Pair energy of the two cut factors

The intra-factor part of the physical pair energy is the sum of the
energies in the retained and discarded configurations. The identity
uses ordered pairs so it is independent of the label order of a cut.
-/

namespace BoseEinstein

noncomputable section

set_option maxHeartbeats 750000 in
/-- Reindex the branch pair energy as the sum of the two subsystem
pair energies. -/
theorem cuttingBranchPairEnergy_split (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) (X : Configuration ⟨n, b.side⟩)
    (Y : Configuration ⟨m, b.side⟩) :
    cuttingBranchPairEnergy b v (cuttingAssignment e) ((splitPi e.symm).symm (X, Y)) =
      v.pairEnergy ⟨n, b.side⟩ X + v.pairEnergy ⟨m, b.side⟩ Y := by
  cases v with
  | hardSphere a => simp only [cuttingBranchPairEnergy, Interaction.pairEnergy, add_zero]
  | bounded w =>
    classical
    let Z : Configuration b := (splitPi e.symm).symm (X, Y)
    let s := cuttingAssignment e
    let P (i j : Fin b.particles) := if s i = s j then w.periodize b.side (Z i - Z j) else 0
    let F (i j : Fin b.particles) := if i ≠ j then P i j else 0
    have hS (i j : Fin b.particles) : P i j = P j i := by
      have h := w.periodize_neg b.side (Z i - Z j)
      rw [neg_sub] at h
      by_cases hFlags : s i = s j
      · simp only [P, ite_eq_left hFlags, ite_eq_left hFlags.symm, h]
      · simp only [P, ite_eq_right hFlags, ite_eq_right (Ne.symm hFlags)]
    have hDouble : 2 * cuttingBranchPairEnergy b (.bounded w) s Z = ∑ i, ∑ j, F i j :=
      twice_sum_unordered P hS
    have hIndex : (∑ i, ∑ j, F i j) = ∑ i : Fin n ⊕ Fin m, ∑ j : Fin n ⊕ Fin m, F (e.symm i) (e.symm j) := by
      calc
        _ = ∑ i : Fin b.particles, ∑ j : Fin n ⊕ Fin m, F i (e.symm j) :=
          Finset.sum_congr rfl (fun i _ ↦ (Equiv.sum_comp e.symm (F i)).symm)
        _ = _ := (Equiv.sum_comp e.symm (fun i ↦ ∑ j : Fin n ⊕ Fin m, F i (e.symm j))).symm
    have hLL (i j : Fin n) : F (e.symm (.inl i)) (e.symm (.inl j)) =
        if i ≠ j then w.periodize b.side (X i - X j) else 0 := by
      have hNe : e.symm (.inl i) ≠ e.symm (.inl j) ↔ i ≠ j :=
        not_congr ⟨fun h ↦ Sum.inl.inj (e.symm.injective h), fun h ↦ congrArg (fun k ↦ e.symm (.inl k)) h⟩
      simp only [F, P, s, Z, cuttingAssignment, Equiv.apply_symm_apply, Sum.elim_inl,
        splitCut_symm_apply, ite_true, hNe]
    have hRR (i j : Fin m) : F (e.symm (.inr i)) (e.symm (.inr j)) =
        if i ≠ j then w.periodize b.side (Y i - Y j) else 0 := by
      have hNe : e.symm (.inr i) ≠ e.symm (.inr j) ↔ i ≠ j :=
        not_congr ⟨fun h ↦ Sum.inr.inj (e.symm.injective h), fun h ↦ congrArg (fun k ↦ e.symm (.inr k)) h⟩
      simp only [F, P, s, Z, cuttingAssignment, Equiv.apply_symm_apply, Sum.elim_inr,
        splitCut_symm_apply, ite_true, hNe]
    have hLR (i : Fin n) (j : Fin m) : F (e.symm (.inl i)) (e.symm (.inr j)) = 0 := by
      simp only [F, P, s, cuttingAssignment, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr,
        Bool.true_eq_false, ite_false, ite_self]
    have hRL (i : Fin m) (j : Fin n) : F (e.symm (.inr i)) (e.symm (.inl j)) = 0 := by
      simp only [F, P, s, cuttingAssignment, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr,
        Bool.false_eq_true, ite_false, ite_self]
    rw [hIndex, Fintype.sum_sum_type] at hDouble
    simp_rw [Fintype.sum_sum_type, hLL, hLR, hRL, hRR, Finset.sum_const_zero, add_zero, zero_add] at hDouble
    have hA := twice_boundedPairEnergy ⟨n, b.side⟩ w X
    have hD := twice_boundedPairEnergy ⟨m, b.side⟩ w Y
    change cuttingBranchPairEnergy b (.bounded w) s Z = _
    linarith

end
end BoseEinstein
