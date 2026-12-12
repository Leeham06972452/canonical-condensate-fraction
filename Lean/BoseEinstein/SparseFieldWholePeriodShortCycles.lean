import BoseEinstein.SparseFieldWholePeriodShortBranches

/-! Exact bath weight for each closed short cycle in the signed field. -/
namespace BoseEinstein

open Filter MeasureTheory Set Function
open OAI.HardSphere
open scoped ENNReal

open private wholePeriod_closedFieldBranch_le_closedBath wholePeriodClosedFieldBranchMass_sum
  from BoseEinstein.SparseFieldWholePeriodShortBranches
open private sum_ite_subtype from BoseEinstein.CanonicalTerminalDistinctCycleKernels

noncomputable section

set_option maxHeartbeats 1700000 in
/-- Each short cycle has the exact static-field partition of its remaining
bath and the tested field-weighted free return of the deleted cycle. -/
theorem wholePeriod_shortFieldBranches_length_le (b : Box) (v : Interaction) (T : Temperature)
    (n : ℕ) (hn : n + 1 ≤ b.particles)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    {f : Torus b.side → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞)
    (hHeat : ∀ {s : ℝ}, 0 < s → s ≤ (n + 1 : ℕ) * T.val⁻¹ → ∀ x y,
      wholePeriodOneParticleFieldKernel b.side s w (x, y) ≤ c * freeTorusHeatKernel b.side s x y) :
    let B := b.withParticles (b.particles - (n + 1))
    let t := T.val⁻¹ / 2
    let Z := canonicalStaticFieldLoopMeasure B v T w (-1) univ
    (b.particles.factorial : ℝ≥0∞)⁻¹ *
      (∑ p : {p : Fin b.particles × Equiv.Perm (Fin b.particles) // rootedCycleLength p.2 p.1 = n + 1},
        wholePeriodClosedFieldBranch b v t w p.val.1 p.val.2 f) ≤
      Z * ((c * c * freeTorusHeatKernel b.side ((n + 1 : ℕ) * T.val⁻¹) 0 0) * ∫⁻ x, f x) := by
  classical
  intro B t Z
  let N := b.particles
  let R := (c * c * freeTorusHeatKernel b.side ((n + 1 : ℕ) * T.val⁻¹) 0 0) * ∫⁻ x, f x
  let F (j : Fin N) (σ : Equiv.Perm (Fin N)) := wholePeriodClosedFieldBranch b v t w j σ f
  let G (τ : Equiv.Perm (Fin (N - (n + 1)))) := wholePeriodClosedFieldBranchMass B v t w τ
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hTime : 2 * t = T.val⁻¹ := by dsimp only [t]; ring
  have hFac : ((N - 1).descFactorial n : ℝ≥0∞) * ((N - (n + 1)).factorial : ℝ≥0∞) =
      (N.pred.factorial : ℝ≥0∞) := by
    have h : (N - 1).descFactorial n * (N - (n + 1)).factorial = N.pred.factorial := by
      rw [show N - (n + 1) = N - 1 - n by omega, show N.pred = N - 1 from rfl, mul_comm]
      exact Nat.factorial_mul_descFactorial (by omega)
    exact_mod_cast h
  have hZ : (∑ τ, G τ) = ((N - (n + 1)).factorial : ℝ≥0∞) * Z :=
    wholePeriodClosedFieldBranchMass_sum B v T hw
  have hRoot (j : Fin N) :
      (∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ j = n + 1}, F j σ.val) ≤
        (N.pred.factorial : ℝ≥0∞) * (Z * R) := by
    refine (sum_rootedCycle_at_length_le_bathFunctional j n (F j) (fun τ ↦ G τ * R) ?_).trans_eq ?_
    · intro l π
      let σ := rootedCycleCombine ⟨l.val, l.property.1, π⟩
      let τ := (rootedTailBathIndexEquiv l).symm.permCongr π
      let e := rootedTailLabelEquiv l
      have hb := rootedTailLabelEquiv_bath_apply l π
      have hArc := rootedTailLabelEquiv_cycle_apply l π
      have h := wholePeriod_closedFieldBranch_le_closedBath b v ht e σ τ hb hArc hw hC hf c (by
        rw [hTime]
        exact hHeat)
      rw [hTime, show e (.inr 0) = j from rootedTailLabelEquiv_root l] at h
      exact h
    · rw [← Finset.sum_mul, hZ, ← hFac]
      ac_rfl
  have hFact : (N : ℝ≥0∞) * (N.pred.factorial : ℝ≥0∞) = (N.factorial : ℝ≥0∞) := by
    have hEq : N.pred + 1 = N := Nat.succ_pred_eq_of_pos (by omega)
    exact_mod_cast (show N.factorial = N * N.pred.factorial from hEq ▸ Nat.factorial_succ N.pred).symm
  have hSum : (∑ p : {p : Fin N × Equiv.Perm (Fin N) // rootedCycleLength p.2 p.1 = n + 1},
        F p.val.1 p.val.2) ≤ (N.factorial : ℝ≥0∞) * (Z * R) := by
    rw [← sum_ite_subtype (fun p : Fin N × Equiv.Perm (Fin N) ↦ rootedCycleLength p.2 p.1 = n + 1)
      (fun p ↦ F p.1 p.2), Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _j : Fin N, (N.pred.factorial : ℝ≥0∞) * (Z * R) := by
        apply Finset.sum_le_sum
        intro j _
        rw [sum_ite_subtype (fun σ : Equiv.Perm (Fin N) ↦ rootedCycleLength σ j = n + 1) (F j)]
        exact hRoot j
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hFact]
  change (N.factorial : ℝ≥0∞)⁻¹ * _ ≤ Z * R
  have h := mul_le_mul' (le_rfl (a := (N.factorial : ℝ≥0∞)⁻¹)) hSum
  rwa [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul] at h

end
end BoseEinstein
