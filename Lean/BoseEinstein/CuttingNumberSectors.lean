import BoseEinstein.CuttingSpectralTrial

/-!
# Particle-number sectors of the retained Dirichlet trial
-/

namespace BoseEinstein

noncomputable section

/-- Partition function in a fixed retained Dirichlet sector. -/
def cuttingDirichletPartitionFunction (b : Box) (v : Interaction) (w : ℝ) (T : Temperature) : ℝ :=
  partitionFunction (cuttingDirichletEnergy b v w) T

/-- Free energy of a retained Dirichlet particle-number sector. -/
def cuttingDirichletFreeEnergy (b : Box) (v : Interaction) (w : ℝ) (T : Temperature) : ℝ :=
  -T.val * Real.log (cuttingDirichletPartitionFunction b v w T)

/-- The probability of each retained particle number. -/
def CuttingRetainedTrial.numberWeight {b : Box} {v : Interaction} {w : ℝ}
    (r : CuttingRetainedTrial b v w) (n : Fin (b.particles + 1)) : ℝ :=
  ∑' i, r.weight ⟨n, i⟩

theorem CuttingRetainedTrial.numberWeight_nonneg {b : Box} {v : Interaction} {w : ℝ}
    (r : CuttingRetainedTrial b v w) (n : Fin (b.particles + 1)) : 0 ≤ r.numberWeight n :=
  tsum_nonneg (fun i ↦ r.nonneg ⟨n, i⟩)

theorem CuttingRetainedTrial.sum_numberWeight {b : Box} {v : Interaction} {w : ℝ}
    (r : CuttingRetainedTrial b v w) : (∑ n, r.numberWeight n) = 1 := by
  simpa only [tsum_fintype, CuttingRetainedTrial.numberWeight] using
    (r.mass.sigma (fun n ↦ (r.mass.summable.sigma_factor n).hasSum)).tsum_eq

theorem CuttingRetainedTrial.meanParticles_eq_sum {b : Box} {v : Interaction} {w : ℝ}
    (r : CuttingRetainedTrial b v w) :
    r.meanParticles = ∑ n, r.numberWeight n * (n.val : ℝ) := by
  let F (a : CuttingRetainedIndex b v w) := r.weight a * (a.1.val : ℝ)
  have hF : Summable F := (r.mass.summable.mul_right (b.particles : ℝ)).of_nonneg_of_le
    (fun a ↦ mul_nonneg (r.nonneg a) (Nat.cast_nonneg _)) (fun a ↦
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_lt_succ a.1.isLt) (r.nonneg a))
  have hR (n : Fin (b.particles + 1)) :
      HasSum (fun i ↦ F ⟨n, i⟩) (r.numberWeight n * (n.val : ℝ)) :=
    (r.mass.summable.sigma_factor n).hasSum.mul_right _
  change (∑' a, F a) = _
  simpa only [tsum_fintype] using ((hF.hasSum.sigma hR).tsum_eq).symm

theorem CuttingRetainedTrial.dirichletPartition_pos_of_numberWeight_pos {b : Box} {v : Interaction} {w : ℝ}
    (r : CuttingRetainedTrial b v w) (T : Temperature) (n : Fin (b.particles + 1)) (hn : 0 < r.numberWeight n) :
    0 < cuttingDirichletPartitionFunction ⟨n.val, b.side⟩ v w T := by
  classical
  rcases isEmpty_or_nonempty (CuttingDirichletIndex ⟨n.val, b.side⟩ v w) with hEmpty | hNonempty
  · exfalso
    unfold CuttingRetainedTrial.numberWeight at hn
    rw [tsum_empty] at hn
    exact lt_irrefl _ hn
  · exact @partitionFunction_pos _ hNonempty _ _ (cuttingDirichletPartitionFunction_le ⟨n.val, b.side⟩ v w T).1

private theorem entropy_fin_le_log_card {n : ℕ} (p : Fin (n + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1) :
    (∑ i, Real.negMulLog (p i)) ≤ Real.log (n + 1 : ℝ) := by
  let Q := (n + 1 : ℝ)⁻¹
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hLog : -Real.log Q = Real.log (n + 1 : ℝ) := by simp only [Q, Real.log_inv, neg_neg]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ negMulLog_le_reference (hp i) hQ)
  simp_rw [hLog] at h
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hP, one_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  simpa only [Q, mul_inv_cancel₀ (by positivity : (n + 1 : ℝ) ≠ 0), add_sub_cancel_right] using h

set_option maxHeartbeats 850000 in
private theorem cutting_numberSector_cost_le {b : Box} {v : Interaction} {w : ℝ}
    (r : CuttingRetainedTrial b v w) (T : Temperature) (n : Fin (b.particles + 1)) :
    r.numberWeight n * cuttingDirichletFreeEnergy ⟨n.val, b.side⟩ v w T ≤
      (∑' i, r.weight ⟨n, i⟩ * cuttingDirichletEnergy ⟨n.val, b.side⟩ v w i) -
        T.val * ((∑' i, Real.negMulLog (r.weight ⟨n, i⟩)) - Real.negMulLog (r.numberWeight n)) := by
  let B : Box := ⟨n.val, b.side⟩
  let p (i : CuttingDirichletIndex B v w) := r.weight ⟨n, i⟩
  let a := r.numberWeight n
  let E := cuttingDirichletEnergy B v w
  have ha (i : CuttingDirichletIndex B v w) : 0 ≤ p i := r.nonneg _
  have hP : HasSum p a := (r.mass.summable.sigma_factor n).hasSum
  have ha₀ : 0 ≤ a := r.numberWeight_nonneg n
  by_cases hz : a = 0
  · have h0 (i : CuttingDirichletIndex B v w) : p i = 0 :=
      le_antisymm ((le_hasSum hP i (fun j _ ↦ ha j)).trans_eq hz) (ha i)
    change a * cuttingDirichletFreeEnergy B v w T ≤
      (∑' i, p i * E i) - T.val * ((∑' i, Real.negMulLog (p i)) - Real.negMulLog a)
    simp only [hz, h0, zero_mul, tsum_zero, Real.negMulLog_zero, sub_self, mul_zero, le_refl]
  have hPos : 0 < a := lt_of_le_of_ne ha₀ (Ne.symm hz)
  let q (i : CuttingDirichletIndex B v w) := p i / a
  have hq (i : CuttingDirichletIndex B v w) : 0 ≤ q i := div_nonneg (ha i) ha₀
  have hQ : HasSum q 1 := by
    have h := hP.div_const a
    change HasSum q (a / a) at h
    rwa [div_self hz] at h
  have hE : Summable (fun i ↦ p i * E i) := r.summable_energy.sigma_factor n
  have hQe : HasSum (fun i ↦ q i * E i) ((∑' i, p i * E i) / a) :=
    (hE.hasSum.div_const a).congr_fun (fun i ↦ by unfold q; ring)
  obtain ⟨hQs, hCost⟩ := spectralFreeEnergy_le_meanEnergy_sub_entropy E q T hq hQ hQe
    (cuttingDirichletPartitionFunction_le B v w T).1 (r.dirichletPartition_pos_of_numberWeight_pos T n hPos)
  have hEnt : HasSum (fun i ↦ Real.negMulLog (p i))
      (a * (∑' i, Real.negMulLog (q i)) + Real.negMulLog a) := by
    have h := (hQs.hasSum.mul_left a).add (hP.mul_right (-Real.log a))
    have hEq : a * -Real.log a = Real.negMulLog a := by unfold Real.negMulLog; ring
    rw [hEq] at h
    refine h.congr_fun (fun i ↦ ?_)
    change Real.negMulLog (p i) = a * Real.negMulLog (q i) + p i * -Real.log a
    by_cases hi : p i = 0
    · simp only [q, hi, zero_div, Real.negMulLog_zero, mul_zero, zero_mul, add_zero]
    · unfold Real.negMulLog q
      rw [Real.log_div hi hz]
      field_simp [hz]
      ring
  have h := mul_le_mul_of_nonneg_left hCost ha₀
  change a * cuttingDirichletFreeEnergy B v w T ≤ _ at h
  rw [mul_sub, mul_div_cancel₀ _ hz, mul_left_comm a T.val] at h
  change a * cuttingDirichletFreeEnergy B v w T ≤
    (∑' i, p i * E i) - T.val * ((∑' i, Real.negMulLog (p i)) - Real.negMulLog a)
  rw [hEnt.tsum_eq, add_sub_cancel_right]
  exact h

set_option maxHeartbeats 650000 in
/-- Passing to sector Gibbs free energies costs at most the entropy of the
retained particle number. -/
theorem CuttingRetainedTrial.sum_dirichletFreeEnergy_le {b : Box} {v : Interaction} {w : ℝ}
    (r : CuttingRetainedTrial b v w) (T : Temperature) :
    (∑ n, r.numberWeight n * cuttingDirichletFreeEnergy ⟨n.val, b.side⟩ v w T) ≤
      r.freeEnergy T + T.val * Real.log (b.particles + 1 : ℝ) := by
  have h := Finset.sum_le_sum (fun n (_ : n ∈ Finset.univ) ↦ cutting_numberSector_cost_le r T n)
  have hE : (∑' a, r.weight a * cuttingRetainedOutcomeEnergy b v w a) =
      ∑ n, ∑' i, r.weight ⟨n, i⟩ * cuttingDirichletEnergy ⟨n.val, b.side⟩ v w i := by
    calc
      _ = ∑' n : Fin (b.particles + 1), ∑' i, r.weight ⟨n, i⟩ *
          cuttingDirichletEnergy ⟨n.val, b.side⟩ v w i :=
        r.summable_energy.tsum_sigma' (fun n ↦ r.summable_energy.sigma_factor n)
      _ = _ := tsum_fintype _
  have hS : (∑' a, Real.negMulLog (r.weight a)) = ∑ n, ∑' i, Real.negMulLog (r.weight ⟨n, i⟩) := by
    calc
      _ = ∑' n : Fin (b.particles + 1), ∑' i, Real.negMulLog (r.weight ⟨n, i⟩) :=
        r.summable_entropy.tsum_sigma' (fun n ↦ r.summable_entropy.sigma_factor n)
      _ = _ := tsum_fintype _
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← hE, ← hS] at h
  have hN := entropy_fin_le_log_card r.numberWeight r.numberWeight_nonneg r.sum_numberWeight
  have hN' := mul_le_mul_of_nonneg_left hN T.property.le
  unfold CuttingRetainedTrial.freeEnergy
  rw [mul_sub] at h
  linarith only [h, hN']

end
end BoseEinstein
