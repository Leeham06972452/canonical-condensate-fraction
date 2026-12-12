import BoseEinstein.ScatteringTrialWeylMarkedEnergy

/-!
# Physical marked energy as sums over ordered particle embeddings

The ordered pair and triple bounds match the tuple indexing of the
Poisson deletion estimate, including the set of particles removed.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

private abbrev OrderedPair (n : ℕ) := Σ i : Fin n, {j : Fin n // j ∈ Finset.univ.erase i}
private abbrev OrderedTriple (n : ℕ) := Σ p : OrderedPair n, {k : Fin n // k ∈ (Finset.univ.erase p.1).erase p.2.val}

private def orderedPairEquiv (n : ℕ) : (Fin 2 ↪ Fin n) ≃ OrderedPair n where
  toFun e := ⟨e 0, ⟨e 1, Finset.mem_erase.2 ⟨fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (e.injective h), Finset.mem_univ _⟩⟩⟩
  invFun p := ⟨![p.1, p.2.val], by
    have h := (Finset.mem_erase.1 p.2.property).1
    intro i j hEq
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h hEq.symm).elim
    · exact (h hEq).elim
    · rfl⟩
  left_inv e := by
    apply Function.Embedding.ext
    intro i
    fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨i, j, hj⟩; rfl

private def orderedTripleEquiv (n : ℕ) : (Fin 3 ↪ Fin n) ≃ OrderedTriple n where
  toFun e := ⟨⟨e 0, ⟨e 1, Finset.mem_erase.2 ⟨fun h ↦ (by decide : (1 : Fin 3) ≠ 0) (e.injective h), Finset.mem_univ _⟩⟩⟩,
    ⟨e 2, Finset.mem_erase.2 ⟨fun h ↦ (by decide : (2 : Fin 3) ≠ 1) (e.injective h),
      Finset.mem_erase.2 ⟨fun h ↦ (by decide : (2 : Fin 3) ≠ 0) (e.injective h), Finset.mem_univ _⟩⟩⟩⟩
  invFun p := ⟨![p.1.1, p.1.2.val, p.2.val], by
    have h01 := (Finset.mem_erase.1 p.1.2.property).1
    have h02 := (Finset.mem_erase.1 (Finset.mem_erase.1 p.2.property).2).1
    have h12 := (Finset.mem_erase.1 p.2.property).1
    intro i j hEq
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h01 hEq.symm).elim
    · exact (h02 hEq.symm).elim
    · exact (h01 hEq).elim
    · rfl
    · exact (h12 hEq.symm).elim
    · exact (h02 hEq).elim
    · exact (h12 hEq).elim
    · rfl⟩
  left_inv e := by
    apply Function.Embedding.ext
    intro i
    fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨i, j, hj⟩, k, hk⟩; rfl

private theorem image_pair_eq {n : ℕ} (e : Fin 2 ↪ Fin n) : Finset.univ.image e = {e 0, e 1} := by
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  rw [Fin.exists_fin_succ, Fin.exists_fin_succ]
  simp only [Fin.succ_zero_eq_one, Fin.isValue, Fin.exists_fin_zero, or_false]
  exact or_congr eq_comm eq_comm

private theorem image_triple_eq {n : ℕ} (e : Fin 3 ↪ Fin n) : Finset.univ.image e = {e 0, e 1, e 2} := by
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ]
  simp [eq_comm]

private theorem sum_orderedPair_eq {n : ℕ} {M : Type*} [AddCommMonoid M] (F : Fin n → Fin n → M) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, F i j) = ∑ e : Fin 2 ↪ Fin n, F (e 0) (e 1) := by
  let G (p : OrderedPair n) := F p.1 p.2.val
  calc
    _ = ∑ i, ∑ j : {j // j ∈ (Finset.univ : Finset (Fin n)).erase i}, G ⟨i, j⟩ :=
      Finset.sum_congr rfl (fun i _ ↦ Finset.sum_subtype _ (fun _ ↦ Iff.rfl) (F i))
    _ = ∑ p, G p := (Fintype.sum_sigma G).symm
    _ = _ := ((orderedPairEquiv n).sum_comp G).symm

private theorem sum_orderedTriple_eq {n : ℕ} {M : Type*} [AddCommMonoid M] (F : Fin n → Fin n → Fin n → M) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, F i j k) =
      ∑ e : Fin 3 ↪ Fin n, F (e 0) (e 1) (e 2) := by
  let G (p : OrderedTriple n) := F p.1.1 p.1.2.val p.2.val
  let H (p : OrderedPair n) := ∑ k, G ⟨p, k⟩
  calc
    _ = ∑ i, ∑ j : {j // j ∈ (Finset.univ : Finset (Fin n)).erase i}, H ⟨i, j⟩ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_subtype _ (fun _ ↦ Iff.rfl)]
      exact Finset.sum_congr rfl (fun j _ ↦ Finset.sum_subtype _ (fun _ ↦ Iff.rfl) (F i j.val))
    _ = ∑ p, H p := (Fintype.sum_sigma H).symm
    _ = ∑ p, G p := (Fintype.sum_sigma G).symm
    _ = _ := ((orderedTripleEquiv n).sum_comp G).symm

variable {L : SideLength}

/-- The pair kernel on two marked torus positions. -/
def ScatteringTrialProfile.markedPairKernel (f : ScatteringTrialProfile L) (v : Interaction) (c : ℝ)
    (x : Fin 2 → Torus L) : ℝ≥0∞ :=
  ENNReal.ofReal (c * f.pairGradient (x 0 - x 1) ^ 2 + v.scatteringTrialPairPotential L (x 0 - x 1) / 2 * f.value (x 0 - x 1) ^ 2)

/-- The triple kernel on three marked torus positions. -/
def ScatteringTrialProfile.markedTripleKernel (f : ScatteringTrialProfile L) (x : Fin 3 → Torus L) : ℝ≥0∞ :=
  ENNReal.ofReal (f.pairGradient (x 0 - x 1) * f.pairGradient (x 0 - x 2))

theorem ScatteringTrialProfile.measurable_markedPairKernel (f : ScatteringTrialProfile L) (v : Interaction) (c : ℝ) :
    Measurable (f.markedPairKernel v c) := by
  have hDiff : Measurable (fun x : Fin 2 → Torus L ↦ x 0 - x 1) := (measurable_pi_apply 0).sub (measurable_pi_apply 1)
  exact ((((f.measurable_pairGradient.comp hDiff).pow_const 2).const_mul c).add
    ((((v.measurable_scatteringTrialPairPotential L).comp hDiff).div_const 2).mul
      ((f.measurable_value.comp hDiff).pow_const 2))).ennreal_ofReal

theorem ScatteringTrialProfile.measurable_markedTripleKernel (f : ScatteringTrialProfile L) :
    Measurable f.markedTripleKernel :=
  ((f.measurable_pairGradient.comp ((measurable_pi_apply 0).sub (measurable_pi_apply 1))).mul
    (f.measurable_pairGradient.comp ((measurable_pi_apply 0).sub (measurable_pi_apply 2)))).ennreal_ofReal

set_option maxHeartbeats 900000 in
theorem ScatteringTrialProfile.markedPairCost_eq_embeddingSum (f : ScatteringTrialProfile L) (v : Interaction)
    {c : ℝ} (hc : 0 ≤ c) (n : ℕ) (X : Configuration ⟨n, L⟩) :
    ENNReal.ofReal (f.markedPairCost v c n X) = ∑ e : Fin 2 ↪ Fin n,
      f.markedPairKernel v c (X ∘ e) * ENNReal.ofReal (scatteringTrialDeletedFactor f.value X (Finset.univ.image e) ^ 2) := by
  rw [ScatteringTrialProfile.markedPairCost, sum_orderedPair_eq]
  have h₀ (e : Fin 2 ↪ Fin n) : 0 ≤ c * f.pairGradient (X (e 0) - X (e 1)) ^ 2 +
      v.scatteringTrialPairPotential L (X (e 0) - X (e 1)) / 2 * f.value (X (e 0) - X (e 1)) ^ 2 :=
    add_nonneg (mul_nonneg hc (sq_nonneg _))
      (mul_nonneg (div_nonneg (v.scatteringTrialPairPotential_nonneg L _) (by norm_num)) (sq_nonneg _))
  rw [ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ mul_nonneg (h₀ e) (sq_nonneg _))]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [ScatteringTrialProfile.markedPairKernel, Function.comp_apply, Function.comp_apply, image_pair_eq,
    ENNReal.ofReal_mul (h₀ e)]

set_option maxHeartbeats 900000 in
theorem ScatteringTrialProfile.markedTripleCost_eq_embeddingSum (f : ScatteringTrialProfile L) (n : ℕ)
    (X : Configuration ⟨n, L⟩) :
    ENNReal.ofReal (f.markedTripleCost n X) = ∑ e : Fin 3 ↪ Fin n,
      f.markedTripleKernel (X ∘ e) * ENNReal.ofReal (scatteringTrialDeletedFactor f.value X (Finset.univ.image e) ^ 2) := by
  rw [ScatteringTrialProfile.markedTripleCost, sum_orderedTriple_eq]
  have h₀ (e : Fin 3 ↪ Fin n) : 0 ≤ f.pairGradient (X (e 0) - X (e 1)) * f.pairGradient (X (e 0) - X (e 2)) :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ mul_nonneg (h₀ e) (sq_nonneg _))]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [ScatteringTrialProfile.markedTripleKernel, Function.comp_apply, Function.comp_apply, Function.comp_apply,
    image_triple_eq, ENNReal.ofReal_mul (h₀ e)]

end
end BoseEinstein
