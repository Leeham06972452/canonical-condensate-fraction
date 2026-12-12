import BoseEinstein.ClosedCycleInsertion
import BoseEinstein.OpenCycleRatio

/-!
# Insertion of a separated cycle in the canonical partition function

At fixed rooted length the ordered tail count cancels the bath
factorial. The cycle measure can be any submeasure of the free
cyclic loop law supported on the inserted paths.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal Nat

noncomputable section

private def markPermutation (b : Box) (σ : Equiv.Perm (Fin b.particles))
    (p : LoopPathSample b) : CanonicalLoopSample b := (σ, p)

private theorem measurable_markPermutation (b : Box) (σ : Equiv.Perm (Fin b.particles)) :
    Measurable (markPermutation b σ) :=
  measurable_const.prodMk measurable_id

private theorem sum_marked_fixedLoopMeasure (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) :
    (∑ σ : Equiv.Perm (Fin b.particles),
      (fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ).map (markPermutation b σ)) =
      ((b.particles.factorial : ℝ≥0∞) * ENNReal.ofReal (interactionPartitionFunction b v T)) •
        canonicalLoopMeasure b v T := by
  let Z := ENNReal.ofReal (interactionPartitionFunction b v T)
  let K := (b.particles.factorial : ℝ≥0∞)
  have hZ0 : Z ≠ 0 := (ENNReal.ofReal_pos.mpr hZ).ne'
  have hZtop : Z ≠ ∞ := ENNReal.ofReal_ne_top
  have hK0 : K ≠ 0 := by
    change (b.particles.factorial : ℝ≥0∞) ≠ 0
    exact_mod_cast Nat.factorial_ne_zero b.particles
  have hKtop : K ≠ ∞ := ENNReal.natCast_ne_top _
  have hKinv : ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) = K⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.factorial_pos b.particles), ENNReal.ofReal_natCast]
  rw [canonicalLoopMeasure, permutationLoopMeasure, hKinv, smul_smul, smul_smul]
  change _ = ((K * Z) * Z⁻¹ * K⁻¹) • _
  rw [mul_assoc K Z, ENNReal.mul_inv_cancel hZ0 hZtop, mul_one,
    ENNReal.mul_inv_cancel hK0 hKtop, one_smul]
  rfl

/-- Integrating after marking the permutation undoes the canonical normalization. -/
theorem factorial_partition_mul_lintegral_canonicalLoopMeasure (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {G : CanonicalLoopSample b → ℝ≥0∞} (hG : Measurable G) :
    (b.particles.factorial : ℝ≥0∞) * (ENNReal.ofReal (interactionPartitionFunction b v T) *
      ∫⁻ p, G p ∂canonicalLoopMeasure b v T) =
        ∑ σ : Equiv.Perm (Fin b.particles),
          ∫⁻ p, G (σ, p) ∂fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ := by
  have h := congrArg (fun μ : Measure (CanonicalLoopSample b) ↦ ∫⁻ p, G p ∂μ)
    (sum_marked_fixedLoopMeasure b v T hZ)
  rw [← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype,
    lintegral_smul_measure, smul_eq_mul, mul_assoc] at h
  simp_rw [lintegral_map hG (measurable_markPermutation b _)] at h
  exact h.symm

set_option maxHeartbeats 550000 in
private theorem sum_marked_productLoopMeasure (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T)
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [SFinite ν]
    {S : Set (CanonicalLoopSample b × α)} (hS : MeasurableSet S) :
    (∑ σ : Equiv.Perm (Fin b.particles), ((fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ).prod ν)
        ((Prod.map (markPermutation b σ) id) ⁻¹' S)) =
      ((b.particles.factorial : ℝ≥0∞) * ENNReal.ofReal (interactionPartitionFunction b v T)) *
        ((canonicalLoopMeasure b v T).prod ν) S := by
  let K := (b.particles.factorial : ℝ≥0∞) * ENNReal.ofReal (interactionPartitionFunction b v T)
  let F (σ : Equiv.Perm (Fin b.particles)) :=
    fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ
  let G (σ : Equiv.Perm (Fin b.particles)) := (F σ).map (markPermutation b σ)
  have h (σ : Equiv.Perm (Fin b.particles)) :
      ((F σ).prod ν) ((Prod.map (markPermutation b σ) id) ⁻¹' S) = ((G σ).prod ν) S := by
    let f := Prod.map (markPermutation b σ) (id : α → α)
    have hf : Measurable f := (measurable_markPermutation b σ).prodMap measurable_id
    let _ := sfinite_loopPathReference b
    let _ : SFinite (F σ) := by
      dsimp only [F, fixedPermutationLoopMeasure]
      infer_instance
    change ((F σ).prod ν) (f ⁻¹' S) = _
    rw [← Measure.map_apply hf hS,
      ← Measure.map_prod_map (F σ) ν (measurable_markPermutation b σ) (measurable_id : Measurable (id : α → α)),
      Measure.map_id]
  change (∑ σ, ((F σ).prod ν) ((Prod.map (markPermutation b σ) id) ⁻¹' S)) = _
  simp_rw [h]
  calc
    _ = (Measure.sum (fun σ ↦ (G σ).prod ν)) S := by
      rw [Measure.sum_apply _ hS, tsum_fintype]
    _ = ((∑ σ, G σ).prod ν) S := by rw [← Measure.prod_sum_left, Measure.sum_fintype]
    _ = _ := by
      rw [show (∑ σ, G σ) = K • canonicalLoopMeasure b v T from sum_marked_fixedLoopMeasure b v T hZ,
        Measure.prod_smul_left, Measure.smul_apply, smul_eq_mul]

set_option maxHeartbeats 550000 in
private theorem fixedPermutationCycleInsertion_le (b : Box) (v : Interaction) (t : ℝ)
    {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m)) (κ : Equiv.Perm (Fin k))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i))) (hc : ∀ i, σ (e (.inr i)) = e (.inr (κ i)))
    (d : ℝ≥0∞) (ν : Measure (LoopPathSample (b.withParticles k))) [SFinite ν]
    (hν : d • ν ≤ freePermutationLoopMeasure (b.withParticles k) t κ)
    {S : Set (CanonicalLoopSample (b.withParticles m) × LoopPathSample (b.withParticles k))}
    (hS : MeasurableSet S)
    (hSep : ∀ p : LoopPathSample (b.withParticles m) × LoopPathSample (b.withParticles k),
      ((τ, p.1), p.2) ∈ S →
      (splitLoopPathSample b e).symm p ∈ separatedLoopInsertion b v t σ (bathLabelEmbedding e)) :
    d * ((fixedPermutationLoopMeasure (b.withParticles m) v t τ).prod ν)
        (Prod.map (markPermutation (b.withParticles m) τ) id ⁻¹' S) ≤
      fixedPermutationLoopMeasure b v t σ univ := by
  let A := b.withParticles m
  let B := b.withParticles k
  let E := splitLoopPathSample b e
  let P := fixedPermutationLoopMeasure A v t τ
  let Q := freePermutationLoopMeasure B t κ
  let M := Prod.map (markPermutation A τ) (id : LoopPathSample B → LoopPathSample B)
  let U := M ⁻¹' S
  have hM : Measurable M := (measurable_markPermutation A τ).prodMap measurable_id
  let V := E ⁻¹' U
  have hV : MeasurableSet V := E.measurable (hM hS)
  have hVSep : V ⊆ separatedLoopInsertion b v t σ (bathLabelEmbedding e) := by
    intro p hp
    have hh := hSep (E p) (show M (E p) ∈ S from hp)
    exact (E.symm_apply_apply p) ▸ hh
  have hUV : E.symm ⁻¹' V = U := by
    ext p
    simp only [V, mem_preimage, E.apply_symm_apply]
  let _ := sfinite_loopPathReference B
  let _ : SFinite Q := by
    dsimp only [Q, freePermutationLoopMeasure]
    infer_instance
  have h₁ := prod_freePermutationLoopMeasure_le_of_separated b v t e σ τ κ hb hc hV hVSep
  change (P.prod Q) (E.symm ⁻¹' V) ≤ _ at h₁
  rw [hUV] at h₁
  calc
    _ = (P.prod (d • ν)) U := by rw [Measure.prod_smul_right, Measure.smul_apply, smul_eq_mul]
    _ ≤ (P.prod Q) U := (Measure.prod_mono le_rfl hν) U
    _ ≤ _ := h₁

set_option maxHeartbeats 650000 in
/-- Lower bound on the permutation mass at a single rooted length. The
normalized bath measure follows from summing its inherited permutations. -/
theorem cycleInsertion_at_length (b : Box) (v : Interaction) (T : Temperature)
    (root : Fin b.particles) (n : ℕ) (hn : n + 1 ≤ b.particles)
    (hZ : 0 < interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T)
    (d : ℝ≥0∞) (ν : Measure (LoopPathSample (b.withParticles (n + 1)))) [SFinite ν]
    (hν : d • ν ≤ freePermutationLoopMeasure (b.withParticles (n + 1)) (T.val⁻¹ / 2) (finRotate (n + 1)))
    {S : Set (CanonicalLoopSample (b.withParticles (b.particles - (n + 1))) ×
      LoopPathSample (b.withParticles (n + 1)))} (hS : MeasurableSet S)
    (hSep : ∀ (σ : Equiv.Perm (Fin b.particles))
        (e : Fin (b.particles - (n + 1)) ⊕ Fin (n + 1) ≃ Fin b.particles),
      e (.inr 0) = root →
      ∀ (τ : Equiv.Perm (Fin (b.particles - (n + 1)))),
      (∀ i, σ (e (.inl i)) = e (.inl (τ i))) →
      (∀ i, σ (e (.inr i)) = e (.inr (finRotate (n + 1) i))) →
      ∀ p : LoopPathSample (b.withParticles (b.particles - (n + 1))) × LoopPathSample (b.withParticles (n + 1)),
        ((τ, p.1), p.2) ∈ S →
        (splitLoopPathSample b e).symm p ∈ separatedLoopInsertion b v (T.val⁻¹ / 2) σ (bathLabelEmbedding e)) :
    (b.particles.pred.factorial : ℝ≥0∞) *
        (d * ENNReal.ofReal (interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T) *
          ((canonicalLoopMeasure (b.withParticles (b.particles - (n + 1))) v T).prod ν) S) ≤
      ∑ σ : {σ : Equiv.Perm (Fin b.particles) // rootedCycleLength σ root = n + 1},
        fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ.val univ := by
  classical
  let N := b.particles
  let k := n + 1
  let A := b.withParticles (N - k)
  let t := T.val⁻¹ / 2
  let L := RootedTail root (n + 1)
  let P (l : L) := Equiv.Perm {i : Fin N // i ∉ root :: l.val}
  let e := rootedPermutationTailEquiv root (Nat.zero_lt_succ n)
  let R (l : L) := (rootedTailBathIndexEquiv l).symm.permCongr
  let F (τ : Equiv.Perm (Fin (N - k))) :=
    ((fixedPermutationLoopMeasure A v t τ).prod ν) (Prod.map (markPermutation A τ) id ⁻¹' S)
  let G (σ : Equiv.Perm (Fin N)) := fixedPermutationLoopMeasure b v t σ univ
  have hfac : ((N - 1).descFactorial n : ℝ≥0∞) * ((N - k)! : ℝ≥0∞) =
      ((N - 1)! : ℝ≥0∞) := by
    exact_mod_cast show (N - 1).descFactorial n * (N - k)! = (N - 1)! from by
      have hd : N - k = N - 1 - n := by dsimp only [k]; omega
      rw [hd, mul_comm]
      exact Nat.factorial_mul_descFactorial (by omega)
  have hCard : Fintype.card L = (N - 1).descFactorial n := by
    simpa only [Nat.add_sub_cancel] using (card_rootedTail root (n + 1))
  calc
    _ = ((N - 1).descFactorial n : ℝ≥0∞) * (d * ∑ τ : Equiv.Perm (Fin (N - k)), F τ) := by
      rw [show b.particles.pred = N - 1 from Nat.pred_eq_sub_one,
        show (∑ τ : Equiv.Perm (Fin (N - k)), F τ) =
        ((N - k)! : ℝ≥0∞) * ENNReal.ofReal (interactionPartitionFunction A v T) *
          ((canonicalLoopMeasure A v T).prod ν) S from sum_marked_productLoopMeasure A v T hZ ν hS, ← hfac]
      ac_rfl
    _ = ∑ _l : L, ∑ τ : Equiv.Perm (Fin (N - k)), d * F τ := by
      rw [Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard]
    _ = ∑ l : L, ∑ π : P l, d * F (R l π) :=
      Finset.sum_congr rfl (fun l _ ↦ ((R l).sum_comp (fun τ ↦ d * F τ)).symm)
    _ ≤ ∑ l : L, ∑ π : P l, G (rootedCycleCombine ⟨l.val, l.property.1, π⟩) := by
      apply Finset.sum_le_sum
      intro l _
      apply Finset.sum_le_sum
      intro π _
      let σ := rootedCycleCombine ⟨l.val, l.property.1, π⟩
      let E := rootedTailLabelEquiv l
      have hb := rootedTailLabelEquiv_bath_apply l π
      have hc := rootedTailLabelEquiv_cycle_apply l π
      exact fixedPermutationCycleInsertion_le b v t E σ (R l π) (finRotate k) hb hc d ν hν
        hS (hSep σ E (rootedTailLabelEquiv_root l) (R l π) hb hc)
    _ = ∑ p : Sigma P, G (rootedCycleCombine ⟨p.1.val, p.1.property.1, p.2⟩) :=
      (Fintype.sum_sigma' (fun (l : L) (π : P l) ↦ G (rootedCycleCombine ⟨l.val, l.property.1, π⟩))).symm
    _ = _ := by
      refine ((e.symm.sum_comp (fun σ ↦ G σ.val)).symm.trans ?_).symm
      apply Finset.sum_congr rfl
      rintro ⟨l, π⟩ _
      exact congrArg G (rootedPermutationTailEquiv_symm_val root (Nat.zero_lt_succ n) l π)


/-- Summing the lower bounds at all rooted lengths cancels the factor for
the ordered tail and leaves the particle number times the partition function. -/
theorem cycleInsertion_sum_le (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (root : Fin b.particles)
    (w : Fin b.particles → ℝ≥0∞)
    (hw : ∀ k : Fin b.particles, (b.particles.pred.factorial : ℝ≥0∞) * w k ≤
      ∑ σ : {σ : Equiv.Perm (Fin b.particles) // rootedCycleLength σ root = k.val + 1},
        fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ.val univ) :
    (∑ k : Fin b.particles, w k) ≤
      (b.particles : ℝ≥0∞) * ENNReal.ofReal (interactionPartitionFunction b v T) := by
  let n := b.particles
  let F (σ : Equiv.Perm (Fin n)) := fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ univ
  let A := (n.pred.factorial : ℝ≥0∞)
  let Z := ENNReal.ofReal (interactionPartitionFunction b v T)
  have hN : 0 < n := Nat.zero_lt_of_lt root.isLt
  have hA : A ≠ 0 := by
    change (n.pred.factorial : ℝ≥0∞) ≠ 0
    exact_mod_cast Nat.factorial_ne_zero n.pred
  have hAt : A ≠ ⊤ := ENNReal.natCast_ne_top _
  have hfac : (n.factorial : ℝ≥0∞) = A * (n : ℝ≥0∞) := by
    have h := Nat.factorial_succ n.pred
    rw [show n.pred + 1 = n from Nat.succ_pred_eq_of_pos hN] at h
    rw [mul_comm] at h
    change (n.factorial : ℝ≥0∞) = (n.pred.factorial : ℝ≥0∞) * (n : ℝ≥0∞)
    exact_mod_cast h
  have hAll : (∑ σ : Equiv.Perm (Fin n), F σ) = (n.factorial : ℝ≥0∞) * Z := by
    have hU := congrArg (fun μ : Measure (CanonicalLoopSample b) ↦ μ univ)
      (sum_marked_fixedLoopMeasure b v T hZ)
    change (∑ σ : Equiv.Perm (Fin n), (fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ).map
      (markPermutation b σ)) univ =
      (((n.factorial : ℝ≥0∞) * Z) • canonicalLoopMeasure b v T) univ at hU
    let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
    rw [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] at hU
    simp_rw [Measure.map_apply (measurable_markPermutation b _) MeasurableSet.univ, preimage_univ] at hU
    exact hU
  have hSum : A * (∑ k : Fin n, w k) ≤ A * ((n : ℝ≥0∞) * Z) := by
    calc
      _ = ∑ k : Fin n, A * w k := Finset.mul_sum ..
      _ ≤ ∑ k : Fin n,
          ∑ σ : {σ : Equiv.Perm (Fin n) // rootedCycleLength σ root = k.val + 1}, F σ.val :=
        Finset.sum_le_sum (fun k _ ↦ hw k)
      _ = ∑ σ : Equiv.Perm (Fin n), F σ := (sum_rootedPermutations_by_length root F).symm
      _ = _ := by rw [hAll, hfac, mul_assoc]
  exact (ENNReal.mul_le_mul_iff_left hA hAt).1 (by simpa only [mul_comm A] using hSum)

end
end BoseEinstein
