import BoseEinstein.CanonicalColdAdjointTensor

/-! # Removing redundant bath permutations from the creation overlaps -/

namespace BoseEinstein

open MeasureTheory Filter Set OAI.HardSphere
open scoped ComplexConjugate ENNReal

noncomputable section

private def coldBathPermutation (m k : ℕ) (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + k)) :=
  (finSumFinEquiv : Fin m ⊕ Fin k ≃ Fin (m + k)).permCongr (τ.sumCongr (Equiv.refl (Fin k)))

@[simp] private theorem coldBathPermutation_bath (m k : ℕ) (τ : Equiv.Perm (Fin m)) (j : Fin m) :
    coldBathPermutation m k τ (Fin.castAdd k j) = Fin.castAdd k (τ j) := by
  change coldBathPermutation m k τ (finSumFinEquiv (.inl j)) = finSumFinEquiv (.inl (τ j))
  simp [coldBathPermutation, Equiv.permCongr_apply]

@[simp] private theorem coldBathPermutation_marked (m k : ℕ) (τ : Equiv.Perm (Fin m)) (i : Fin k) :
    coldBathPermutation m k τ (Fin.natAdd m i) = Fin.natAdd m i := by
  change coldBathPermutation m k τ (finSumFinEquiv (.inr i)) = finSumFinEquiv (.inr i)
  simp [coldBathPermutation, Equiv.permCongr_apply]

private theorem coldBathPermutation_injective (m k : ℕ) : Function.Injective (coldBathPermutation m k) := by
  intro τ υ h
  apply Equiv.ext
  intro j
  have he := congrArg (fun σ : Equiv.Perm (Fin (m + k)) ↦ σ (Fin.castAdd k j)) h
  apply Fin.castAdd_injective m k
  simpa only [coldBathPermutation_bath] using he

private theorem exists_coldBathPermutation (m k : ℕ) (σ : Equiv.Perm (Fin (m + k)))
    (hfix : ∀ i : Fin k, σ (Fin.natAdd m i) = Fin.natAdd m i) :
    ∃ τ, coldBathPermutation m k τ = σ := by
  let e : Fin m ⊕ Fin k ≃ Fin (m + k) := finSumFinEquiv
  have h (j : Fin m) : ∃ l : Fin m, σ (Fin.castAdd k j) = Fin.castAdd k l := by
    obtain ⟨q, hq⟩ := e.surjective (σ (Fin.castAdd k j))
    cases q with
    | inl l => exact ⟨l, hq.symm⟩
    | inr i =>
      change Fin.natAdd m i = σ (Fin.castAdd k j) at hq
      rw [← hfix i] at hq
      have hEq : e (.inr i) = e (.inl j) := σ.injective hq
      exact (Sum.inr_ne_inl (e.injective hEq)).elim
  choose f hf using h
  have hinj : Function.Injective f := fun j l hjl ↦ Fin.castAdd_injective m k
    (σ.injective ((hf j).trans (congrArg (Fin.castAdd k) hjl |>.trans (hf l).symm)))
  let τ := Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨τ, ?_⟩
  apply Equiv.ext
  intro j
  refine Fin.addCases (m := m) (n := k) (fun l ↦ ?_) (fun i ↦ ?_) j
  · rw [coldBathPermutation_bath]
    exact (hf l).symm
  · rw [coldBathPermutation_marked, hfix]

/-- The ordered marked labels of the physical joining operation. -/
def coldMarkedEmbedding (m k : ℕ) : Fin k ↪ Fin (m + k) :=
  ⟨Fin.natAdd m, Fin.natAdd_injective k m⟩

/-- A completion of an injection of marked labels to a full permutation.
The physical overlap is independent of the choice of completion. -/
def coldMarkedEmbeddingCompletion (m k : ℕ) (e : Fin k ↪ Fin (m + k)) :
    Equiv.Perm (Fin (m + k)) :=
  Classical.choose (Equiv.Perm.exists_extending_pair (coldMarkedEmbedding m k) e
    (coldMarkedEmbedding m k).injective e.injective)

theorem coldMarkedEmbeddingCompletion_apply (m k : ℕ) (e : Fin k ↪ Fin (m + k)) (i : Fin k) :
    coldMarkedEmbeddingCompletion m k e (Fin.natAdd m i) = e i :=
  Classical.choose_spec (Equiv.Perm.exists_extending_pair (coldMarkedEmbedding m k) e
    (coldMarkedEmbedding m k).injective e.injective) i

private def coldPermMarkedImage (m k : ℕ) (σ : Equiv.Perm (Fin (m + k))) : Fin k ↪ Fin (m + k) :=
  (coldMarkedEmbedding m k).trans σ.toEmbedding

private def coldMarkedEmbeddingFiberEquiv (m k : ℕ) (e : Fin k ↪ Fin (m + k)) :
    Equiv.Perm (Fin m) ≃ {σ : Equiv.Perm (Fin (m + k)) // coldPermMarkedImage m k σ = e} :=
  Equiv.ofBijective (fun τ ↦ ⟨coldMarkedEmbeddingCompletion m k e * coldBathPermutation m k τ, by
    apply Function.Embedding.ext
    intro i
    change coldMarkedEmbeddingCompletion m k e (coldBathPermutation m k τ (Fin.natAdd m i)) = e i
    rw [coldBathPermutation_marked, coldMarkedEmbeddingCompletion_apply]⟩) (by
      constructor
      · intro τ υ h
        exact coldBathPermutation_injective m k (mul_left_cancel (congrArg Subtype.val h))
      · intro σ
        let p := coldMarkedEmbeddingCompletion m k e
        let π := p⁻¹ * σ.val
        have hπ (i : Fin k) : π (Fin.natAdd m i) = Fin.natAdd m i := by
          have hσ : σ.val (Fin.natAdd m i) = e i :=
            congrArg (fun f : Fin k ↪ Fin (m + k) ↦ f i) σ.property
          change p.symm (σ.val (Fin.natAdd m i)) = Fin.natAdd m i
          rw [hσ, ← coldMarkedEmbeddingCompletion_apply m k e i, show p = coldMarkedEmbeddingCompletion m k e from rfl,
            Equiv.symm_apply_apply]
        obtain ⟨τ, hτ⟩ := exists_coldBathPermutation m k π hπ
        refine ⟨τ, Subtype.ext ?_⟩
        change p * coldBathPermutation m k τ = σ.val
        rw [hτ, show π = _ from rfl, ← mul_assoc, mul_inv_cancel, one_mul])

private theorem sum_perm_eq_factorial_mul_marked_embeddings (m k : ℕ) {R : Type*} [Semiring R]
    (v : Equiv.Perm (Fin (m + k)) → R)
    (h : ∀ σ, v σ = v (coldMarkedEmbeddingCompletion m k (coldPermMarkedImage m k σ))) :
    (∑ σ, v σ) = (m.factorial : R) * ∑ e : Fin k ↪ Fin (m + k), v (coldMarkedEmbeddingCompletion m k e) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := coldPermMarkedImage m k)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _) v, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have hCard : Fintype.card {σ : Equiv.Perm (Fin (m + k)) // coldPermMarkedImage m k σ = e} = m.factorial := by
    rw [← Fintype.card_congr (coldMarkedEmbeddingFiberEquiv m k e), Fintype.card_perm, Fintype.card_fin]
  calc
    _ = ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (m + k)))).filter
        (fun σ ↦ coldPermMarkedImage m k σ = e), v (coldMarkedEmbeddingCompletion m k e) := by
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [h σ, (Finset.mem_filter.mp hσ).2]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, hCard]

private theorem coldCreation_relabel_bath (b : Box) (m k : ℕ)
    (g : Fin k → Torus b.side → ℂ) (F : Configuration (b.withParticles m) → ℂ)
    (hSym : ∀ τ Y, F (relabelConfiguration (b.withParticles m) τ Y) = F Y)
    (τ : Equiv.Perm (Fin m)) (X : Configuration (b.withParticles (m + k))) :
    coldUnprojectedCreationWave b m k g F
      (relabelConfiguration (b.withParticles (m + k)) (coldBathPermutation m k τ) X) =
    coldUnprojectedCreationWave b m k g F X := by
  let B := b.withParticles (m + k)
  let p := splitConfiguration m k b.side X
  have hSplit : splitConfiguration m k b.side (relabelConfiguration B (coldBathPermutation m k τ) X) =
      (relabelConfiguration (b.withParticles m) τ p.1, p.2) := by
    apply Prod.ext
    · funext j
      simp only [p, splitConfiguration, relabelConfiguration_apply]
      rw [coldBathPermutation_bath]
    · funext i
      simp only [p, splitConfiguration, relabelConfiguration_apply]
      rw [coldBathPermutation_marked]
  change coldUnprojectedCreationWave b m k g F (relabelConfiguration B (coldBathPermutation m k τ) X) = _
  simp only [coldUnprojectedCreationWave, hSplit, hSym, p]

/-- The attached wave read at a completed relabelling depends only on
the images of the marked labels, once the bath wave is symmetric. -/
theorem coldCreation_relabel_eq_of_marked_images (b : Box) (m k : ℕ)
    (g : Fin k → Torus b.side → ℂ) (F : Configuration (b.withParticles m) → ℂ)
    (hSym : ∀ τ Y, F (relabelConfiguration (b.withParticles m) τ Y) = F Y)
    (p q : Equiv.Perm (Fin (m + k))) (h : ∀ i : Fin k, p (Fin.natAdd m i) = q (Fin.natAdd m i))
    (X : Configuration (b.withParticles (m + k))) :
    coldUnprojectedCreationWave b m k g F (relabelConfiguration (b.withParticles (m + k)) p X) =
      coldUnprojectedCreationWave b m k g F (relabelConfiguration (b.withParticles (m + k)) q X) := by
  let B := b.withParticles (m + k)
  let π := q⁻¹ * p
  have hπ (i : Fin k) : π (Fin.natAdd m i) = Fin.natAdd m i := by
    change q.symm (p (Fin.natAdd m i)) = Fin.natAdd m i
    rw [h i, Equiv.symm_apply_apply]
  obtain ⟨τ, hτ⟩ := exists_coldBathPermutation m k π hπ
  have hEq : q * coldBathPermutation m k τ = p := by
    rw [hτ, show π = _ from rfl, ← mul_assoc, mul_inv_cancel, one_mul]
  have hCoords : relabelConfiguration B p X =
      relabelConfiguration B (coldBathPermutation m k τ) (relabelConfiguration B q X) := by
    funext i
    simp only [← hEq, relabelConfiguration_apply, Equiv.Perm.mul_apply]
  rw [hCoords, coldCreation_relabel_bath b m k g F hSym]

set_option maxHeartbeats 2000000 in
/-- In every degree, only the injection of the ordered new labels
contributes to a physical creation overlap. The bath stabilizer counts
cancel the full permutation and falling-factorial normalization exactly. -/
theorem coldCreation_permutation_sum_eq_embedding_sum (b : Box) (m k : ℕ)
    (g : Fin k → Torus b.side → ℂ) (F : Configuration (b.withParticles m) → ℂ)
    (hSym : ∀ τ Y, F (relabelConfiguration (b.withParticles m) τ Y) = F Y) :
    let B := b.withParticles (m + k)
    let V := coldUnprojectedCreationWave b m k g F
    ((m + k).descFactorial k : ℝ) * (((B.particles.factorial : ℂ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin B.particles), ∫ X, conj (V X) * V (relabelConfiguration B σ X)).re) =
      (∑ e : Fin k ↪ Fin B.particles, ∫ X, conj (V X) *
        V (relabelConfiguration B (coldMarkedEmbeddingCompletion m k e) X)).re := by
  intro B V
  let W (σ : Equiv.Perm (Fin B.particles)) := ∫ X, conj (V X) * V (relabelConfiguration B σ X)
  have hW (σ : Equiv.Perm (Fin B.particles)) :
      W σ = W (coldMarkedEmbeddingCompletion m k (coldPermMarkedImage m k σ)) := by
    let e := coldPermMarkedImage m k σ
    let p := coldMarkedEmbeddingCompletion m k e
    change W σ = W p
    apply integral_congr_ae
    refine Eventually.of_forall (fun X ↦ ?_)
    change conj (V X) * V (relabelConfiguration B σ X) =
      conj (V X) * V (relabelConfiguration B p X)
    exact congrArg (conj (V X) * ·)
      (coldCreation_relabel_eq_of_marked_images b m k g F hSym σ p
        (fun i ↦ (coldMarkedEmbeddingCompletion_apply m k e i).symm) X)
  change ((m + k).descFactorial k : ℝ) * (((B.particles.factorial : ℂ)⁻¹ * ∑ σ, W σ).re) =
    (∑ e, W (coldMarkedEmbeddingCompletion m k e)).re
  rw [sum_perm_eq_factorial_mul_marked_embeddings m k W hW]
  have hNat : m.factorial * (m + k).descFactorial k = (m + k).factorial := by
    simpa only [Nat.add_sub_cancel] using Nat.factorial_mul_descFactorial (Nat.le_add_left k m)
  have hScale : ((m + k).descFactorial k : ℂ) * ((m + k).factorial : ℂ)⁻¹ * (m.factorial : ℂ) = 1 := by
    rw [mul_comm _ (m.factorial : ℂ), ← mul_assoc, ← Nat.cast_mul, hNat,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  have hScaled (z : ℂ) :
      ((m + k).descFactorial k : ℂ) * (((m + k).factorial : ℂ)⁻¹ * ((m.factorial : ℂ) * z)) = z := by
    rw [← mul_assoc, ← mul_assoc, hScale, one_mul]
  simpa only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] using
    congrArg Complex.re (hScaled (∑ e, W (coldMarkedEmbeddingCompletion m k e)))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- With its bath symmetry supplied, the physical adjoint norm in
every degree is bounded by a sum indexed by ordered marked embeddings. -/
theorem hardSphereSmearedAnnihilationProduct_adjoint_norm_sq_le_embedding_integral
    (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a}) (g : Fin k → Lp ℂ 2 (volume : Measure (Torus b.side)))
    (g₀ : Fin k → Torus b.side → ℂ) {M N : ℝ} (hM : 0 ≤ M) (hg : ∀ i, Measurable (g₀ i))
    (hgB : ∀ i x, ‖g₀ i x‖ ≤ M) (hgEq : ∀ i, g i =ᵐ[volume] g₀ i)
    (v : HardSphereL2 (b.withParticles m) a.val)
    (F : Configuration (b.withParticles m) → ℂ) (hF : Measurable F) (hFB : ∀ X, ‖F X‖ ≤ N)
    (hFEq : v.val.val =ᵐ[volume] F)
    (hSym : ∀ τ Y, F (relabelConfiguration (b.withParticles m) τ Y) = F Y) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    letI := completeSpace_hardSphereSector A a.val
    letI := completeSpace_hardSphereSector B a.val
    let D : HardSphereL2 B a.val →L[ℂ] HardSphereL2 A a.val :=
      hardSphereSmearedAnnihilationProduct b a.val m k g
    let V := coldUnprojectedCreationWave b m k g₀ F
    ‖(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val) (F := HardSphereL2 A a.val) D) v‖ ^ 2 ≤
      (∑ e : Fin k ↪ Fin B.particles, ∫ X, conj (V X) *
        V (relabelConfiguration B (coldMarkedEmbeddingCompletion m k e) X)).re := by
  exact (hardSphereSmearedAnnihilationProduct_adjoint_norm_sq_le_permutation_integral b m k a g g₀ hM hg hgB
    hgEq v F hF hFB hFEq).trans_eq (coldCreation_permutation_sum_eq_embedding_sum b m k g₀ F hSym)

end
end BoseEinstein
