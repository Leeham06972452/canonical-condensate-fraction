import BoseEinstein.CuttingComplexCellTrace
import BoseEinstein.CuttingComplexCellSymmetry
import BoseEinstein.CuttingComplexCellTensor
import BoseEinstein.CuttingCellPotentialIntegral

/-!
# Partition-function products for separated interacting cells
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private theorem tsupport_complexCellTensorWave_gather {α : Type*} [Fintype α]
    {κ : α → Type*} [∀ j, Fintype (κ j)] {ι : Type*} [Fintype ι] (e : ι ≃ Σ j, κ j)
    (F : ∀ j, (κ j → Fin 3 → ℝ) → ℂ) {X : ι → Fin 3 → ℝ}
    (hX : X ∈ tsupport (complexCellTensorWave e F)) (j : α) :
    gatherCell e j X ∈ tsupport (F j) := by
  refine closure_minimal ?_ ((isClosed_tsupport (F j)).preimage (gatherCell e j).continuous) hX
  intro Y hY
  apply subset_closure
  intro hz
  exact hY (Finset.prod_eq_zero (Finset.mem_univ j) hz)

private theorem sum_integral_fderiv_normalizedComplexCellTensorWave_sq {α : Type*} [Fintype α]
    {κ : α → Type*} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ Σ j, κ j)
    {F : ∀ j, (κ j → Fin 3 → ℝ) → ℂ} (hF : ∀ j, Differentiable ℝ (F j))
    (hOne : ∀ j, (∫ X, ‖F j X‖ ^ 2) = 1) :
    (∑ p : ι × Fin 3, ∫ X, ‖fderiv ℝ (complexCellTensorWave e F) X (cellDirection p)‖ ^ 2) =
      ∑ j, ∑ p : κ j × Fin 3, ∫ X, ‖fderiv ℝ (F j) X (cellDirection p)‖ ^ 2 := by
  classical
  let d := (e.prodCongr (Equiv.refl (Fin 3))).trans (Equiv.sigmaProdDistrib κ (Fin 3))
  let E (p : ι × Fin 3) := ∫ X, ‖fderiv ℝ (complexCellTensorWave e F) X (cellDirection p)‖ ^ 2
  change (∑ p, E p) = _
  rw [← Equiv.sum_comp d.symm E, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  have hCoord (p : κ j × Fin 3) : d.symm ⟨j, p⟩ = (e.symm ⟨j, p.1⟩, p.2) := rfl
  simp only [hCoord, E, integral_fderiv_complexCellTensorWave_sq e hF, hOne, Finset.prod_const_one, one_mul]

open Classical in
set_option maxHeartbeats 1750000 in
/-- Independent orthonormal complex cell families give a product lower
bound on the canonical partition function with their full local energies. -/
theorem interactionPartitionFunction_ge_of_complex_cellFamilies {α : Type*} [Fintype α]
    {κ Ω : α → Type*} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)] [∀ j, Fintype (Ω j)]
    (b : Box) (v : Interaction) (T : Temperature) (e : Fin b.particles ≃ Σ j, κ j)
    (C : α → Set (Fin 3 → ℝ)) (hClosed : ∀ j, IsClosed (C j))
    (hDis : Pairwise (fun j k ↦ Disjoint (C j) (C k)))
    (hChart : ∀ j x, x ∈ C j → ∀ k, 0 < x k ∧ x k < b.side.val)
    (hCross : ∀ j k, j ≠ k → ∀ x ∈ C j, ∀ y ∈ C k, confinementRange v <
      torusDistance b.side (fun i ↦ (x i : AddCircle b.side.val)) (fun i ↦ (y i : AddCircle b.side.val)))
    (F : ∀ j, Ω j → (κ j → Fin 3 → ℝ) → ℂ)
    (hF : ∀ j q, ContDiff ℝ smoothOrder (F j q))
    (hSymm : ∀ j q (σ : Equiv.Perm (κ j)) X, F j q (X ∘ σ) = F j q X)
    (hSup : ∀ j q, Function.support (F j q) ⊆ univ.pi (fun _ ↦ C j))
    (hHard : ∀ a : {a : ℝ // 0 < a}, v = .hardSphere a → ∀ j q, ∀ X ∈ tsupport (F j q),
      ∀ i k : κ j, i ≠ k → a.val <
        torusDistance b.side (fun p ↦ (X i p : AddCircle b.side.val)) (fun p ↦ (X k p : AddCircle b.side.val)))
    (hOrtho : ∀ j q r, (∫ X, conj (F j q X) * F j r X) = if q = r then 1 else 0) :
    (∏ j, ∑ q : Ω j, boltzmannWeight (fun x ↦ cuttingEuclideanCellEnergy b.side v (F j x)) T q) ≤
      interactionPartitionFunction b v T := by
  classical
  let τ (i : Fin b.particles) := (e i).1
  let G (γ : ∀ j, Ω j) := complexCellTensorWave e (fun j ↦ F j (γ j))
  let A (γ : ∀ j, Ω j) := complexSymmetrizeCellWave τ (G γ)
  have hG (γ : ∀ j, Ω j) : ContDiff ℝ smoothOrder (G γ) :=
    contDiff_complexCellTensorWave e (fun j ↦ hF j (γ j))
  have hGS (γ : ∀ j, Ω j) : Function.support (G γ) ⊆ univ.pi (fun i ↦ C (τ i)) :=
    support_complexCellTensorWave_subset e C (fun j ↦ hSup j (γ j))
  have hGT (γ : ∀ j, Ω j) : tsupport (G γ) ⊆ univ.pi (fun i ↦ C (τ i)) :=
    closure_minimal (hGS γ) (isClosed_set_pi (fun i _ ↦ hClosed (τ i)))
  have hGC (γ : ∀ j, Ω j) : tsupport (G γ) ⊆ fundamentalConfigurationInterior b :=
    fun X hX i k ↦ hChart (τ i) (X i) (mem_univ_pi.1 (hGT γ hX) i) k
  have hCpt (H : LiftedConfiguration b → ℂ) (h : tsupport H ⊆ fundamentalConfigurationInterior b) :
      HasCompactSupport H :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport H) (fun X hX ↦
      ⟨fun i k ↦ (h hX i k).1.le, fun i k ↦ (h hX i k).2.le⟩)
  have hGK (γ : ∀ j, Ω j) : HasCompactSupport (G γ) := hCpt _ (hGC γ)
  have hAF (γ : ∀ j, Ω j) : ContDiff ℝ smoothOrder (A γ) := contDiff_complexSymmetrizeCellWave τ (hG γ)
  have hAC (γ : ∀ j, Ω j) : tsupport (A γ) ⊆ fundamentalConfigurationInterior b := by
    intro X hX i k
    obtain ⟨s, hs⟩ := mem_iUnion.1 (tsupport_complexSymmetrizeCellWave_subset τ (G γ) hX)
    have h := hGC γ hs (s.representative i) k
    simpa only [cellRelabel_apply, Equiv.symm_apply_apply] using h
  have hASymm (γ : ∀ j, Ω j) (σ : Equiv.Perm (Fin b.particles)) (X : LiftedConfiguration b) :
      A γ (X ∘ σ) = A γ X :=
    complexSymmetrizeCellWave_permute τ
      (fun p hp Y ↦ complexCellTensorWave_permute e (fun j ↦ hSymm j (γ j)) p hp Y) σ X
  have hAllowed (γ : ∀ j, Ω j) (X : LiftedConfiguration b) (hX : X ∈ tsupport (A γ)) :
      projectConfiguration b X ∈ v.allowed b := by
    cases hv : v with
    | bounded _ => exact mem_univ _
    | hardSphere a =>
      have hOriginal (Y : LiftedConfiguration b) (hY : Y ∈ tsupport (G γ)) (i k : Fin b.particles)
          (hik : i ≠ k) : a.val < torusDistance b.side (projectConfiguration b Y i) (projectConfiguration b Y k) := by
        by_cases hτ : (e i).1 = (e k).1
        · generalize hi : e i = ei
          generalize hk : e k = ek
          obtain ⟨j, p⟩ := ei
          obtain ⟨j', q⟩ := ek
          have hEq : j = j' := by simpa only [hi, hk] using hτ
          subst j'
          have hI : e.symm ⟨j, p⟩ = i := e.symm_apply_eq.2 hi.symm
          have hK : e.symm ⟨j, q⟩ = k := e.symm_apply_eq.2 hk.symm
          have hNe : p ≠ q := fun hp ↦ hik (hI.symm.trans (hp.symm ▸ hK))
          have hD := hHard a hv j (γ j) (gatherCell e j Y)
            (tsupport_complexCellTensorWave_gather e _ hY j) p q hNe
          change a.val < torusDistance b.side (fun d ↦ (Y i d : AddCircle b.side.val))
            (fun d ↦ (Y k d : AddCircle b.side.val))
          simpa only [gatherCell_apply, hI, hK] using hD
        · have hIn := mem_univ_pi.1 (hGT γ hY)
          change a.val < torusDistance b.side (fun d ↦ (Y i d : AddCircle b.side.val))
            (fun d ↦ (Y k d : AddCircle b.side.val))
          simpa only [hv, confinementRange] using hCross (τ i) (τ k) hτ (Y i) (hIn i) (Y k) (hIn k)
      apply (mem_hardSphereDomain_iff_ne b a.val (projectConfiguration b X)).2
      intro i k hik
      obtain ⟨s, hs⟩ := mem_iUnion.1 (tsupport_complexSymmetrizeCellWave_subset τ (G γ) hX)
      have h := hOriginal (cellRelabel s.representative.symm X) hs (s.representative i)
        (s.representative k) (s.representative.injective.ne hik)
      change a.val < torusDistance b.side
        (fun p ↦ (cellRelabel s.representative.symm X (s.representative i) p : AddCircle b.side.val))
        (fun p ↦ (cellRelabel s.representative.symm X (s.representative k) p : AddCircle b.side.val)) at h
      change a.val < torusDistance b.side (fun p ↦ (X i p : AddCircle b.side.val))
        (fun p ↦ (X k p : AddCircle b.side.val))
      simpa only [cellRelabel_apply, Equiv.symm_apply_apply] using h
  have hO (γ δ : ∀ j, Ω j) : (∫ X, conj (A γ X) * A δ X) = if γ = δ then 1 else 0 := by
    have hInt : Integrable (fun X ↦ conj (G γ X) * G δ X) :=
      ((Complex.continuous_conj.comp (hG γ).continuous).mul (hG δ).continuous).integrable_of_hasCompactSupport
        (hGK δ).mul_left
    rw [integral_complexSymmetrizeCellWave_inner τ C hDis (hGS γ) (hGS δ) hInt,
      integral_complexCellTensorWave_inner]
    simp_rw [hOrtho]
    by_cases h : γ = δ
    · subst δ
      simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
      rw [ite_eq_right h]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  have hOne (γ : ∀ j, Ω j) (j : α) : (∫ X, ‖F j (γ j) X‖ ^ 2) = 1 :=
    integral_norm_sq_eq_one_of_conj_mul ((hOrtho j (γ j) (γ j)).trans (ite_eq_left rfl))
  have hKin (γ : ∀ j, Ω j) : (∑ p : Direction b, ∫ X, ‖fderiv ℝ (A γ) X (cellDirection p)‖ ^ 2) =
      ∑ j, ∑ p : κ j × Fin 3, ∫ X, ‖fderiv ℝ (F j (γ j)) X (cellDirection p)‖ ^ 2 := by
    rw [sum_integral_fderiv_complexSymmetrizeCellWave_sq τ (hG γ) (hGK γ) C hClosed hDis (hGS γ)]
    exact sum_integral_fderiv_normalizedComplexCellTensorWave_sq e (fun j ↦ (hF j (γ j)).differentiable (by simp)) (hOne γ)
  have hPot (w : BoundedRepulsion) (hv : v = .bounded w) (γ : ∀ j, Ω j) :
      (∫ X, cuttingCellPotential b.side w X * ‖A γ X‖ ^ 2) =
        ∑ j, ∫ X, cuttingCellPotential b.side w X * ‖F j (γ j) X‖ ^ 2 := by
    let W (X : LiftedConfiguration b) := (Interaction.bounded w).pairEnergy b (projectConfiguration b X)
    have hMem : MeasureTheory.MemLp (G γ) 2 volume :=
      (hG γ).continuous.memLp_of_hasCompactSupport (hGK γ)
    have hI := hMem.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have hW : Integrable (fun X ↦ W X * ‖G γ X‖ ^ 2) := by
      simpa only [W, add_zero, cuttingCellPotential_eq_pairEnergy] using
        integrable_shifted_cellPotential_mul_norm_sq b w b.side hI 0
    have hSep (X : LiftedConfiguration b)
        (hX : X ∈ Function.support (cellTensorWave e (fun j y ↦ ‖F j (γ j) y‖)))
        (i j : Fin b.particles) (hij : (e i).1 ≠ (e j).1) : w.range <
          torusDistance b.side (projectConfiguration b X i) (projectConfiguration b X j) := by
      have hGx : X ∈ Function.support (G γ) := by
        change cellTensorWave e (fun j y ↦ ‖F j (γ j) y‖) X ≠ 0 at hX
        rw [← complexCellTensorWave_norm, norm_ne_zero_iff] at hX
        exact hX
      have hi := mem_univ_pi.1 (hGS γ hGx) i
      have hj := mem_univ_pi.1 (hGS γ hGx) j
      change w.range < torusDistance b.side (fun d ↦ (X i d : AddCircle b.side.val))
        (fun d ↦ (X j d : AddCircle b.side.val))
      simpa only [hv, confinementRange] using hCross (τ i) (τ j) hij (X i) hi (X j) hj
    simp_rw [cuttingCellPotential_eq_pairEnergy b w]
    rw [integral_complexSymmetrizeCellWave_weighted_sq τ C hDis (hGS γ)
      (boundedPairEnergy_cellRelabel_invariant b w) hW]
    -- Use the real norm of each factor to integrate the potential.
    simp_rw [G, complexCellTensorWave_norm] at hI ⊢
    rw [integral_cellTensorWave_potential_eq b w e _ hI hSep]
    simp only [hOne, Finset.prod_const_one, mul_one]
  have hEnergy (γ : ∀ j, Ω j) :
      cuttingEuclideanCellEnergy b.side v (A γ) = ∑ j, cuttingEuclideanCellEnergy b.side v (F j (γ j)) := by
    cases hv : v with
    | hardSphere a => simpa only [hv, cuttingEuclideanCellEnergy, add_zero] using hKin γ
    | bounded w =>
      simp only [cuttingEuclideanCellEnergy, Finset.sum_add_distrib]
      rw [hKin, hPot w hv]
  have hTrace := interactionPartitionFunction_ge_of_cuttingEuclideanTrials b v T A hAF
    (fun γ ↦ hCpt _ (hAC γ)) hAC hASymm hAllowed (fun γ δ ↦ by
      by_cases h : γ = δ
      · simpa only [ite_eq_left h] using hO γ δ
      · simpa only [ite_eq_right h] using hO γ δ)
  have hSummand (γ : ∀ j, Ω j) :
      boltzmannWeight (fun δ ↦ cuttingEuclideanCellEnergy b.side v (A δ)) T γ =
        ∏ j, boltzmannWeight (fun x ↦ cuttingEuclideanCellEnergy b.side v (F j x)) T (γ j) := by
    simp only [boltzmannWeight, hEnergy]
    rw [← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  simp_rw [hSummand] at hTrace
  exact (Fintype.prod_sum (fun j q ↦ boltzmannWeight (fun x ↦ cuttingEuclideanCellEnergy b.side v (F j x)) T q)).le.trans hTrace

end
end BoseEinstein
