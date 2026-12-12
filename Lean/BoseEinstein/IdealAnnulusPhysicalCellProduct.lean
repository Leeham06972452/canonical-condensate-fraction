import BoseEinstein.IdealAnnulusCellMultipliers
import BoseEinstein.IdealAnnulusPhysicalBessel
import BoseEinstein.IdealAnnulusCellProduct

/-!
# Partition lower bounds from localized cell families

Symmetrizing the tensor of the local trials preserves its norm and
kinetic energy. Distinct cells are separated and a common contraction
preserves the Bessel estimate for the original orthonormal tensor family.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private theorem tsupport_symmetrizeCellWave_subset {ι α : Type*} [Fintype ι] [Fintype α]
    (τ : ι → α) (F : (ι → Fin 3 → ℝ) → ℝ) :
    tsupport (symmetrizeCellWave τ F) ⊆ ⋃ v : CellAssignment τ, cellRelabel v.representative.symm ⁻¹' tsupport F := by
  refine closure_minimal ?_ (isClosed_iUnion_of_finite fun v ↦
    (isClosed_tsupport F).preimage (cellRelabel v.representative.symm).continuous)
  intro X hX
  by_contra h
  have hzero (v : CellAssignment τ) : assignedCellWave F v X = 0 := by
    change F (cellRelabel v.representative.symm X) = 0
    exact image_eq_zero_of_notMem_tsupport fun hV ↦ h (mem_iUnion.2 ⟨v, hV⟩)
  exact hX (by simp only [symmetrizeCellWave, hzero, Finset.sum_const_zero, mul_zero])

private theorem tsupport_cellTensorWave_subset {ι α : Type*} [Fintype α] {κ : α → Type*}
    (e : ι ≃ Σ j, κ j) (F : ∀ j, (κ j → Fin 3 → ℝ) → ℝ) :
    tsupport (cellTensorWave e F) ⊆ ⋂ j, gatherCell e j ⁻¹' tsupport (F j) := by
  refine closure_minimal ?_ (isClosed_iInter fun j ↦ (isClosed_tsupport (F j)).preimage (gatherCell e j).continuous)
  intro X hX
  refine mem_iInter.2 fun j ↦ ?_
  by_contra h
  exact hX (Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_notMem_tsupport h))

private theorem integrability_of_bounded_cellWave (b : Box) {F : LiftedConfiguration b → ℝ} {p : ℝ≥0∞}
    (hF : Measurable F) (hB : ∃ M : ℝ, ∀ X, ‖F X‖ ≤ M)
    (hS : Function.support F ⊆ fundamentalConfigurationInterior b) : MemLp F p volume := by
  let K : Set (LiftedConfiguration b) := Icc 0 (fun _ _ ↦ b.side.val)
  have hFin : volume K ≠ ∞ := (isCompact_Icc (a := (0 : LiftedConfiguration b))
    (b := fun _ _ ↦ b.side.val)).measure_lt_top.ne
  obtain ⟨M, hM⟩ := hB
  refine (memLp_top_of_bound hF.aestronglyMeasurable M (Filter.Eventually.of_forall hM)).mono_exponent_of_measure_support_ne_top
    (s := K) ?_ hFin le_top
  intro X hX
  apply Function.notMem_support.1
  intro h
  exact hX ⟨fun i j ↦ (hS h i j).1.le, fun i j ↦ (hS h i j).2.le⟩

open Classical in
/-- A finite collection of disjoint physical cells admits the product
partition bound from its separated local trial families. -/
theorem interactionPartitionFunction_ge_of_cellFamilies {α : Type*} [Fintype α]
    {κ Ω : α → Type*} [∀ j, Fintype (κ j)] [∀ j, Fintype (Ω j)]
    (b : Box) (v : Interaction) (T : Temperature) (e : Fin b.particles ≃ Σ j, κ j)
    (C : α → Set (Fin 3 → ℝ)) (hClosed : ∀ j, IsClosed (C j))
    (hDis : Pairwise (fun a d ↦ Disjoint (C a) (C d)))
    (hChart : ∀ j x, x ∈ C j → ∀ k, 0 < x k ∧ x k < b.side.val)
    (hCross : ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, confinementRange v <
      torusDistance b.side (fun k ↦ (x k : AddCircle b.side.val)) (fun k ↦ (y k : AddCircle b.side.val)))
    (F G : ∀ j, Ω j → (κ j → Fin 3 → ℝ) → ℝ)
    (hF : ∀ j a, ContDiff ℝ smoothOrder (F j a))
    (hSymm : ∀ j a (σ : Equiv.Perm (κ j)) X, F j a (X ∘ σ) = F j a X)
    (hGSup : ∀ j a, Function.support (G j a) ⊆ univ.pi (fun _ ↦ C j))
    (hSep : ∀ j a, ∀ X ∈ tsupport (F j a), ∀ i k, i ≠ k →
      confinementRange v < torusDistance b.side (fun p ↦ (X i p : AddCircle b.side.val))
        (fun p ↦ (X k p : AddCircle b.side.val)))
    (hG : ∀ j a, Measurable (G j a))
    (hBound : ∀ j a, ∃ M : ℝ, ∀ X, ‖G j a X‖ ≤ M)
    (hOrth : ∀ j a d, (∫ X, G j a X * G j d X) = if a = d then 1 else 0)
    (c : ∀ j, (κ j → Fin 3 → ℝ) → ℝ) (hMeas : ∀ j, Measurable (c j))
    (hc : ∀ j X, c j X ∈ Icc 0 1) (hEq : ∀ j a X, F j a X = c j X * G j a X)
    (hPos : ∀ j a, 0 < ∫ X, F j a X ^ 2) :
    (∏ j, ∑ a : Ω j, trialBoltzmannWeight T (∫ X, F j a X ^ 2) (∑ p : κ j × Fin 3,
      ∫ X, fderiv ℝ (F j a) X (cellDirection p) ^ 2)) ≤ interactionPartitionFunction b v T := by
  classical
  let τ (i : Fin b.particles) := (e i).1
  let f (γ : ∀ j, Ω j) := cellTensorWave e (fun j ↦ F j (γ j))
  let g (γ : ∀ j, Ω j) := cellTensorWave e (fun j ↦ G j (γ j))
  let A (γ : ∀ j, Ω j) := symmetrizeCellWave τ (f γ)
  let B (γ : ∀ j, Ω j) := symmetrizeCellWave τ (g γ)
  let m := cellTensorWave e c
  let M := symmetrizedCellCutoff τ C m
  have hGPos (γ : ∀ j, Ω j) : Function.support (g γ) ⊆ univ.pi (fun i ↦ C (τ i)) :=
    support_cellTensorWave_subset e C (fun j ↦ hGSup j (γ j))
  have hFPos (γ : ∀ j, Ω j) : Function.support (f γ) ⊆ univ.pi (fun i ↦ C (τ i)) := by
    apply support_cellTensorWave_subset e C
    intro j
    exact (show Function.support (F j (γ j)) ⊆ Function.support (G j (γ j)) from
      fun X hx hz ↦ hx (by rw [hEq, hz, mul_zero])).trans (hGSup j (γ j))
  have hCut (γ : ∀ j, Ω j) (x : LiftedConfiguration b) : f γ x = m x * g γ x := by
    simp only [f, m, g, cellTensorWave, hEq, Finset.prod_mul_distrib]
  have hMC (x : LiftedConfiguration b) : m x ∈ Icc (0 : ℝ) 1 :=
    ⟨Finset.prod_nonneg fun j _ ↦ (hc j _).1,
      Finset.prod_le_one₀ (fun j _ ↦ (hc j _).1) (fun j _ ↦ (hc j _).2)⟩
  have hMM : Measurable m := Finset.measurable_prod Finset.univ fun j _ ↦
    (hMeas j).comp (gatherCell e j).continuous.measurable
  have hFCL (γ : ∀ j, Ω j) : tsupport (f γ) ⊆ univ.pi (fun i ↦ C (τ i)) :=
    closure_minimal (hFPos γ) (isClosed_set_pi fun i _ ↦ hClosed (τ i))
  have hPossep (γ : ∀ j, Ω j) (X : LiftedConfiguration b) (hX : X ∈ tsupport (f γ))
      (i k : Fin b.particles) (hik : i ≠ k) : confinementRange v <
        torusDistance b.side (projectConfiguration b X i) (projectConfiguration b X k) := by
    have hIn := mem_univ_pi.1 (hFCL γ hX)
    by_cases hij : τ i = τ k
    · generalize hi : e i = ei
      generalize hk : e k = ek
      obtain ⟨j, p⟩ := ei
      obtain ⟨j', q⟩ := ek
      have hEq : j = j' := by simpa only [τ, hi, hk] using hij
      subst j'
      have hI : e.symm ⟨j, p⟩ = i := e.symm_apply_eq.2 hi.symm
      have hK : e.symm ⟨j, q⟩ = k := e.symm_apply_eq.2 hk.symm
      have hNe : p ≠ q := fun h ↦ hik (hI.symm.trans (h.symm ▸ hK))
      have hD := hSep j (γ j) (gatherCell e j X)
        (mem_iInter.1 (tsupport_cellTensorWave_subset e _ hX) j) p q hNe
      change confinementRange v < torusDistance b.side (fun p ↦ (X i p : AddCircle b.side.val))
        (fun p ↦ (X k p : AddCircle b.side.val))
      simpa only [gatherCell_apply, hI, hK] using hD
    · exact hCross (τ i) (τ k) hij (X i) (hIn i) (X k) (hIn k)
  have hAT (γ : ∀ j, Ω j) : tsupport (A γ) ⊆
      ⋃ v : CellAssignment τ, univ.pi (fun i ↦ C (v.val i)) :=
    closure_minimal (support_symmetrizeCellWave_subset τ C (hFPos γ))
      (isClosed_iUnion_of_finite fun v ↦ isClosed_set_pi fun i _ ↦ hClosed (v.val i))
  have hInChart {X : LiftedConfiguration b}
      (hX : X ∈ ⋃ v : CellAssignment τ, univ.pi (fun i ↦ C (v.val i))) :
      X ∈ fundamentalConfigurationInterior b := by
    obtain ⟨w, hw⟩ := mem_iUnion.1 hX
    exact fun i k ↦ hChart (w.val i) (X i) (mem_univ_pi.1 hw i) k
  have hAC (γ : ∀ j, Ω j) : tsupport (A γ) ⊆ fundamentalConfigurationInterior b :=
    fun _ hX ↦ hInChart (hAT γ hX)
  have hBC (γ : ∀ j, Ω j) : Function.support (B γ) ⊆ fundamentalConfigurationInterior b :=
    fun _ hX ↦ hInChart (support_symmetrizeCellWave_subset τ C (hGPos γ) hX)
  have hAK (γ : ∀ j, Ω j) : HasCompactSupport (A γ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) fun _ hX ↦
      ⟨fun i p ↦ (hAC γ hX i p).1.le, fun i p ↦ (hAC γ hX i p).2.le⟩
  have hAF (γ : ∀ j, Ω j) : ContDiff ℝ smoothOrder (A γ) :=
    contDiff_symmetrizeCellWave τ (contDiff_cellTensorWave e (fun j ↦ hF j (γ j)))
  have hAS (γ : ∀ j, Ω j) (σ : Equiv.Perm (Fin b.particles)) (X : LiftedConfiguration b) :
      A γ (X ∘ σ) = A γ X :=
    symmetrizeCellWave_permute τ (fun s hs Y ↦ cellTensorWave_permute e
      (fun j ↦ hSymm j (γ j)) s hs Y) σ X
  have hASep (γ : ∀ j, Ω j) (X : LiftedConfiguration b) (hX : X ∈ tsupport (A γ))
      (i k : Fin b.particles) (hik : i ≠ k) : confinementRange v <
        torusDistance b.side (projectConfiguration b X i) (projectConfiguration b X k) := by
    obtain ⟨w, hw⟩ := mem_iUnion.1 (tsupport_symmetrizeCellWave_subset τ (f γ) hX)
    have h := hPossep γ (cellRelabel w.representative.symm X) hw (w.representative i)
      (w.representative k) (w.representative.injective.ne hik)
    change confinementRange v < torusDistance b.side
      (fun p ↦ (cellRelabel w.representative.symm X (w.representative i) p : AddCircle b.side.val))
      (fun p ↦ (cellRelabel w.representative.symm X (w.representative k) p : AddCircle b.side.val)) at h
    change confinementRange v < torusDistance b.side (fun p ↦ (X i p : AddCircle b.side.val))
      (fun p ↦ (X k p : AddCircle b.side.val))
    simpa only [cellRelabel_apply, Equiv.symm_apply_apply] using h
  have hBdd (γ : ∀ j, Ω j) : ∃ K : ℝ, 0 ≤ K ∧ ∀ X : LiftedConfiguration b, ‖g γ X‖ ≤ K := by
    choose K hK using fun j ↦ hBound j (γ j)
    refine ⟨∏ j, max 0 (K j), Finset.prod_nonneg fun j _ ↦ le_max_left _ _, fun X ↦ ?_⟩
    exact (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _)
      (fun j _ ↦ (hK j _).trans (le_max_right _ _)))
  have hGMeas (γ : ∀ j, Ω j) : Measurable (g γ) :=
    Finset.measurable_prod Finset.univ fun j _ ↦ (hG j (γ j)).comp (gatherCell e j).continuous.measurable
  have hBLp (γ : ∀ j, Ω j) : MemLp (B γ) 2 volume := by
    obtain ⟨K, _, hK⟩ := hBdd γ
    apply integrability_of_bounded_cellWave b _ _ (hBC γ)
    · exact measurable_const.mul (Finset.measurable_sum Finset.univ fun w _ ↦
        (hGMeas γ).comp (cellRelabel w.representative.symm).continuous.measurable)
    · refine ⟨‖(Real.sqrt (Fintype.card (CellAssignment τ)))⁻¹‖ * ∑ _ : CellAssignment τ, K, fun X ↦ ?_⟩
      unfold B symmetrizeCellWave
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ hK _)) (norm_nonneg _)
  have hOrthB (γ δ : ∀ j, Ω j) : (∫ X, B γ X * B δ X) = if γ = δ then 1 else 0 := by
    have hI : Integrable (fun X ↦ g γ X * g δ X) := by
      obtain ⟨K, hK, hK'⟩ := hBdd γ
      obtain ⟨L, hL, hL'⟩ := hBdd δ
      apply memLp_one_iff_integrable.1
      refine integrability_of_bounded_cellWave b ((hGMeas γ).mul (hGMeas δ)) ⟨K * L, fun X ↦ ?_⟩ ?_
      · rw [norm_mul]
        exact mul_le_mul (hK' X) (hL' X) (norm_nonneg _) hK
      · intro X hX i k
        exact hChart (τ i) (X i) (mem_univ_pi.1 (hGPos γ (mul_ne_zero_iff.1 hX).1) i) k
    rw [show (∫ X, B γ X * B δ X) = ∫ X, g γ X * g δ X from
      integral_symmetrizeCellWave_mul τ C hDis (hGPos γ) (hGPos δ) hI,
      show (∫ X, g γ X * g δ X) = _ from integral_cellTensorWave_mul e _ _]
    simp_rw [hOrth]
    by_cases h : γ = δ
    · subst δ
      simp only [↓reduceIte, Finset.prod_const_one]
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
      rw [ite_eq_right h]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  have hMul (γ : ∀ j, Ω j) (X : LiftedConfiguration b) : A γ X = M X * B γ X := by
    change symmetrizeCellWave τ (f γ) X = _
    rw [funext (hCut γ)]
    exact symmetrizeCellWave_cutoff τ C hDis m (hGPos γ) X
  have hTrace := interactionPartitionFunction_ge_of_realCellCutoff b v T A B hAF hAK hAC hAS hASep hBLp
    (fun γ ↦ (hBC γ).trans (fundamentalConfigurationInterior_subset_box b)) (fun γ δ ↦ by
      by_cases h : γ = δ <;> simpa only [ite_eq_left, ite_eq_right, h] using hOrthB γ δ)
    (measurable_symmetrizedCellCutoff τ C (fun j ↦ (hClosed j).measurableSet) hMM)
    (symmetrizedCellCutoff_mem_Icc τ C hDis hMC) hMul
  have hNF (γ : ∀ j, Ω j) : (∫ X, A γ X ^ 2) = ∏ j, ∫ X, F j (γ j) X ^ 2 := by
    have hFK : HasCompactSupport (f γ) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
        (fun _ hX ↦ ⟨fun i k ↦ (hChart (τ i) _ (mem_univ_pi.1 (hFCL γ hX) i) k).1.le,
          fun i k ↦ (hChart (τ i) _ (mem_univ_pi.1 (hFCL γ hX) i) k).2.le⟩)
    have hI : Integrable (fun X ↦ f γ X * f γ X) :=
      ((contDiff_cellTensorWave e (fun j ↦ hF j (γ j))).continuous.mul
        (contDiff_cellTensorWave e (fun j ↦ hF j (γ j))).continuous).integrable_of_hasCompactSupport (hFK.mul_left)
    simp only [pow_two, A, integral_symmetrizeCellWave_mul τ C hDis (hFPos γ) (hFPos γ) hI, f,
      integral_cellTensorWave_mul]
  have hFKin (γ : ∀ j, Ω j) : (∑ p : Direction b, ∫ X, fderiv ℝ (A γ) X (cellDirection p) ^ 2) =
      (∏ j, ∫ X, F j (γ j) X ^ 2) * ∑ j, (∑ p : κ j × Fin 3,
        ∫ X, fderiv ℝ (F j (γ j)) X (cellDirection p) ^ 2) / (∫ X, F j (γ j) X ^ 2) := by
    have hFK : HasCompactSupport (f γ) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
        (fun _ hX ↦ ⟨fun i k ↦ (hChart (τ i) _ (mem_univ_pi.1 (hFCL γ hX) i) k).1.le,
          fun i k ↦ (hChart (τ i) _ (mem_univ_pi.1 (hFCL γ hX) i) k).2.le⟩)
    rw [show (∑ p : Direction b, ∫ X, fderiv ℝ (A γ) X (cellDirection p) ^ 2) =
      ∑ p : Direction b, ∫ X, fderiv ℝ (f γ) X (cellDirection p) ^ 2 from
      sum_integral_fderiv_symmetrizeCellWave_sq τ (contDiff_cellTensorWave e (fun j ↦ hF j (γ j))) hFK
        C hClosed hDis (hFPos γ)]
    exact sum_integral_fderiv_cellTensorWave_sq e (fun j ↦ (hF j (γ j)).differentiable (by simp))
      (fun j ↦ hPos j (γ j))
  change (∑ γ, trialBoltzmannWeight T (∫ X, A γ X ^ 2)
    (∑ p : Direction b, ∫ X, fderiv ℝ (A γ) X (cellDirection p) ^ 2)) ≤ _ at hTrace
  have hWeight (γ : ∀ j, Ω j) : trialBoltzmannWeight T (∫ X, A γ X ^ 2)
      (∑ p : Direction b, ∫ X, fderiv ℝ (A γ) X (cellDirection p) ^ 2) =
      ∏ j, trialBoltzmannWeight T (∫ X, F j (γ j) X ^ 2)
        (∑ p : κ j × Fin 3, ∫ X, fderiv ℝ (F j (γ j)) X (cellDirection p) ^ 2) := by
    rw [hNF, hFKin]
    exact trialBoltzmannWeight_cellProduct T _ _ (fun j ↦ hPos j (γ j))
  simp_rw [hWeight] at hTrace
  rw [Fintype.prod_sum]
  exact hTrace

end
end BoseEinstein
