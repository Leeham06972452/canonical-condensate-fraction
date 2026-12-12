import BoseEinstein.CuttingBoundedCellTrace
import BoseEinstein.CuttingCellPotentialIntegral
import BoseEinstein.IdealAnnulusCellProduct

/-!
# Tiling with interacting smooth cell trials

Disjoint cell assignments preserve the Bessel property. The full
bounded interaction contributes to each local Boltzmann energy, while
the gap removes interaction terms between distinct cells.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private theorem integrable_boundedPotential_mul_sq (b : Box) (w : BoundedRepulsion)
    {F : LiftedConfiguration b → ℝ} (hF : Integrable (fun X ↦ F X ^ 2)) :
    Integrable (fun X ↦ (Interaction.bounded w).pairEnergy b (projectConfiguration b X) * F X ^ 2) := by
  let v := Interaction.bounded w
  obtain ⟨C, _, hC⟩ := v.pairEnergy_bounded b
  have hP : Measurable (projectConfiguration b) := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact AddCircle.measurable_mk'.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
  let U (X : LiftedConfiguration b) := v.pairEnergy b (projectConfiguration b X)
  have hU : Measurable U := (v.measurable_pairEnergy b).comp hP
  apply (hF.const_mul C).mono' (hU.aestronglyMeasurable.mul hF.aestronglyMeasurable)
  refine Filter.Eventually.of_forall (fun X ↦ ?_)
  change ‖U X * F X ^ 2‖ ≤ C * F X ^ 2
  rw [Real.norm_of_nonneg (mul_nonneg (v.pairEnergy_nonneg b _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hC _) (sq_nonneg _)

private theorem integrable_mul_of_continuous_compact {b : Box} {F G : LiftedConfiguration b → ℝ}
    (hF : Continuous F) (hG : Continuous G) (hK : HasCompactSupport F) :
    Integrable (fun X ↦ F X * G X) := by
  have h : Continuous (F * G) := hF.mul hG
  have hS : HasCompactSupport (F * G) := hK.mul_right
  exact h.integrable_of_hasCompactSupport hS

private theorem integrable_sq_of_continuous_compact {b : Box} {F : LiftedConfiguration b → ℝ}
    (hF : Continuous F) (hK : HasCompactSupport F) : Integrable (fun X ↦ F X ^ 2) := by
  simp only [pow_two]
  exact integrable_mul_of_continuous_compact hF hF hK

open Classical in
set_option maxHeartbeats 1150000 in
/-- Finite orthonormal interacting Dirichlet trials in separated cells
give a product lower bound for the bounded canonical trace. -/
theorem boundedPartitionFunction_ge_of_interacting_cellFamilies {α : Type*} [Fintype α]
    {κ Ω : α → Type*} [∀ j, Fintype (κ j)] [∀ j, Fintype (Ω j)]
    (b : Box) (w : BoundedRepulsion) (T : Temperature) (e : Fin b.particles ≃ Σ j, κ j)
    (C : α → Set (Fin 3 → ℝ)) (hClosed : ∀ j, IsClosed (C j))
    (hDis : Pairwise (fun a d ↦ Disjoint (C a) (C d)))
    (hChart : ∀ j x, x ∈ C j → ∀ k, 0 < x k ∧ x k < b.side.val)
    (hCross : ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, w.range <
      torusDistance b.side (fun k ↦ (x k : AddCircle b.side.val)) (fun k ↦ (y k : AddCircle b.side.val)))
    (F : ∀ j, Ω j → (κ j → Fin 3 → ℝ) → ℝ)
    (hF : ∀ j a, ContDiff ℝ smoothOrder (F j a))
    (hSymm : ∀ j a (σ : Equiv.Perm (κ j)) X, F j a (X ∘ σ) = F j a X)
    (hSup : ∀ j a, Function.support (F j a) ⊆ univ.pi (fun _ ↦ C j))
    (hOrth : ∀ j a d, (∫ X, F j a X * F j d X) = if a = d then 1 else 0) :
    (∏ j, ∑ a : Ω j, trialBoltzmannWeight T 1
      ((∑ p : κ j × Fin 3, ∫ X, fderiv ℝ (F j a) X (cellDirection p) ^ 2) +
        ∫ X, cuttingCellPotential b.side w X * F j a X ^ 2)) ≤
      interactionPartitionFunction b (.bounded w) T := by
  classical
  let τ (i : Fin b.particles) := (e i).1
  let G (γ : ∀ j, Ω j) := cellTensorWave e (fun j ↦ F j (γ j))
  let S (γ : ∀ j, Ω j) := symmetrizeCellWave τ (G γ)
  let Z (γ : ∀ j, Ω j) (X : LiftedConfiguration b) : ℂ := S γ X
  let v := Interaction.bounded w
  let U (X : LiftedConfiguration b) := v.pairEnergy b (projectConfiguration b X)
  have hG (γ : ∀ j, Ω j) : ContDiff ℝ smoothOrder (G γ) :=
    contDiff_cellTensorWave e (fun j ↦ hF j (γ j))
  have hGS (γ : ∀ j, Ω j) : Function.support (G γ) ⊆ univ.pi (fun i ↦ C (τ i)) :=
    support_cellTensorWave_subset e C (fun j ↦ hSup j (γ j))
  have hGC (γ : ∀ j, Ω j) : tsupport (G γ) ⊆ fundamentalConfigurationInterior b := by
    have hSup := closure_minimal (hGS γ) (isClosed_set_pi (fun i _ ↦ hClosed (τ i)))
    exact fun X hX i k ↦ hChart (τ i) (X i) (mem_univ_pi.1 (hSup hX) i) k
  have hCpt (H : LiftedConfiguration b → ℝ) (h : tsupport H ⊆ fundamentalConfigurationInterior b) :
      HasCompactSupport H := by
    apply (isCompact_Icc (a := (0 : LiftedConfiguration b)) (b := fun _ _ ↦ b.side.val)).of_isClosed_subset
      (isClosed_tsupport H)
    exact fun X hx ↦ ⟨fun i k ↦ (h hx i k).1.le, fun i k ↦ (h hx i k).2.le⟩
  have hS (γ : ∀ j, Ω j) : ContDiff ℝ smoothOrder (S γ) := contDiff_symmetrizeCellWave τ (hG γ)
  have hSC (γ : ∀ j, Ω j) : tsupport (S γ) ⊆ fundamentalConfigurationInterior b := by
    have hs := closure_minimal (support_symmetrizeCellWave_subset τ C (hGS γ))
      (isClosed_iUnion_of_finite (fun a : CellAssignment τ ↦ isClosed_set_pi (fun i _ ↦ hClosed (a.val i))))
    intro X hX i k
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hs hX)
    exact hChart (a.val i) (X i) (mem_univ_pi.mp ha i) k
  have hZC (γ : ∀ j, Ω j) : tsupport (Z γ) ⊆ fundamentalConfigurationInterior b := by
    have hSupp : Function.support (Z γ) ⊆ Function.support (S γ) := by
      intro X hX hz
      change Z γ X ≠ 0 at hX
      exact hX (by simp [Z, hz])
    exact (closure_mono hSupp).trans (hSC γ)
  have hZK (γ : ∀ j, Ω j) : HasCompactSupport (Z γ) :=
    (isCompact_Icc (a := (0 : LiftedConfiguration b)) (b := fun _ _ ↦ b.side.val)).of_isClosed_subset
      (isClosed_tsupport _) (fun X hX ↦
        ⟨fun i k ↦ (hZC γ hX i k).1.le, fun i k ↦ (hZC γ hX i k).2.le⟩)
  have hZS (γ : ∀ j, Ω j) : ContDiff ℝ smoothOrder (Z γ) := Complex.ofRealCLM.contDiff.comp (hS γ)
  have hZSymm (γ : ∀ j, Ω j) (σ : Equiv.Perm (Fin b.particles)) (X : LiftedConfiguration b) :
      Z γ (X ∘ σ) = Z γ X := congrArg Complex.ofReal
    (symmetrizeCellWave_permute τ (fun s hs Y ↦ cellTensorWave_permute e
      (fun j ↦ hSymm j (γ j)) s hs Y) σ X)
  have hSN (γ : ∀ j, Ω j) : MemLp (S γ) 2 volume :=
    (hS γ).continuous.memLp_of_hasCompactSupport (hCpt _ (hSC γ))
  have hSO (γ δ : ∀ j, Ω j) : (∫ X, S γ X * S δ X) = if γ = δ then 1 else 0 := by
    have hI : Integrable (fun X ↦ G γ X * G δ X) :=
      integrable_mul_of_continuous_compact (b := b) (F := G γ) (G := G δ)
        (hG γ).continuous (hG δ).continuous (hCpt _ (hGC γ))
    rw [show (∫ X, S γ X * S δ X) = (∫ X, G γ X * G δ X) from
      integral_symmetrizeCellWave_mul τ C hDis (hGS γ) (hGS δ) hI,
      show (∫ X, G γ X * G δ X) = _ from integral_cellTensorWave_mul e _ _]
    simp_rw [hOrth]
    by_cases h : γ = δ
    · subst δ
      simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
      rw [ite_eq_right h]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  let f (γ : ∀ j, Ω j) := boundedEuclideanCellSmoothTest b w (Z γ) (hZS γ) (hZK γ) (hZC γ)
  have hLift : Orthonormal ℂ (fun γ ↦ liftedRealCellL2 b (S γ) (hSN γ)) :=
    orthonormal_liftedRealCellL2 b S hSN
      (fun γ ↦ (subset_closure.trans (hSC γ)).trans (fundamentalConfigurationInterior_subset_box b)) (by
        intro γ δ
        by_cases h : γ = δ
        · simpa only [ite_eq_left h] using hSO γ δ
        · simpa only [ite_eq_right h] using hSO γ δ)
  have hEq (γ : ∀ j, Ω j) : (f γ).jet.1 = liftedRealCellL2 b (S γ) (hSN γ) := by
    apply Lp.ext
    filter_upwards [(f γ).memLp.coeFn_toLp, ae_liftedRealCellL2 b (S γ) (hSN γ)] with X h₁ h₂
    exact h₁.trans h₂.symm
  have hB (x : ConfigurationL2 b) : (∑ γ, ‖⟪(f γ).jet.1, x⟫_ℂ‖ ^ 2) ≤ ‖x‖ ^ 2 := by
    simp_rw [hEq]
    exact hLift.sum_inner_products_le x
  have hTrace := interactionPartitionFunction_ge_of_boundedEuclideanBesselTrials b w T
    Z hZS hZK hZC hZSymm hB
  have hOne (γ : ∀ j, Ω j) (j : α) : (∫ X, F j (γ j) X ^ 2) = 1 := by
    simpa only [pow_two, ite_true] using hOrth j (γ j) (γ j)
  have hNorm (γ : ∀ j, Ω j) : (∫ X, ‖Z γ X‖ ^ 2) = 1 := by
    simp only [Z, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simpa only [pow_two, ite_true] using hSO γ γ
  have hDeriv (γ : ∀ j, Ω j) (X d : LiftedConfiguration b) :
      fderiv ℝ (Z γ) X d = (fderiv ℝ (S γ) X d : ℂ) :=
    congrArg (fun D : LiftedConfiguration b →L[ℝ] ℂ ↦ D d)
      (Complex.ofRealCLM.hasFDerivAt.comp X ((hS γ).differentiable (by simp) X).hasFDerivAt).fderiv
  have hKin (γ : ∀ j, Ω j) : (∑ p : Direction b, ∫ X,
      ‖fderiv ℝ (Z γ) X (Pi.single p.1 (Pi.single p.2 1))‖ ^ 2) =
        ∑ j, ∑ p : κ j × Fin 3, ∫ X, fderiv ℝ (F j (γ j)) X (cellDirection p) ^ 2 := by
    simp only [hDeriv, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    change (∑ p : Direction b, ∫ X, fderiv ℝ (S γ) X (cellDirection p) ^ 2) = _
    rw [show (∑ p : Direction b, ∫ X, fderiv ℝ (S γ) X (cellDirection p) ^ 2) =
      ∑ p : Direction b, ∫ X, fderiv ℝ (G γ) X (cellDirection p) ^ 2 from
      sum_integral_fderiv_symmetrizeCellWave_sq τ (hG γ) (hCpt _ (hGC γ)) C hClosed hDis (hGS γ)]
    rw [sum_integral_fderiv_cellTensorWave_sq e (fun j ↦ (hF j (γ j)).differentiable (by simp))
      (fun j ↦ (hOne γ j).symm ▸ zero_lt_one)]
    simp only [hOne, Finset.prod_const_one, div_one, one_mul]
  have hV (γ : ∀ j, Ω j) : (∫ X, U X * ‖Z γ X‖ ^ 2) =
      ∑ j, ∫ X, cuttingCellPotential b.side w X * F j (γ j) X ^ 2 := by
    have hI : Integrable (fun X ↦ G γ X ^ 2) :=
      integrable_sq_of_continuous_compact (hG γ).continuous (hCpt _ (hGC γ))
    have hP : Integrable (fun X ↦ U X * G γ X ^ 2) := integrable_boundedPotential_mul_sq b w hI
    have hNorm : ∀ X : LiftedConfiguration b, ‖Z γ X‖ ^ 2 = S γ X ^ 2 := by
      intro X
      simp only [Z, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hNorm, show (∫ X, U X * S γ X ^ 2) = ∫ X, U X * G γ X ^ 2 from
      integral_symmetrizeCellWave_weighted_sq τ C hDis (hGS γ) (boundedPairEnergy_cellRelabel_invariant b w) hP]
    have hSep (X : LiftedConfiguration b) (hX : X ∈ Function.support (G γ))
        (i j : Fin b.particles) (hij : (e i).1 ≠ (e j).1) :
        w.range < torusDistance b.side (projectConfiguration b X i) (projectConfiguration b X j) :=
      hCross _ _ hij (X i) (mem_univ_pi.mp (hGS γ hX) i) (X j) (mem_univ_pi.mp (hGS γ hX) j)
    change (∫ X, v.pairEnergy b (projectConfiguration b X) * G γ X ^ 2) = _
    rw [integral_cellTensorWave_potential_eq_mul_sum b w e _ hI hSep (fun j ↦ (hOne γ j).symm ▸ zero_lt_one)]
    simp only [hOne, Finset.prod_const_one, div_one, one_mul]
  let E (j : α) (a : Ω j) :=
    (∑ p : κ j × Fin 3, ∫ X, fderiv ℝ (F j a) X (cellDirection p) ^ 2) +
      ∫ X, cuttingCellPotential b.side w X * F j a X ^ 2
  have hWeight (γ : ∀ j, Ω j) : trialBoltzmannWeight T (∫ X, ‖Z γ X‖ ^ 2)
      ((∑ p : Direction b, ∫ X, ‖fderiv ℝ (Z γ) X (Pi.single p.1 (Pi.single p.2 1))‖ ^ 2) +
        ∫ X, U X * ‖Z γ X‖ ^ 2) =
        ∏ j, trialBoltzmannWeight T 1 (E j (γ j)) := by
    rw [hNorm, hKin, hV, ← Finset.sum_add_distrib]
    have h := trialBoltzmannWeight_cellProduct T (fun _ : α ↦ (1 : ℝ)) (fun j ↦ E j (γ j)) (fun _ ↦ zero_lt_one)
    simpa only [Finset.prod_const_one, div_one, one_mul] using h
  change (∑ γ, trialBoltzmannWeight T (∫ X, ‖Z γ X‖ ^ 2)
    ((∑ p : Direction b, ∫ X, ‖fderiv ℝ (Z γ) X (Pi.single p.1 (Pi.single p.2 1))‖ ^ 2) +
      ∫ X, U X * ‖Z γ X‖ ^ 2)) ≤ _ at hTrace
  simp_rw [hWeight] at hTrace
  exact (Fintype.prod_sum (fun j a ↦ trialBoltzmannWeight T 1 (E j a))).le.trans hTrace

end
end BoseEinstein
