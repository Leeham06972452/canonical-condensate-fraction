import BoseEinstein.ScatteringTrialFiniteModeAmplitude
import BoseEinstein.ScatteringTrialPhysicalForms

/-!
# The finite-mode coherent wave in the physical occupation basis

The position-space tensor power and the product of oscillator
coefficients have identical normalized occupation expansions.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate BigOperators
open private occupationRepresentative occupationWave_ae_representative
  from BoseEinstein.ScatteringTrialPhysicalForms

noncomputable section

/-- The physical occupations supported by a finite set of modes. -/
abbrev ScatteringFiniteModeOccupation (A : Finset Mode) (n : ℕ) :=
  {a : Occupation n // a.counts.support ⊆ A}

private def scatteringFiniteAssignmentOccupation (A : Finset Mode) (n : ℕ) (k : Fin n → A) :
    ScatteringFiniteModeOccupation A n := by
  let a := assignmentOccupation (Subtype.val ∘ k)
  refine ⟨a, ?_⟩
  intro m hm
  have hC := Finsupp.mem_support_iff.mp hm
  rw [assignmentOccupation_count] at hC
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hC)
  have hi : (k i.val).val = m := i.property
  rw [← hi]
  exact (k i.val).property

private def scatteringFiniteAssignmentEquiv (A : Finset Mode) (n : ℕ) :
    (Fin n → A) ≃ Σ a : ScatteringFiniteModeOccupation A n, AssignmentFiber a.val where
  toFun k := ⟨scatteringFiniteAssignmentOccupation A n k, ⟨Subtype.val ∘ k, rfl⟩⟩
  invFun a i := ⟨a.2.val i, a.1.property (mem_support_of_assignmentFiber a.2 i)⟩
  left_inv k := funext fun _ ↦ Subtype.ext rfl
  right_inv a := by
    have h : scatteringFiniteAssignmentOccupation A n
        (fun i ↦ ⟨a.2.val i, a.1.property (mem_support_of_assignmentFiber a.2 i)⟩) = a.1 :=
      Subtype.ext a.2.property
    apply Sigma.ext h
    refine (Subtype.heq_iff_coe_eq (fun x ↦ ?_)).2 rfl
    change assignmentOccupation x = (scatteringFiniteAssignmentOccupation A n
        (fun i ↦ ⟨a.2.val i, a.1.property (mem_support_of_assignmentFiber a.2 i)⟩)).val ↔
      assignmentOccupation x = a.1.val
    rw [h]

instance (A : Finset Mode) (n : ℕ) : Finite (ScatteringFiniteModeOccupation A n) :=
  Finite.of_surjective (fun k : Fin n → A ↦ (scatteringFiniteAssignmentEquiv A n k).1)
    (fun a ↦ by
      let k : AssignmentFiber a.val := Classical.choice inferInstance
      exact ⟨(scatteringFiniteAssignmentEquiv A n).symm ⟨a, k⟩,
        congrArg Sigma.fst ((scatteringFiniteAssignmentEquiv A n).apply_symm_apply ⟨a, k⟩)⟩)

instance (A : Finset Mode) (n : ℕ) : Fintype (ScatteringFiniteModeOccupation A n) :=
  Fintype.ofFinite _

/-- The mode counts of one occupation in the finite set. -/
def scatteringFiniteModeCount {A : Finset Mode} {n : ℕ} (a : ScatteringFiniteModeOccupation A n)
    (k : A) : ℕ :=
  a.val.counts k.val

private theorem scatteringFiniteAssignment_prod {A : Finset Mode} {n : ℕ}
    (k : Fin n → A) (z : A → ℂ) :
    (∏ i, z (k i)) = ∏ m : A, z m ^ scatteringFiniteModeCount (scatteringFiniteAssignmentOccupation A n k) m := by
  classical
  rw [← Fintype.prod_fiberwise' k z]
  apply Finset.prod_congr rfl
  intro m _
  rw [Finset.prod_const, Finset.card_univ]
  congr 1
  change _ = (assignmentOccupation (Subtype.val ∘ k)).counts m.val
  rw [assignmentOccupation_count]
  apply Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) _)
  intro i
  exact ⟨fun h ↦ congrArg Subtype.val h, Subtype.ext⟩

private theorem scatteringFiniteOccupation_sqrt_factorial {A : Finset Mode} {n : ℕ}
    (a : ScatteringFiniteModeOccupation A n) :
    Real.sqrt (Fintype.card (AssignmentFiber a.val) : ℝ) *
      (∏ m : A, Real.sqrt ((scatteringFiniteModeCount a m).factorial : ℝ)) =
      Real.sqrt (n.factorial : ℝ) := by
  classical
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).1
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← Finset.prod_pow]
  simp_rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [scatteringFiniteModeCount]
  have hProduct : (∏ m ∈ a.val.counts.support, (a.val.counts m).factorial) =
      ∏ m ∈ A, (a.val.counts m).factorial := by
    apply Finset.prod_subset a.property
    intro k _ hk
    simp [Finsupp.notMem_support_iff.mp hk]
  rw [Finset.prod_coe_sort A (fun m ↦ ((a.val.counts m).factorial : ℝ))]
  have h := assignmentFiber_card_mul_occupation_factorials a.val
  rw [hProduct] at h
  exact_mod_cast h

private theorem scatteringFiniteCoherent_normalized_coefficient {A : Finset Mode} {n : ℕ}
    (a : ScatteringFiniteModeOccupation A n) (z : A → ℂ) :
    scatteringFiniteModeCoherent (scatteringFiniteModeCount a) z * occupationNormalization a.val =
      ((Real.exp (-(∑ k : A, ‖z k‖ ^ 2) / 2) : ℂ) / (Real.sqrt (n.factorial : ℝ) : ℂ)) *
        ∏ m : A, z m ^ scatteringFiniteModeCount a m := by
  simp only [scatteringFiniteModeCoherent, scatteringModeCoherent_apply, Finset.prod_div_distrib,
    Finset.prod_mul_distrib, occupationNormalization, Complex.ofReal_inv]
  have hExp : (∏ m : A, (Real.exp (-‖z m‖ ^ 2 / 2) : ℂ)) =
      (Real.exp (-(∑ k : A, ‖z k‖ ^ 2) / 2) : ℂ) := by
    rw [← Complex.ofReal_prod, ← Real.exp_sum]
    congr 2
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [hExp, ← Complex.ofReal_prod, ← div_eq_mul_inv, div_div, ← Complex.ofReal_mul,
    mul_comm (∏ m : A, Real.sqrt ((scatteringFiniteModeCount a m).factorial : ℝ)),
    scatteringFiniteOccupation_sqrt_factorial]
  ring

set_option maxHeartbeats 1500000 in
/-- The physical coherent wave in one particle sector is the sum of
normalized occupation waves with the corresponding oscillator
coefficients. -/
theorem coherentSectorAmplitude_scatteringFiniteMode (L : SideLength) (A : Finset Mode)
    (z : A → ℂ) (n : ℕ) (X : Configuration ⟨n, L⟩) :
    coherentSectorAmplitude volume (scatteringFiniteModeAmplitude L A z) n X =
      ∑ a : ScatteringFiniteModeOccupation A n,
        scatteringFiniteModeCoherent (scatteringFiniteModeCount a) z * occupationRepresentative ⟨n, L⟩ a.val X := by
  classical
  let b : Box := ⟨n, L⟩
  let c : ℂ := Real.exp (-(∑ k : A, ‖z k‖ ^ 2) / 2) / Real.sqrt (n.factorial : ℝ)
  rw [coherentSectorAmplitude, coherentIntensity_scatteringFiniteMode, Complex.ofReal_div]
  change c * (∏ i : Fin n, ∑ k : A, z k * planeWave L k.val (X i)) = _
  rw [Fintype.prod_sum (κ := fun _ : Fin n ↦ A), Finset.mul_sum]
  let g (k : Fin n → A) : ℂ := c * ∏ i, z (k i) * planeWave L (k i).val (X i)
  change (∑ k, g k) = _
  rw [← (scatteringFiniteAssignmentEquiv A n).symm.sum_comp g, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  simp only [occupationRepresentative, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  let f := (scatteringFiniteAssignmentEquiv A n).symm ⟨a, k⟩
  change c * (∏ i, z (f i) * planeWave L (f i).val (X i)) =
    (scatteringFiniteModeCoherent (scatteringFiniteModeCount a) z * occupationNormalization a.val) *
      configurationWave b k.val X
  have hf (i : Fin n) : (f i).val = k.val i := rfl
  have hOcc : scatteringFiniteAssignmentOccupation A n f = a :=
    congrArg Sigma.fst ((scatteringFiniteAssignmentEquiv A n).apply_symm_apply ⟨a, k⟩)
  rw [Finset.prod_mul_distrib, scatteringFiniteAssignment_prod, hOcc,
    scatteringFiniteCoherent_normalized_coefficient, configurationWave_eq_prod_planeWave]
  simp only [hf, c]
  ring

end
end BoseEinstein
