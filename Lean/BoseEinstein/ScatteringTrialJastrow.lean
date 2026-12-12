import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

/-!
# Pair and triple costs of a scattering product

The multiplier is a product over unordered pairs. Removing factors can
increase it, so the kinetic expansion can be controlled using weights
that depend on the complement of the marked pair or triple.
-/

namespace BoseEinstein

open scoped BigOperators

noncomputable section

variable {ι E : Type*} [Fintype ι] [LinearOrder ι] [NormedAddCommGroup E]

/-- One increasing representative of each unordered pair of labels. -/
def scatteringTrialPairs (ι : Type*) [Fintype ι] [LinearOrder ι] : Finset (ι × ι) :=
  Finset.univ.filter (fun p ↦ p.1 < p.2)

/-- The scattering product on the particles outside `A`. -/
def scatteringTrialDeletedFactor (f : E → ℝ) (X : ι → E) (A : Finset ι) : ℝ :=
  ∏ p ∈ (scatteringTrialPairs ι).filter (fun p ↦ p.1 ∉ A ∧ p.2 ∉ A), f (X p.1 - X p.2)

/-- The scattering product on all particles. -/
def scatteringTrialFactor (f : E → ℝ) (X : ι → E) : ℝ :=
  scatteringTrialDeletedFactor f X ∅

theorem scatteringTrialDeletedFactor_mem_Icc {f : E → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (X : ι → E) (A : Finset ι) :
    scatteringTrialDeletedFactor f X A ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun _ _ ↦ (hf _).1),
    Finset.prod_le_one₀ (fun _ _ ↦ (hf _).1) (fun _ _ ↦ (hf _).2)⟩

/-- Deleting more labels increases the scattering product. -/
theorem scatteringTrialDeletedFactor_mono {f : E → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (X : ι → E) {A B : Finset ι} (hAB : A ⊆ B) :
    scatteringTrialDeletedFactor f X A ≤ scatteringTrialDeletedFactor f X B := by
  unfold scatteringTrialDeletedFactor
  apply Finset.prod_le_prod_of_subset_of_le_one₀
  · intro p hp
    obtain ⟨hp, h₁, h₂⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp, fun h ↦ h₁ (hAB h), fun h ↦ h₂ (hAB h)⟩
  · exact fun _ _ ↦ (hf _).1
  · exact fun _ _ _ ↦ (hf _).2

private def scatteringTrialPairAt (i j : ι) : ι × ι :=
  if i < j then (i, j) else (j, i)

private theorem scatteringTrialPairAt_mem (i j : ι) (hij : j ≠ i) :
    scatteringTrialPairAt i j ∈ (scatteringTrialPairs ι).filter (fun p ↦ p.1 = i ∨ p.2 = i) := by
  by_cases h : i < j
  · simp [scatteringTrialPairAt, scatteringTrialPairs, h]
  · simp [scatteringTrialPairAt, scatteringTrialPairs, h, lt_of_le_of_ne (le_of_not_gt h) hij]

omit [Fintype ι] in
private theorem scatteringTrialPairAt_inj (i : ι) : Function.Injective (scatteringTrialPairAt i) := by
  intro j k h
  unfold scatteringTrialPairAt at h
  split at h <;> split at h <;> simp_all

private theorem scatteringTrialPairs_incident_eq_image (i : ι) :
    (scatteringTrialPairs ι).filter (fun p ↦ p.1 = i ∨ p.2 = i) =
      (Finset.univ.erase i).image (scatteringTrialPairAt i) := by
  ext p
  constructor
  · rcases p with ⟨a, b⟩
    intro hp
    have hlt : a < b := by simpa [scatteringTrialPairs] using (Finset.mem_filter.mp hp).1
    have hpAt : a = i ∨ b = i := (Finset.mem_filter.mp hp).2
    rcases hpAt with rfl | rfl
    · exact Finset.mem_image.mpr ⟨b, by simp [hlt.ne.symm], by simp [scatteringTrialPairAt, hlt]⟩
    · exact Finset.mem_image.mpr ⟨a, by simp [hlt.ne], by simp [scatteringTrialPairAt, hlt.not_gt]⟩
  · rintro hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    exact scatteringTrialPairAt_mem i j (Finset.mem_erase.mp hj).1

/-- Holding all other coordinates fixed separates their product from the
single collection of factors that depend on the selected particle. -/
theorem scatteringTrialFactor_update {f : E → ℝ} (heven : ∀ x, f (-x) = f x)
    (X : ι → E) (i : ι) (x : E) :
    scatteringTrialFactor f (Function.update X i x) = scatteringTrialDeletedFactor f X {i} *
      ∏ j ∈ Finset.univ.erase i, f (x - X j) := by
  classical
  let H (p : ι × ι) := f (Function.update X i x p.1 - Function.update X i x p.2)
  let pAt (p : ι × ι) : Prop := p.1 = i ∨ p.2 = i
  have hSplit := Finset.prod_filter_mul_prod_filter_not (scatteringTrialPairs ι) pAt H
  have hAll : (∏ p ∈ scatteringTrialPairs ι, H p) =
      scatteringTrialFactor f (Function.update X i x) := by
    simp [H, scatteringTrialFactor, scatteringTrialDeletedFactor]
  rw [hAll] at hSplit
  have hOutside : (∏ p ∈ (scatteringTrialPairs ι).filter (fun p ↦ ¬pAt p), H p) =
      scatteringTrialDeletedFactor f X {i} := by
    unfold scatteringTrialDeletedFactor
    apply Finset.prod_congr
    · ext p
      simp [pAt, not_or]
    · intro p hp
      obtain ⟨h₁, h₂⟩ : p.1 ≠ i ∧ p.2 ≠ i := by simpa using (Finset.mem_filter.mp hp).2
      simp [H, Function.update_of_ne h₁, Function.update_of_ne h₂]
  have hImage : (scatteringTrialPairs ι).filter pAt = (Finset.univ.erase i).image (scatteringTrialPairAt i) :=
    scatteringTrialPairs_incident_eq_image i
  have hInside : (∏ p ∈ (scatteringTrialPairs ι).filter pAt, H p) =
      ∏ j ∈ Finset.univ.erase i, f (x - X j) := by
    rw [hImage, Finset.prod_image (scatteringTrialPairAt_inj i).injOn]
    apply Finset.prod_congr rfl
    intro j hj
    have hij := (Finset.mem_erase.mp hj).1
    by_cases h : i < j
    · simp [H, scatteringTrialPairAt, h, Function.update_of_ne hij]
    · simpa [H, scatteringTrialPairAt, h, Function.update_of_ne hij, neg_sub] using heven (x - X j)
  rw [← hSplit, hOutside, hInside, mul_comm]

/-- A marked pair can be retained along with all factors disjoint from it. -/
theorem scatteringTrialFactor_le_pair_mul_deleted {f : E → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (heven : ∀ x, f (-x) = f x)
    (X : ι → E) {i j : ι} (hij : j ≠ i) :
    scatteringTrialFactor f X ≤ f (X i - X j) * scatteringTrialDeletedFactor f X {i, j} := by
  have hUpdate := scatteringTrialFactor_update heven X i (X i)
  rw [Function.update_eq_self] at hUpdate
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
  have hRest := Finset.prod_le_one₀
    (s := (Finset.univ.erase i).erase j) (f := fun k ↦ f (X i - X k))
    (fun _ _ ↦ (hf _).1) (fun _ _ ↦ (hf _).2)
  have hDel := scatteringTrialDeletedFactor_mono hf X (show ({i} : Finset ι) ⊆ {i, j} by simp)
  rw [hUpdate, ← Finset.prod_erase_mul _ _ hj, ← mul_assoc, mul_comm _ (f (X i - X j))]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (scatteringTrialDeletedFactor_mem_Icc hf X {i}).1 hRest).trans hDel)
    (hf _).1

/-- A zero of any pair factor makes the full product vanish. -/
theorem scatteringTrialFactor_eq_zero_of_pair {f : E → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (heven : ∀ x, f (-x) = f x)
    (X : ι → E) {i j : ι} (hij : j ≠ i) (hzero : f (X i - X j) = 0) :
    scatteringTrialFactor f X = 0 := by
  have h := scatteringTrialFactor_le_pair_mul_deleted hf heven X hij
  rw [hzero, zero_mul] at h
  exact le_antisymm h (scatteringTrialDeletedFactor_mem_Icc hf X ∅).1

/-- Enlarging the hard core of the profile provides a support margin for
the product in the lifted particle coordinates. -/
theorem tsupport_scatteringTrialFactor_subset {f : E → ℝ} {a : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (heven : ∀ x, f (-x) = f x)
    (hzero : ∀ x, ‖x‖ ≤ a → f x = 0) :
    tsupport (scatteringTrialFactor (ι := ι) f) ⊆ {X | ∀ i j, j ≠ i → a ≤ ‖X i - X j‖} := by
  let S : Set (ι → E) := ⋂ i : ι, ⋂ j : ι, ⋂ _ : j ≠ i, {X | a ≤ ‖X i - X j‖}
  have hS : IsClosed S := isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (((continuous_apply i).sub (continuous_apply j)).norm)
  have hEq : {X : ι → E | ∀ i j, j ≠ i → a ≤ ‖X i - X j‖} = S := by
    ext X
    simp [S]
  rw [hEq]
  apply closure_minimal _ hS
  intro X hX
  rw [← hEq]
  intro i j hij
  apply le_of_not_gt
  intro h
  exact hX (scatteringTrialFactor_eq_zero_of_pair hf heven X hij (hzero _ h.le))

/-- The coefficient of the pair derivative in the product rule. -/
def scatteringTrialGradientWeight (f : E → ℝ) (X : ι → E) (i j : ι) : ℝ :=
  scatteringTrialDeletedFactor f X {i} * ∏ k ∈ (Finset.univ.erase i).erase j, f (X i - X k)

section Derivative

variable [NormedSpace ℝ E]

/-- The derivative with respect to one particle is a sum of pair derivatives
weighted by the products of the remaining factors. -/
theorem hasFDerivAt_scatteringTrialFactor_update {f : E → ℝ} (heven : ∀ x, f (-x) = f x)
    (X : ι → E) (i : ι) (hDiff : ∀ j ≠ i, DifferentiableAt ℝ f (X i - X j)) :
    HasFDerivAt (fun x ↦ scatteringTrialFactor f (Function.update X i x))
      (∑ j ∈ Finset.univ.erase i, scatteringTrialGradientWeight f X i j • fderiv ℝ f (X i - X j))
      (X i) := by
  have h (j : ι) (hj : j ∈ Finset.univ.erase i) :
      HasFDerivAt (fun x ↦ f (x - X j)) (fderiv ℝ f (X i - X j)) (X i) := by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
      (hDiff j (Finset.mem_erase.mp hj).1).hasFDerivAt.comp (X i) ((hasFDerivAt_id (X i)).sub_const (X j))
  simp only [scatteringTrialFactor_update heven X i]
  have H := (HasFDerivAt.finsetProd h).const_mul (scatteringTrialDeletedFactor f X {i})
  simpa only [Finset.smul_sum, smul_smul, scatteringTrialGradientWeight] using H

end Derivative

private theorem scatteringTrialGradientWeight_nonneg {f : E → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (X : ι → E) (i j : ι) :
    0 ≤ scatteringTrialGradientWeight f X i j :=
  mul_nonneg (scatteringTrialDeletedFactor_mem_Icc hf X {i}).1 (Finset.prod_nonneg (fun _ _ ↦ (hf _).1))

private theorem scatteringTrialGradientWeight_le_deleted {f : E → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (X : ι → E) (i j : ι) {A : Finset ι} (hA : i ∈ A) :
    scatteringTrialGradientWeight f X i j ≤ scatteringTrialDeletedFactor f X A :=
  (mul_le_of_le_one_right (scatteringTrialDeletedFactor_mem_Icc hf X {i}).1
    (Finset.prod_le_one₀ (fun _ _ ↦ (hf _).1) (fun _ _ ↦ (hf _).2))).trans
    (scatteringTrialDeletedFactor_mono hf X (Finset.singleton_subset_iff.mpr hA))

omit [Fintype ι] in
private theorem scatteringTrial_sum_sq {s : Finset ι} (a : ι → ℝ) :
    (∑ j ∈ s, a j) ^ 2 = (∑ j ∈ s, a j ^ 2) + ∑ j ∈ s, ∑ k ∈ s.erase j, a j * a k := by
  rw [pow_two, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_erase_add _ a hj, mul_add, Finset.mul_sum, pow_two, add_comm]

section Derivative

variable [NormedSpace ℝ E]

/-- The squared gradient in a particle coordinate is bounded by pair and
ordered-triple terms carrying exactly the weights needed for deletion. -/
theorem norm_fderiv_scatteringTrialFactor_update_sq_le {f : E → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (heven : ∀ x, f (-x) = f x)
    (X : ι → E) (i : ι) (hDiff : ∀ j ≠ i, DifferentiableAt ℝ f (X i - X j)) :
    let g (j : ι) := ‖fderiv ℝ f (X i - X j)‖
    ‖fderiv ℝ (fun x ↦ scatteringTrialFactor f (Function.update X i x)) (X i)‖ ^ 2 ≤
      (∑ j ∈ Finset.univ.erase i, g j ^ 2 * scatteringTrialDeletedFactor f X {i, j} ^ 2) +
        ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
          g j * g k * scatteringTrialDeletedFactor f X {i, j, k} ^ 2 := by
  dsimp only
  let g (j : ι) := ‖fderiv ℝ f (X i - X j)‖
  let w := scatteringTrialGradientWeight f X i
  let a (j : ι) := w j * g j
  have hw (j : ι) : ‖w j‖ = w j := Real.norm_eq_abs _ |>.trans
    (abs_of_nonneg (scatteringTrialGradientWeight_nonneg hf X i j))
  rw [(hasFDerivAt_scatteringTrialFactor_update heven X i hDiff).fderiv]
  refine (show ‖∑ j ∈ Finset.univ.erase i, w j • fderiv ℝ f (X i - X j)‖ ^ 2 ≤
      (∑ j ∈ Finset.univ.erase i, a j) ^ 2 by
    apply pow_le_pow_left₀ (norm_nonneg _) _ _
    simpa only [norm_smul, hw, a]
      using norm_sum_le (Finset.univ.erase i) (fun j ↦ w j • fderiv ℝ f (X i - X j))).trans ?_
  rw [scatteringTrial_sum_sq]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j _
    have h := pow_le_pow_left₀ (scatteringTrialGradientWeight_nonneg hf X i j)
      (scatteringTrialGradientWeight_le_deleted hf X i j (A := {i, j}) (by simp)) 2
    rw [show a j ^ 2 = g j ^ 2 * w j ^ 2 by dsimp [a]; ring]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  · apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro k _
    have h := mul_le_mul
      (scatteringTrialGradientWeight_le_deleted hf X i j (A := {i, j, k}) (by simp))
      (scatteringTrialGradientWeight_le_deleted hf X i k (A := {i, j, k}) (by simp))
      (scatteringTrialGradientWeight_nonneg hf X i k)
      (scatteringTrialDeletedFactor_mem_Icc hf X {i, j, k}).1
    rw [show a j * a k = (g j * g k) * (w j * w k) by dsimp [a]; ring, pow_two]
    exact mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end Derivative

/-- Summing half the pair potential over each particle and its neighbors
counts every unordered pair once. -/
theorem scatteringTrialPotential_eq_sum_half {v : E → ℝ} (hvEven : ∀ x, v (-x) = v x) (X : ι → E) :
    (∑ p ∈ scatteringTrialPairs ι, v (X p.1 - X p.2)) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, v (X i - X j) / 2 := by
  let g (p : ι × ι) := v (X p.1 - X p.2) / 2
  have hRow (i : ι) : (∑ j ∈ Finset.univ.erase i, v (X i - X j) / 2) =
      ∑ p ∈ scatteringTrialPairs ι, if p.1 = i ∨ p.2 = i then g p else 0 := by
    rw [← Finset.sum_filter, scatteringTrialPairs_incident_eq_image, Finset.sum_image (scatteringTrialPairAt_inj i).injOn]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i < j
    · simp [g, scatteringTrialPairAt, h]
    · have hEq : v (X j - X i) = v (X i - X j) := by simpa only [neg_sub] using hvEven (X i - X j)
      simp [g, scatteringTrialPairAt, h, hEq]
  simp_rw [hRow]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  have hlt : p.1 < p.2 := by simpa [scatteringTrialPairs] using hp
  have hTerms (i : ι) : (if p.1 = i ∨ p.2 = i then g p else 0) =
      (if p.1 = i then g p else 0) + (if p.2 = i then g p else 0) := by
    by_cases h : p.1 = i
    · subst i
      simp [hlt.ne.symm]
    · simp [h]
  simp_rw [hTerms]
  rw [Finset.sum_add_distrib]
  simp [g]

section Energy

variable [NormedSpace ℝ E]

/-- With the pair potential counted once per unordered pair, the cost of
one particle's contribution uses half the pair potential for each neighbor. -/
theorem scatteringTrialParticleEnergy_le {f v : E → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (heven : ∀ x, f (-x) = f x)
    (hv : ∀ x, 0 ≤ v x) (X : ι → E) (i : ι)
    (hDiff : ∀ j ≠ i, DifferentiableAt ℝ f (X i - X j)) :
    let g (j : ι) := ‖fderiv ℝ f (X i - X j)‖
    c * ‖fderiv ℝ (fun x ↦ scatteringTrialFactor f (Function.update X i x)) (X i)‖ ^ 2 +
        (∑ j ∈ Finset.univ.erase i, v (X i - X j) / 2) * scatteringTrialFactor f X ^ 2 ≤
      (∑ j ∈ Finset.univ.erase i, (c * g j ^ 2 + v (X i - X j) / 2 * f (X i - X j) ^ 2) *
        scatteringTrialDeletedFactor f X {i, j} ^ 2) +
        c * ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
          g j * g k * scatteringTrialDeletedFactor f X {i, j, k} ^ 2 := by
  dsimp only
  let g (j : ι) := ‖fderiv ℝ f (X i - X j)‖
  let s := Finset.univ.erase i
  let D (j : ι) := scatteringTrialDeletedFactor f X {i, j} ^ 2
  let t (j : ι) := v (X i - X j) / 2
  have hPot : (∑ j ∈ s, t j) * scatteringTrialFactor f X ^ 2 ≤
      ∑ j ∈ s, t j * f (X i - X j) ^ 2 * D j := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    dsimp only [D]
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (scatteringTrialDeletedFactor_mem_Icc hf X ∅).1
        (scatteringTrialFactor_le_pair_mul_deleted hf heven X (Finset.mem_erase.mp hj).1) 2)
      (div_nonneg (hv _) (by norm_num))
  have hKin := mul_le_mul_of_nonneg_left (norm_fderiv_scatteringTrialFactor_update_sq_le hf heven X i hDiff) hc
  refine (add_le_add hKin hPot).trans_eq ?_
  change c * ((∑ j ∈ s, g j ^ 2 * D j) + _) + _ = _
  rw [mul_add, add_right_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [D, g, t]
  ring

/-- Pointwise bound for the full kinetic and interaction integrand. The
leading pair term has the same kinetic-plus-half-potential density as the
two-body scattering energy. -/
theorem scatteringTrialEnergy_le {f v : E → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (heven : ∀ x, f (-x) = f x)
    (hv : ∀ x, 0 ≤ v x) (hvEven : ∀ x, v (-x) = v x) (X : ι → E)
    (hDiff : ∀ i j, j ≠ i → DifferentiableAt ℝ f (X i - X j)) :
    let g (i j : ι) := ‖fderiv ℝ f (X i - X j)‖
    c * (∑ i, ‖fderiv ℝ (fun x ↦ scatteringTrialFactor f (Function.update X i x)) (X i)‖ ^ 2) +
        (∑ p ∈ scatteringTrialPairs ι, v (X p.1 - X p.2)) * scatteringTrialFactor f X ^ 2 ≤
      (∑ i, ∑ j ∈ Finset.univ.erase i,
        (c * g i j ^ 2 + v (X i - X j) / 2 * f (X i - X j) ^ 2) *
          scatteringTrialDeletedFactor f X {i, j} ^ 2) +
        c * ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
          g i j * g i k * scatteringTrialDeletedFactor f X {i, j, k} ^ 2 := by
  dsimp only
  rw [scatteringTrialPotential_eq_sum_half hvEven, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ ↦ scatteringTrialParticleEnergy_le hc hf heven hv X i (hDiff i))

end Energy

end
end BoseEinstein
