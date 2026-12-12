import BoseEinstein.IdealAnnulusDirichletWaves
import BoseEinstein.OccupationBasis
import BoseEinstein.Kinetic

/-!
# Labelled and bosonic waves in a fixed Dirichlet cell

Tensor products of the one-particle sine waves have diagonal norm and
gradient overlaps. A symmetrized occupation wave uses the same
assignment fiber as the canonical occupation basis.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped BigOperators

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The configurations of `N` particles in one cell, in local coordinates. -/
def dirichletConfigurationCell (L : SideLength) (N : ℕ) : Set (Fin N → Fin 3 → ℝ) :=
  univ.pi fun _ ↦ dirichletCell L

theorem integral_dirichletConfigurationCell_prod (L : SideLength) {N : ℕ}
    (f : Fin N → (Fin 3 → ℝ) → ℝ) :
    (∫ X in dirichletConfigurationCell L N, ∏ i, f i (X i)) =
      ∏ i, ∫ x in dirichletCell L, f i x := by
  unfold dirichletConfigurationCell
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

/-- The sine-product wave for a labelled assignment of modes to particles. -/
def labelledDirichletWave (L : SideLength) {N : ℕ} (k : ModeAssignment N) (X : Fin N → Fin 3 → ℝ) : ℝ :=
  ∏ i, dirichletCellWave L (k i) (X i)

private def labelledDirichletFactor (L : SideLength) {N : ℕ} (k : ModeAssignment N)
    (p : Fin N × Fin 3) (i : Fin N) (x : Fin 3 → ℝ) : ℝ :=
  if i = p.1 then dirichletCellWavePartial L (k i) p.2 x else dirichletCellWave L (k i) x

/-- One Cartesian partial derivative of the labelled sine-product wave. -/
def labelledDirichletPartial (L : SideLength) {N : ℕ} (k : ModeAssignment N)
    (p : Fin N × Fin 3) (X : Fin N → Fin 3 → ℝ) : ℝ :=
  ∏ i, labelledDirichletFactor L k p i (X i)

theorem contDiff_dirichletCellWave (L : SideLength) (k : Mode) :
    ContDiff ℝ smoothOrder (dirichletCellWave L k) := by
  unfold dirichletCellWave
  apply contDiff_prod
  intro j _
  unfold dirichletSineWave
  exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ ℝ j)))

theorem contDiff_labelledDirichletWave (L : SideLength) {N : ℕ} (k : ModeAssignment N) :
    ContDiff ℝ smoothOrder (labelledDirichletWave L k) := by
  unfold labelledDirichletWave
  exact contDiff_prod fun i _ ↦ (contDiff_dirichletCellWave L (k i)).comp (contDiff_apply ℝ (Fin 3 → ℝ) i)

theorem integral_labelledDirichletWave_mul (L : SideLength) {N : ℕ} {k l : ModeAssignment N}
    (hk : ∀ i j, 0 < k i j) (hl : ∀ i j, 0 < l i j) :
    (∫ X in dirichletConfigurationCell L N, labelledDirichletWave L k X * labelledDirichletWave L l X) =
      if k = l then 1 else 0 := by
  simp only [labelledDirichletWave, ← Finset.prod_mul_distrib]
  rw [integral_dirichletConfigurationCell_prod L (fun i x ↦ dirichletCellWave L (k i) x * dirichletCellWave L (l i) x)]
  simp_rw [integral_dirichletCellWave_mul L (hk _) (hl _)]
  by_cases h : k = l
  · subst l
    simp only [↓reduceIte, Finset.prod_const_one]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (i := i) (Finset.mem_univ _) (ite_eq_right hi)

theorem labelledDirichletWave_fderiv_apply (L : SideLength) {N : ℕ} (k : ModeAssignment N)
    (p : Fin N × Fin 3) (X : Fin N → Fin 3 → ℝ) :
    fderiv ℝ (labelledDirichletWave L k) X (Pi.single p.1 (Pi.single p.2 1)) =
      labelledDirichletPartial L k p X := by
  classical
  let P (i : Fin N) : (Fin N → Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.proj i
  let g (i : Fin N) (Y : Fin N → Fin 3 → ℝ) := dirichletCellWave L (k i) (Y i)
  let g' (i : Fin N) := (fderiv ℝ (dirichletCellWave L (k i)) (X i)).comp (P i)
  have hg (i : Fin N) : HasFDerivAt (g i) (g' i) X :=
    (((contDiff_dirichletCellWave L (k i)).differentiable (by simp)).differentiableAt.hasFDerivAt).comp
      X (P i).hasFDerivAt
  have h := HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ ↦ hg i)
  let e : Fin N → Fin 3 → ℝ := Pi.single p.1 (Pi.single p.2 1)
  change fderiv ℝ (fun Y ↦ ∏ i, g i Y) X e = _
  rw [h.fderiv, sum_apply]
  have hg' (i : Fin N) : g' i e = fderiv ℝ (dirichletCellWave L (k i)) (X i) (e i) := rfl
  have hmain : (∑ i : Fin N, ((∏ l ∈ Finset.univ.erase i, g l X) • g' i) e) =
      (∏ l ∈ Finset.univ.erase p.1, g l X) * dirichletCellWavePartial L (k p.1) p.2 (X p.1) := by
    rw [Finset.sum_eq_single p.1]
    · rw [smul_apply, hg', show e p.1 = Pi.single p.2 1 by simp only [e, Pi.single_eq_same],
        dirichletCellWave_fderiv_apply, smul_eq_mul]
    · intro i _ hi
      rw [smul_apply, hg', show e i = 0 by simp only [e, Pi.single_eq_of_ne hi],
        map_zero, smul_zero]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  rw [hmain, mul_comm, labelledDirichletPartial,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p.1)]
  simp only [labelledDirichletFactor, ↓reduceIte]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exact (ite_eq_right (Finset.mem_erase.1 hi).1).symm

theorem integral_labelledDirichletPartial_mul (L : SideLength) {N : ℕ} {k l : ModeAssignment N}
    (hk : ∀ i j, 0 < k i j) (hl : ∀ i j, 0 < l i j) (p : Fin N × Fin 3) :
    (∫ X in dirichletConfigurationCell L N, labelledDirichletPartial L k p X * labelledDirichletPartial L l p X) =
      if k = l then dirichletFrequency L (k p.1 p.2) ^ 2 else 0 := by
  simp only [labelledDirichletPartial, ← Finset.prod_mul_distrib]
  rw [integral_dirichletConfigurationCell_prod L
    (fun i x ↦ labelledDirichletFactor L k p i x * labelledDirichletFactor L l p i x)]
  have h (i : Fin N) :
      (∫ x in dirichletCell L, labelledDirichletFactor L k p i x * labelledDirichletFactor L l p i x) =
        if k i = l i then (if i = p.1 then dirichletFrequency L (k i p.2) ^ 2 else 1) else 0 := by
    by_cases hi : i = p.1
    · simpa only [labelledDirichletFactor, ite_eq_left hi] using
        integral_dirichletCellWavePartial_mul L (hk i) (hl i) p.2
    · simpa only [labelledDirichletFactor, ite_eq_right hi] using
        integral_dirichletCellWave_mul L (hk i) (hl i)
  simp_rw [h]
  by_cases heq : k = l
  · subst l
    simp only [↓reduceIte]
    rw [Finset.prod_eq_single p.1, ite_eq_left rfl]
    · intro i _ hi
      exact ite_eq_right hi
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 heq
    rw [ite_eq_right heq]
    exact Finset.prod_eq_zero (i := i) (Finset.mem_univ _) (ite_eq_right hi)

/-- The free energy of a Dirichlet occupation in the squared-momentum units. -/
def dirichletOccupationKineticEnergy (L : SideLength) {N : ℕ} (n : Occupation N) : ℝ :=
  (n.counts.toMultiset.map (fun k ↦ dirichletMomentumNorm L k ^ 2)).sum

theorem dirichletOccupationKineticEnergy_eq_finsuppSum (L : SideLength) {N : ℕ}
    (n : Occupation N) : dirichletOccupationKineticEnergy L n =
      n.counts.sum (fun k m ↦ (m : ℝ) * dirichletMomentumNorm L k ^ 2) := by
  let F : Multiset Mode →+ ℝ := Multiset.sumAddMonoidHom.comp
    (Multiset.mapAddMonoidHom (fun k ↦ dirichletMomentumNorm L k ^ 2))
  change F n.counts.toMultiset = _
  rw [Finsupp.toMultiset_apply, Finsupp.sum, Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_nsmul]
  simp [F, nsmul_eq_mul]

theorem dirichletOccupationKineticEnergy_assignment (L : SideLength) {N : ℕ}
    (k : ModeAssignment N) :
    dirichletOccupationKineticEnergy L (assignmentOccupation k) =
      ∑ p : Fin N × Fin 3, dirichletFrequency L (k p.1 p.2) ^ 2 := by
  have h : dirichletOccupationKineticEnergy L (assignmentOccupation k) =
      ∑ i, dirichletMomentumNorm L (k i) ^ 2 := by
    simp only [dirichletOccupationKineticEnergy, assignmentOccupation, Multiset.toFinsupp_toMultiset,
      ← Fin.univ_val_map, Multiset.map_map]
    rfl
  rw [h, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ (sum_dirichletFrequency_sq L (k i)).symm

/-- The normalized sine occupation wave on the Euclidean cell. -/
def dirichletOccupationWave (L : SideLength) {N : ℕ} (n : Occupation N) (X : Fin N → Fin 3 → ℝ) : ℝ :=
  (occupationNormalization n).re * ∑ k : AssignmentFiber n, labelledDirichletWave L k.val X

theorem dirichletOccupationWave_permute (L : SideLength) {N : ℕ} (n : Occupation N)
    (σ : Equiv.Perm (Fin N)) (X : Fin N → Fin 3 → ℝ) :
    dirichletOccupationWave L n (X ∘ σ) = dirichletOccupationWave L n X := by
  unfold dirichletOccupationWave
  congr 1
  calc
    _ = ∑ k : AssignmentFiber n, labelledDirichletWave L (k.val ∘ σ.symm) X := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [labelledDirichletWave, Function.comp_apply]
      let F (j : Fin N) := dirichletCellWave L (k.val (σ.symm j)) (X j)
      calc
        _ = ∏ j, F (σ j) := Finset.prod_congr rfl fun j _ ↦ by simp only [F, Equiv.symm_apply_apply]
        _ = _ := Equiv.prod_comp σ F
    _ = _ := (permuteAssignmentFiber n σ.symm).sum_comp
      (fun k ↦ labelledDirichletWave L k.val X)

/-- The ordinary Cartesian derivative of the normalized Dirichlet occupation. -/
def dirichletOccupationPartial (L : SideLength) {N : ℕ} (n : Occupation N)
    (p : Fin N × Fin 3) (X : Fin N → Fin 3 → ℝ) : ℝ :=
  (occupationNormalization n).re * ∑ k : AssignmentFiber n, labelledDirichletPartial L k.val p X

theorem contDiff_dirichletOccupationWave (L : SideLength) {N : ℕ} (n : Occupation N) :
    ContDiff ℝ smoothOrder (dirichletOccupationWave L n) := by
  unfold dirichletOccupationWave
  exact contDiff_const.mul (ContDiff.sum (fun k _ ↦ contDiff_labelledDirichletWave L k.val))

theorem dirichletOccupationWave_fderiv_apply (L : SideLength) {N : ℕ} (n : Occupation N)
    (p : Fin N × Fin 3) (X : Fin N → Fin 3 → ℝ) :
    fderiv ℝ (dirichletOccupationWave L n) X (Pi.single p.1 (Pi.single p.2 1)) =
      dirichletOccupationPartial L n p X := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (x := X) fun k : AssignmentFiber n ↦ fun _ ↦
    ((contDiff_labelledDirichletWave L k.val).differentiable (by simp)).differentiableAt.hasFDerivAt
  change fderiv ℝ ((occupationNormalization n).re • (fun X ↦ ∑ k : AssignmentFiber n,
    labelledDirichletWave L k.val X)) X _ = _
  rw [(h.const_smul (occupationNormalization n).re).fderiv, smul_apply, sum_apply]
  simp only [smul_eq_mul, labelledDirichletWave_fderiv_apply, dirichletOccupationPartial]

private theorem continuous_labelledDirichletPartial (L : SideLength) {N : ℕ} (k : ModeAssignment N)
    (p : Fin N × Fin 3) : Continuous (labelledDirichletPartial L k p) := by
  rw [← funext (labelledDirichletWave_fderiv_apply L k p)]
  exact ((contDiff_labelledDirichletWave L k).continuous_fderiv (by simp)).clm_apply continuous_const

theorem integrableOn_dirichletConfigurationCell_of_continuous {N : ℕ} (L : SideLength)
    {f : (Fin N → Fin 3 → ℝ) → ℝ} (hf : Continuous f) :
    IntegrableOn f (dirichletConfigurationCell L N) volume := by
  have hsubset : dirichletConfigurationCell L N ⊆ Icc (0 : Fin N → Fin 3 → ℝ) (fun _ _ ↦ L.val) := by
    intro X hX
    have hx (i : Fin N) (j : Fin 3) : X i j ∈ Ioo 0 L.val :=
      (mem_univ_pi.1 (mem_univ_pi.1 hX i)) j
    exact ⟨fun i j ↦ (hx i j).1.le, fun i j ↦ (hx i j).2.le⟩
  exact (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set hsubset

private theorem integral_finsetSum_mul_finsetSum_cell {ι κ : Type*} [Fintype ι] [Fintype κ]
    {N : ℕ} (L : SideLength) (f : ι → (Fin N → Fin 3 → ℝ) → ℝ)
    (g : κ → (Fin N → Fin 3 → ℝ) → ℝ) (hf : ∀ i, Continuous (f i)) (hg : ∀ j, Continuous (g j)) :
    (∫ X in dirichletConfigurationCell L N, (∑ i, f i X) * ∑ j, g j X) =
      ∑ i, ∑ j, ∫ X in dirichletConfigurationCell L N, f i X * g j X := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hI (i : ι) (j : κ) : IntegrableOn (fun X ↦ f i X * g j X) (dirichletConfigurationCell L N) volume :=
    integrableOn_dirichletConfigurationCell_of_continuous L ((hf i).mul (hg j))
  rw [integral_finsetSum Finset.univ (fun i _ ↦ integrable_finsetSum Finset.univ (fun j _ ↦ hI i j))]
  exact Finset.sum_congr rfl (fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hI i j)

private theorem occupationNormalization_re_sq_mul {N : ℕ} (n : Occupation N) :
    (occupationNormalization n).re ^ 2 * (Fintype.card (AssignmentFiber n) : ℝ) = 1 := by
  let c : ℝ := Fintype.card (AssignmentFiber n)
  have hp : 0 < c := Nat.cast_pos.2 Fintype.card_pos
  change (Real.sqrt c)⁻¹ ^ 2 * c = 1
  rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

open Classical in
/-- Filled Dirichlet occupations made from distinct positive modes are
orthonormal on the fixed particle cell. -/
theorem integral_dirichletOccupationWave_mul (L : SideLength) {N : ℕ} {n m : Occupation N}
    (hn : ∀ k ∈ n.counts.support, ∀ j, 0 < k j) (hm : ∀ k ∈ m.counts.support, ∀ j, 0 < k j) :
    (∫ X in dirichletConfigurationCell L N, dirichletOccupationWave L n X * dirichletOccupationWave L m X) =
      if n = m then 1 else 0 := by
  classical
  let A := (occupationNormalization n).re
  let B := (occupationNormalization m).re
  let f (k : AssignmentFiber n) := labelledDirichletWave L k.val
  let g (l : AssignmentFiber m) := labelledDirichletWave L l.val
  have hmul (X : Fin N → Fin 3 → ℝ) :
      dirichletOccupationWave L n X * dirichletOccupationWave L m X =
        (A * B) * ((∑ k, f k X) * ∑ l, g l X) := by
    dsimp only [dirichletOccupationWave, A, B, f, g]
    ring
  simp_rw [hmul]
  rw [integral_const_mul, integral_finsetSum_mul_finsetSum_cell L f g
    (fun k ↦ contDiff_labelledDirichletWave L k.val |>.continuous)
    (fun l ↦ contDiff_labelledDirichletWave L l.val |>.continuous)]
  have hkl (k : AssignmentFiber n) (l : AssignmentFiber m) :
      (∫ X in dirichletConfigurationCell L N, f k X * g l X) = if k.val = l.val then 1 else 0 :=
    integral_labelledDirichletWave_mul L (fun i ↦ hn _ (mem_support_of_assignmentFiber k i))
      (fun i ↦ hm _ (mem_support_of_assignmentFiber l i))
  simp_rw [hkl]
  by_cases heq : n = m
  · subst m
    have hsum (k : AssignmentFiber n) : (∑ l : AssignmentFiber n, if k.val = l.val then (1 : ℝ) else 0) = 1 := by
      rw [Fintype.sum_eq_single k, ite_eq_left rfl]
      intro l hl
      exact ite_eq_right fun h ↦ hl (Subtype.ext h.symm)
    simp only [hsum, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact (by simpa only [A, B, pow_two] using occupationNormalization_re_sq_mul n)
  · have hval (k : AssignmentFiber n) (l : AssignmentFiber m) : k.val ≠ l.val :=
      fun h ↦ heq (k.property.symm.trans ((congrArg assignmentOccupation h).trans l.property))
    simp only [hval, ↓reduceIte, Finset.sum_const_zero, mul_zero, ite_eq_right heq]

/-- The sum of squared Cartesian derivatives of a normalized Dirichlet
occupation is its free kinetic energy. -/
theorem sum_integral_dirichletOccupationPartial_sq (L : SideLength) {N : ℕ} (n : Occupation N)
    (hn : ∀ k ∈ n.counts.support, ∀ j, 0 < k j) :
    (∑ p : Fin N × Fin 3, ∫ X in dirichletConfigurationCell L N, dirichletOccupationPartial L n p X ^ 2) =
      dirichletOccupationKineticEnergy L n := by
  let a := (occupationNormalization n).re
  have hterm (p : Fin N × Fin 3) :
      (∫ X in dirichletConfigurationCell L N, dirichletOccupationPartial L n p X ^ 2) =
        a ^ 2 * ∑ k : AssignmentFiber n, dirichletFrequency L (k.val p.1 p.2) ^ 2 := by
    let f (k : AssignmentFiber n) := labelledDirichletPartial L k.val p
    have hmul (X : Fin N → Fin 3 → ℝ) : dirichletOccupationPartial L n p X ^ 2 =
        a ^ 2 * ((∑ k, f k X) * ∑ l, f l X) := by
      dsimp only [dirichletOccupationPartial, a, f]
      ring
    simp_rw [hmul]
    rw [integral_const_mul, integral_finsetSum_mul_finsetSum_cell L f f
      (fun k ↦ continuous_labelledDirichletPartial L k.val p)
      (fun k ↦ continuous_labelledDirichletPartial L k.val p)]
    have hkl (k l : AssignmentFiber n) :
        (∫ X in dirichletConfigurationCell L N, f k X * f l X) =
          if k.val = l.val then dirichletFrequency L (k.val p.1 p.2) ^ 2 else 0 :=
      integral_labelledDirichletPartial_mul L (fun i ↦ hn _ (mem_support_of_assignmentFiber k i))
        (fun i ↦ hn _ (mem_support_of_assignmentFiber l i)) p
    simp_rw [hkl]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Fintype.sum_eq_single k, ite_eq_left rfl]
    intro l hl
    exact ite_eq_right fun h ↦ hl (Subtype.ext h.symm)
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hEnergy (k : AssignmentFiber n) :
      (∑ p : Fin N × Fin 3, dirichletFrequency L (k.val p.1 p.2) ^ 2) =
        dirichletOccupationKineticEnergy L n := by
    rw [← dirichletOccupationKineticEnergy_assignment, k.property]
  simp_rw [hEnergy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  rw [occupationNormalization_re_sq_mul, one_mul]

end
end BoseEinstein
