import BoseEinstein.CuttingUnwrapForm
import BoseEinstein.CuttingPotentialTransplant

/-!
# Transplanting a smooth Dirichlet trial into a separated cell
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The source cube translated to the position of a receiving tile. -/
def cuttingPlacedCube (z : Fin 3 → ℝ) (s : ℝ) : Set (Fin 3 → ℝ) :=
  Icc z (z + fun _ ↦ s)

theorem isClosed_cuttingPlacedCube (z : Fin 3 → ℝ) (s : ℝ) : IsClosed (cuttingPlacedCube z s) :=
  isClosed_Icc

/-- Place the source interior wave at a new Euclidean origin. -/
def cuttingPlacedDirichletWave (b : Box) {v : Interaction} (f : SmoothTest b v)
    (z : Fin 3 → ℝ) (X : LiftedConfiguration b) : ℂ :=
  cuttingUnwrapWave b f (X + fun _ ↦ -z)

theorem contDiff_cuttingPlacedDirichletWave (b : Box) {v : Interaction} {w : ℝ} (hw : 0 < w)
    (f : SmoothTest b v) (hf : tsupport f.toFun ⊆ cuttingDirichletSupport b w) (z : Fin 3 → ℝ) :
    ContDiff ℝ smoothOrder (cuttingPlacedDirichletWave b f z) :=
  (contDiff_cuttingUnwrapWave b hw f hf).comp (contDiff_id.add contDiff_const)

private theorem translated_mem_tsupport_cuttingUnwrapWave (b : Box) {v : Interaction}
    (f : SmoothTest b v) (z : Fin 3 → ℝ) {X : LiftedConfiguration b}
    (hX : X ∈ tsupport (cuttingPlacedDirichletWave b f z)) :
    (X + fun _ ↦ -z) ∈ tsupport (cuttingUnwrapWave b f) :=
  tsupport_comp_subset_preimage _ (continuous_id.add continuous_const :
    Continuous (fun X : LiftedConfiguration b ↦ X + fun _ ↦ -z)) hX

theorem tsupport_cuttingPlacedDirichletWave (b : Box) {v : Interaction} {w : ℝ} (hw : 0 < w)
    (f : SmoothTest b v) (hf : tsupport f.toFun ⊆ cuttingDirichletSupport b w) (z : Fin 3 → ℝ) :
    tsupport (cuttingPlacedDirichletWave b f z) ⊆ univ.pi (fun _ ↦ cuttingPlacedCube z b.side.val) := by
  intro X hX
  have hY := tsupport_cuttingUnwrapWave_interiorCube b hw f hf (translated_mem_tsupport_cuttingUnwrapWave b f z hX)
  apply mem_univ_pi.2
  intro i
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have h := hY.1 i j
    change w / 2 ≤ X i j + -z j at h
    linarith
  · have h := hY.2 i j
    change X i j + -z j ≤ b.side.val - w / 2 at h
    change X i j ≤ z j + b.side.val
    linarith

theorem cuttingPlacedDirichletWave_permute (b : Box) {v : Interaction} (f : SmoothTest b v)
    (hf : ∀ (σ : Equiv.Perm (Fin b.particles)) X, f.toFun (relabelConfiguration b σ X) = f.toFun X)
    (z : Fin 3 → ℝ) (σ : Equiv.Perm (Fin b.particles)) (X : LiftedConfiguration b) :
    cuttingPlacedDirichletWave b f z (X ∘ σ) = cuttingPlacedDirichletWave b f z X := by
  have h : X ∘ σ + (fun _ ↦ -z) = (X + fun _ ↦ -z) ∘ σ := funext (fun _ ↦ rfl)
  unfold cuttingPlacedDirichletWave
  rw [h]
  exact cuttingUnwrapWave_permute b f hf σ (X + fun _ ↦ -z)

theorem integral_cuttingPlacedDirichletWave_inner (b : Box) {v : Interaction} {w : ℝ} (hw : 0 < w)
    (f g : SmoothTest b v) (hf : tsupport f.toFun ⊆ cuttingDirichletSupport b w)
    (hg : tsupport g.toFun ⊆ cuttingDirichletSupport b w) (z : Fin 3 → ℝ) :
    (∫ X, conj (cuttingPlacedDirichletWave b f z X) * cuttingPlacedDirichletWave b g z X) =
      ⟪f.jet.1, g.jet.1⟫_ℂ :=
  (integral_add_right_eq_self (fun X ↦ conj (cuttingUnwrapWave b f X) * cuttingUnwrapWave b g X)
    (fun _ ↦ -z)).trans (integral_cuttingUnwrapWave_inner b hw f g hf hg)

theorem integral_cuttingPlacedDirichletWave_derivative (b : Box) {v : Interaction} {w : ℝ} (hw : 0 < w)
    (f : SmoothTest b v) (hf : tsupport f.toFun ⊆ cuttingDirichletSupport b w) (z : Fin 3 → ℝ) (p : Direction b) :
    (∫ X, ‖fderiv ℝ (cuttingPlacedDirichletWave b f z) X (cellDirection p)‖ ^ 2) = ‖f.jet.2 p‖ ^ 2 := by
  let G (X : LiftedConfiguration b) := ‖fderiv ℝ (cuttingUnwrapWave b f) X (cellDirection p)‖ ^ 2
  have h (X : LiftedConfiguration b) :
      ‖fderiv ℝ (cuttingPlacedDirichletWave b f z) X (cellDirection p)‖ ^ 2 = G (X + fun _ ↦ -z) := by
    unfold cuttingPlacedDirichletWave
    rw [fderiv_comp_add_right]
  simp_rw [h]
  exact (integral_add_right_eq_self G (fun _ ↦ -z)).trans (integral_cuttingUnwrapWave_derivative b hw f hf p)

private theorem coord_difference_le_of_unwrapped_support (b : Box) {v : Interaction} {w : ℝ}
    (hw : 0 < w) (f : SmoothTest b v) (hf : tsupport f.toFun ⊆ cuttingDirichletSupport b w)
    {X : LiftedConfiguration b} (hX : X ∈ tsupport (cuttingUnwrapWave b f)) (i j : Fin b.particles) (k : Fin 3) :
    |X i k - X j k| ≤ b.side.val := by
  have h := tsupport_cuttingUnwrapWave_interiorCube b hw f hf hX
  have hi₁ : w / 2 ≤ X i k := h.1 i k
  have hi₂ : X i k ≤ b.side.val - w / 2 := h.2 i k
  have hj₁ : w / 2 ≤ X j k := h.1 j k
  have hj₂ : X j k ≤ b.side.val - w / 2 := h.2 j k
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The larger torus keeps a hard-core constraint from the source cell. -/
theorem cuttingPlacedDirichletWave_hardSphere_allowed (b : Box) (L : SideLength)
    (a : {a : ℝ // 0 < a}) {w : ℝ} (hw : 0 < w) (hL : b.side.val ≤ L.val / 2)
    (f : SmoothTest b (.hardSphere a)) (hf : tsupport f.toFun ⊆ cuttingDirichletSupport b w) (z : Fin 3 → ℝ)
    {X : LiftedConfiguration b} (hX : X ∈ tsupport (cuttingPlacedDirichletWave b f z))
    (i j : Fin b.particles) (hij : i ≠ j) :
    a.val < torusDistance L (fun k ↦ (X i k : AddCircle L.val)) (fun k ↦ (X j k : AddCircle L.val)) := by
  let Y : LiftedConfiguration b := X + fun _ ↦ -z
  have hY : Y ∈ tsupport (cuttingUnwrapWave b f) := translated_mem_tsupport_cuttingUnwrapWave b f z hX
  have hSrc := (mem_hardSphereDomain_iff_ne b a.val (projectConfiguration b Y)).1
    (project_mem_allowed_of_cuttingUnwrapWave b f hY) i j hij
  refine hSrc.trans_le (Real.sqrt_le_sqrt (Finset.sum_le_sum (fun k _ ↦ ?_)))
  apply pow_le_pow_left₀ dist_nonneg
  have hEq : X i k - X j k = Y i k - Y j k := by
    change X i k - X j k = (X i k + -z k) - (X j k + -z k)
    ring
  have hd := (coord_difference_le_of_unwrapped_support b hw f hf hY i j k).trans hL
  have hD : dist (X i k : AddCircle L.val) (X j k : AddCircle L.val) = |Y i k - Y j k| := by
    rw [dist_eq_norm, ← AddCircle.coe_sub, hEq, (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').2
      (by rwa [abs_of_pos L.property])]
  rw [hD]
  exact circleDist_project_le b.side (Y i k) (Y j k)

theorem cuttingCellPotential_eq_pairEnergy (b : Box) (v : BoundedRepulsion) (X : LiftedConfiguration b) :
    cuttingCellPotential b.side v X = (Interaction.bounded v).pairEnergy b (projectConfiguration b X) := by
  let P (i j : Fin b.particles) := if i ≠ j then
    v.periodize b.side (projectConfiguration b X i - projectConfiguration b X j) else 0
  have h : 2 * (Interaction.bounded v).pairEnergy b (projectConfiguration b X) = ∑ i, ∑ j, P i j :=
    twice_boundedPairEnergy b v (projectConfiguration b X)
  calc
    _ = (1 / 2 : ℝ) * ∑ i, ∑ j, P i j := by
      unfold cuttingCellPotential
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j
      · simp [P, hij]
      · simp only [P, ite_eq_left hij]; rfl
    _ = _ := by rw [← h]; ring

theorem integrable_shifted_cellPotential_mul_norm_sq (b : Box) (v : BoundedRepulsion) (L : SideLength)
    {F : LiftedConfiguration b → ℂ} (hF : Integrable (fun X ↦ ‖F X‖ ^ 2)) (z : Fin 3 → ℝ) :
    Integrable (fun X ↦ cuttingCellPotential L v (fun i ↦ X i + z) * ‖F X‖ ^ 2) := by
  let B : Box := ⟨b.particles, L⟩
  obtain ⟨M, _, hM⟩ := (Interaction.bounded v).pairEnergy_bounded B
  have hU : Measurable (fun X : LiftedConfiguration b ↦ cuttingCellPotential L v (fun i ↦ X i + z)) :=
    (measurable_cuttingCellPotential L v).comp
      (measurable_pi_iff.2 (fun i ↦ (measurable_pi_apply i : Measurable (fun X : LiftedConfiguration b ↦ X i)).add measurable_const))
  refine (hF.const_mul M).mono' (hU.aestronglyMeasurable.mul hF.aestronglyMeasurable) (Eventually.of_forall fun X ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (cuttingCellPotential_nonneg L v _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right ((cuttingCellPotential_eq_pairEnergy B v _).trans_le (hM _)) (sq_nonneg _)

/-- The transplanted soft interaction contribution is no larger than the
source pair form. -/
theorem integral_cuttingPlacedDirichletWave_pairEnergy_le (b : Box) (L : SideLength) (v : BoundedRepulsion)
    {w : ℝ} (hw : 0 < w) (hL : b.side.val + v.range < L.val)
    (f : SmoothTest b (.bounded v)) (hf : tsupport f.toFun ⊆ cuttingDirichletSupport b w) (z : Fin 3 → ℝ) :
    (∫ X, cuttingCellPotential L v X * ‖cuttingPlacedDirichletWave b f z X‖ ^ 2) ≤
       ∫ X, (Interaction.bounded v).pairEnergy b X * ‖f.jet.1 X‖ ^ 2 := by
  let F := cuttingUnwrapWave b f
  let K (X : LiftedConfiguration b) := cuttingCellPotential L v X * ‖cuttingPlacedDirichletWave b f z X‖ ^ 2
  have hMem : MemLp F 2 (volume : Measure (LiftedConfiguration b)) :=
    (contDiff_cuttingUnwrapWave b hw f hf).continuous.memLp_of_hasCompactSupport (hasCompactSupport_cuttingUnwrapWave b hw f hf)
  have hF := hMem.integrable_norm_pow (by norm_num)
  have hEq (X : LiftedConfiguration b) : K (X + fun _ ↦ z) =
      cuttingCellPotential L v (fun i ↦ X i + z) * ‖F X‖ ^ 2 := by
    let Z : LiftedConfiguration b := fun _ ↦ z
    change cuttingCellPotential L v (X + Z) * ‖F ((X + Z) + -Z)‖ ^ 2 =
      cuttingCellPotential L v (fun i ↦ X i + z) * ‖F X‖ ^ 2
    rw [← sub_eq_add_neg, add_sub_cancel_right]; rfl
  have hShift := integral_add_right_eq_self (μ := (volume : Measure (LiftedConfiguration b))) K (fun _ ↦ z)
  simp_rw [hEq] at hShift
  change (∫ X, K X) ≤ _
  rw [← hShift, ← integral_cuttingUnwrapWave_pairEnergy b hw f hf]
  apply integral_mono (integrable_shifted_cellPotential_mul_norm_sq b v L hF z)
  · simp_rw [← cuttingCellPotential_eq_pairEnergy b v]
    exact integrable_shifted_cellPotential_mul_norm_sq b v b.side hF 0 |>.congr
      (Eventually.of_forall (fun X ↦ by
        change cuttingCellPotential b.side v (fun i ↦ X i + 0) * ‖F X‖ ^ 2 = cuttingCellPotential b.side v X * ‖F X‖ ^ 2
        rw [show (fun i ↦ X i + 0) = X from funext (fun i ↦ add_zero (X i))]))
  · intro X
    change cuttingCellPotential L v (fun i ↦ X i + z) * ‖F X‖ ^ 2 ≤
      (Interaction.bounded v).pairEnergy b (projectConfiguration b X) * ‖F X‖ ^ 2
    by_cases hX : X ∈ Function.support F
    · rw [← cuttingCellPotential_eq_pairEnergy b v]
      exact mul_le_mul_of_nonneg_right
        (cuttingCellPotential_le_of_transplant v L b.side X z
          (coord_difference_le_of_unwrapped_support b hw f hf (subset_closure hX)) hL) (sq_nonneg _)
    · have hZero : F X = 0 := Function.notMem_support.1 hX
      simp [hZero]

end
end BoseEinstein
