import BoseEinstein.CuttingRetainedSlice

/-!
# Retained slices in the Dirichlet form domain

Slicing a cut smooth bosonic trial produces an interior form trial in
the smaller particle sector. The retained particle permutations and
hard-sphere support are inherited from the original trial.
-/

namespace BoseEinstein

open Set
open scoped Topology

noncomputable section

private theorem continuous_projectConfiguration_for_cut (b : Box) : Continuous (projectConfiguration b) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (AddCircle.continuous_mk' b.side.val).comp ((continuous_apply j).comp (continuous_apply i))

theorem cuttingRetainedSlice_permute (b : Box) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) (w : ℝ) (ψ : LiftedConfiguration b → ℂ)
    (hψ : ∀ (π : Equiv.Perm (Fin b.particles)) Z, ψ (Z ∘ π) = ψ Z)
    (Y : Fin m → Fin 3 → ℝ) (σ : Equiv.Perm (Fin n)) (X : Fin n → Fin 3 → ℝ) :
    cuttingRetainedSlice b e w ψ Y (X ∘ σ) = cuttingRetainedSlice b e w ψ Y X := by
  let s := Equiv.sumCongr σ (Equiv.refl (Fin m))
  let π : Equiv.Perm (Fin b.particles) := e.trans (s.trans e.symm)
  have hE : mergeCutCoordinates e (X ∘ σ) Y = mergeCutCoordinates e X Y ∘ π := by
    funext i
    have hi : e (π i) = s (e i) := e.apply_symm_apply _
    rcases he : e i with j | j <;> simp [mergeCutCoordinates, Function.comp_def, he, hi, s]
  unfold cuttingRetainedSlice
  rw [hE, hψ]
  congr 1
  exact Fintype.prod_equiv σ _ _ (fun _ ↦ rfl)

private theorem project_mem_allowed_of_cuttingRetainedSlice (b : Box) (v : Interaction)
    {n m : ℕ} (e : Fin b.particles ≃ Fin n ⊕ Fin m) (w : ℝ) (f : SmoothTest b v)
    (Y : Fin m → Fin 3 → ℝ) {X : Fin n → Fin 3 → ℝ}
    (hX : X ∈ tsupport (cuttingRetainedSlice b e w (fun Z ↦ f.toFun (projectConfiguration b Z)) Y)) :
    projectConfiguration ⟨n, b.side⟩ X ∈ v.allowed ⟨n, b.side⟩ := by
  let M (Z : Fin n → Fin 3 → ℝ) := projectConfiguration b (mergeCutCoordinates e Z Y)
  have hM : Continuous M :=
    (continuous_projectConfiguration_for_cut b).comp (contDiff_mergeCutCoordinates e Y).continuous
  have hS : Function.support (cuttingRetainedSlice b e w (fun Z ↦ f.toFun (projectConfiguration b Z)) Y) ⊆
      M ⁻¹' tsupport f.toFun := by
    intro Z hZ
    by_contra hNZ
    have hz : f.toFun (M Z) = 0 := image_eq_zero_of_notMem_tsupport hNZ
    exact hZ (by simp only [cuttingRetainedSlice, M] at hz ⊢; rw [hz, smul_zero, smul_zero])
  have hA := f.support_allowed (closure_minimal hS (isClosed_tsupport f.toFun |>.preimage hM) hX)
  cases v with
  | bounded r => exact trivial
  | hardSphere a =>
    apply (mem_hardSphereDomain_iff_ne ⟨n, b.side⟩ a.val (projectConfiguration ⟨n, b.side⟩ X)).2
    intro i j hij
    have hNe : e.symm (Sum.inl i) ≠ e.symm (Sum.inl j) :=
      fun hh ↦ hij (Sum.inl.inj (e.symm.injective hh))
    have h := (mem_hardSphereDomain_iff_ne b a.val (M X)).1 hA
      (e.symm (Sum.inl i)) (e.symm (Sum.inl j)) hNe
    have hEval (k : Fin n) : M X (e.symm (Sum.inl k)) = projectConfiguration ⟨n, b.side⟩ X k := by
      funext p
      change ((mergeCutCoordinates e X Y (e.symm (Sum.inl k)) p : ℝ) : AddCircle b.side.val) =
        (X k p : AddCircle b.side.val)
      simp only [mergeCutCoordinates, Equiv.apply_symm_apply, Sum.elim_inl]
    rwa [hEval, hEval] at h

/-- The set of torus configurations whose coordinates stay in the retained box. -/
def cuttingDirichletSupport (b : Box) (w : ℝ) : Set (Configuration b) :=
  projectConfiguration b '' Icc (fun _ _ ↦ w / 2) (fun _ _ ↦ b.side.val - w / 2)

/-- Extend a retained slice in its own particle-number sector. -/
def cuttingRetainedSmoothTest (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w)
    (f : SmoothTest b v) (Y : Fin m → Fin 3 → ℝ) : SmoothTest ⟨n, b.side⟩ v :=
  let A : Box := ⟨n, b.side⟩
  let ψ (X : LiftedConfiguration b) := f.toFun (projectConfiguration b X)
  let G := cuttingRetainedSlice b e w ψ Y
  let hK := hasCompactSupport_cuttingRetainedSlice b e hw ψ Y
  SmoothTest.ofContDiff A v (extendConfigurationCellWave A G)
    (contDiff_extendConfigurationCellWave A (contDiff_cuttingRetainedSlice b e w f.smooth Y) hK
      (tsupport_cuttingRetainedSlice_subset_interior b e hw ψ Y))
    (fun _ hX ↦ by
      obtain ⟨Z, hZ, rfl⟩ := tsupport_extendConfigurationCellWave_subset A hK hX
      exact project_mem_allowed_of_cuttingRetainedSlice b v e w f Y hZ)

theorem tsupport_cuttingRetainedSmoothTest_subset (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w)
    (f : SmoothTest b v) (Y : Fin m → Fin 3 → ℝ) :
    tsupport (cuttingRetainedSmoothTest b v e hw f Y).toFun ⊆ cuttingDirichletSupport ⟨n, b.side⟩ w := by
  let A : Box := ⟨n, b.side⟩
  let ψ (X : LiftedConfiguration b) := f.toFun (projectConfiguration b X)
  apply (tsupport_extendConfigurationCellWave_subset A (hasCompactSupport_cuttingRetainedSlice b e hw ψ Y)).trans
  exact image_mono (tsupport_cuttingRetainedSlice_subset_box b e hw ψ Y)

theorem cuttingRetainedSmoothTest_permute (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v)
    (hf : ∀ (σ : Equiv.Perm (Fin b.particles)) X, f.toFun (relabelConfiguration b σ X) = f.toFun X)
    (Y : Fin m → Fin 3 → ℝ) (σ : Equiv.Perm (Fin n)) (X : Configuration ⟨n, b.side⟩) :
    (cuttingRetainedSmoothTest b v e hw f Y).toFun (relabelConfiguration ⟨n, b.side⟩ σ X) =
      (cuttingRetainedSmoothTest b v e hw f Y).toFun X := by
  let A : Box := ⟨n, b.side⟩
  let ψ (Z : LiftedConfiguration b) := f.toFun (projectConfiguration b Z)
  have hψ (π : Equiv.Perm (Fin b.particles)) (Z : LiftedConfiguration b) : ψ (Z ∘ π) = ψ Z := by
    change f.toFun (projectConfiguration b (Z ∘ π)) = f.toFun (projectConfiguration b Z)
    have hRel : projectConfiguration b (Z ∘ π) = relabelConfiguration b π (projectConfiguration b Z) := by
      funext i j
      rw [relabelConfiguration_apply]
      rfl
    rw [hRel]
    exact hf π (projectConfiguration b Z)
  change cuttingRetainedSlice b e w ψ Y (liftConfiguration A (relabelConfiguration A σ X)) =
    cuttingRetainedSlice b e w ψ Y (liftConfiguration A X)
  have hL : liftConfiguration A (relabelConfiguration A σ X) = liftConfiguration A X ∘ σ := by
    funext i j
    change liftedCoordinate A.side (relabelConfiguration A σ X i j) = liftedCoordinate A.side (X (σ i) j)
    rw [relabelConfiguration_apply]
  rw [hL]
  exact cuttingRetainedSlice_permute b e w ψ hψ Y σ _

/-- The smooth symmetric interior tests before forming the closed domain. -/
def cuttingDirichletCore (b : Box) (v : Interaction) (w : ℝ) : Set (hilbertFormDomain b v) :=
  {u | ∃ (g : SmoothTest b v)
    (hg : ∀ (σ : Equiv.Perm (Fin b.particles)) X, g.toFun (relabelConfiguration b σ X) = g.toFun X),
      tsupport g.toFun ⊆ cuttingDirichletSupport b w ∧ u = g.toBosonicFormTrial hg}

/-- The form closure of smooth bosonic waves supported in the interior box. -/
def cuttingDirichletDomain (b : Box) (v : Interaction) (w : ℝ) : Submodule ℂ (HilbertJet b) :=
  ((Submodule.span ℂ (cuttingDirichletCore b v w)).map (hilbertFormDomain b v).subtype).topologicalClosure

theorem isClosed_cuttingDirichletDomain (b : Box) (v : Interaction) (w : ℝ) :
    IsClosed (cuttingDirichletDomain b v w : Set (HilbertJet b)) :=
  Submodule.isClosed_topologicalClosure _

theorem cuttingDirichletDomain_le_hilbertFormDomain (b : Box) (v : Interaction) (w : ℝ) :
    cuttingDirichletDomain b v w ≤ hilbertFormDomain b v := by
  apply Submodule.topologicalClosure_minimal _ _ (isClosed_hilbertFormDomain b v)
  rintro _ ⟨f, _, rfl⟩
  exact f.property

/-- The interior form, included into the form on the torus. -/
def cuttingDirichletInclusion (b : Box) (v : Interaction) (w : ℝ) :
    cuttingDirichletDomain b v w →L[ℂ] hilbertFormDomain b v :=
  (cuttingDirichletDomain b v w).subtypeL.codRestrict _ (fun u ↦
    cuttingDirichletDomain_le_hilbertFormDomain b v w u.property)

theorem cuttingRetainedSmoothTest_mem_dirichletCore (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v)
    (hf : ∀ (σ : Equiv.Perm (Fin b.particles)) X, f.toFun (relabelConfiguration b σ X) = f.toFun X)
    (Y : Fin m → Fin 3 → ℝ) :
    (cuttingRetainedSmoothTest b v e hw f Y).toBosonicFormTrial
      (cuttingRetainedSmoothTest_permute b v e hw f hf Y) ∈ cuttingDirichletCore ⟨n, b.side⟩ v w :=
  ⟨cuttingRetainedSmoothTest b v e hw f Y, cuttingRetainedSmoothTest_permute b v e hw f hf Y,
    tsupport_cuttingRetainedSmoothTest_subset b v e hw f Y, rfl⟩

end
end BoseEinstein
