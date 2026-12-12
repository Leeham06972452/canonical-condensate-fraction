import BoseEinstein.Fourier

/-!
# Configurations with the position of one label distinguished

Splitting off one particle preserves the product of physical volume
measures on the position of that particle and the remaining positions.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

noncomputable section

/-- The positions of the labels other than the distinguished one. -/
abbrev BathConfiguration (b : Box) (root : Fin b.particles) :=
  {i : Fin b.particles // i ≠ root} → Torus b.side

/-- The root position and the remaining configuration are separate coordinates. -/
def splitRootConfiguration (b : Box) (root : Fin b.particles) :
    Configuration b ≃ᵐ Torus b.side × BathConfiguration b root where
  toEquiv := Equiv.funSplitAt root (Torus b.side)
  measurable_toFun := (measurable_pi_apply root).prodMk
    (measurable_pi_iff.mpr (fun j ↦ measurable_pi_apply j.val))
  measurable_invFun := measurable_pi_iff.mpr (fun j ↦ by
    by_cases hj : j = root
    · subst j
      simpa only [Equiv.funSplitAt_symm_apply, dite_true] using
        (measurable_fst : Measurable (Prod.fst : Torus b.side × BathConfiguration b root → Torus b.side))
    · simpa only [Equiv.funSplitAt_symm_apply, dite_eq_right hj, Function.comp_def] using
        ((measurable_pi_apply (⟨j, hj⟩ : {i : Fin b.particles // i ≠ root})).comp measurable_snd :
          Measurable (fun p : Torus b.side × BathConfiguration b root ↦ p.2 ⟨j, hj⟩)))

@[simp] theorem splitRootConfiguration_fst (b : Box) (root : Fin b.particles) (X : Configuration b) :
    (splitRootConfiguration b root X).1 = X root :=
  rfl

@[simp] theorem splitRootConfiguration_snd_apply (b : Box) (root : Fin b.particles) (X : Configuration b)
    (j : {i : Fin b.particles // i ≠ root}) :
    (splitRootConfiguration b root X).2 j = X j :=
  rfl

@[simp] theorem mergeRootConfiguration_root (b : Box) (root : Fin b.particles)
    (x : Torus b.side) (Y : BathConfiguration b root) :
    (splitRootConfiguration b root).symm (x, Y) root = x := by
  change ((splitRootConfiguration b root) ((splitRootConfiguration b root).symm (x, Y))).1 = x
  rw [MeasurableEquiv.apply_symm_apply]

@[simp] theorem mergeRootConfiguration_bath (b : Box) (root : Fin b.particles)
    (x : Torus b.side) (Y : BathConfiguration b root) (j : {i : Fin b.particles // i ≠ root}) :
    (splitRootConfiguration b root).symm (x, Y) j = Y j := by
  change ((splitRootConfiguration b root) ((splitRootConfiguration b root).symm (x, Y))).2 j = Y j
  rw [MeasurableEquiv.apply_symm_apply]

theorem measurePreserving_splitRootConfiguration (b : Box) (root : Fin b.particles) :
    MeasurePreserving (splitRootConfiguration b root) volume
      ((volume : Measure (Torus b.side)).prod (volume : Measure (BathConfiguration b root))) := by
  let _ : Unique {i : Fin b.particles // i = root} :=
    ⟨⟨⟨root, rfl⟩⟩, fun j ↦ Subtype.ext j.property⟩
  let _ : Fintype {i : Fin b.particles // i = root} := Subtype.fintype (· = root)
  let μ := (volume : Measure (Torus b.side))
  let ν : Measure (BathConfiguration b root) := Measure.pi (fun _ ↦ μ)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ Torus b.side) (· = root)
  have hE : MeasurePreserving e (Measure.pi (fun _ : Fin b.particles ↦ μ))
      ((Measure.pi (fun _ : {i : Fin b.particles // i = root} ↦ μ)).prod ν) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ μ) (· = root)
  have h := (measurePreserving_funUnique μ {i : Fin b.particles // i = root}).prod (MeasurePreserving.id ν)
  have hP : (Measure.pi (fun _ : {i : Fin b.particles // i = root} ↦ μ)) =
      @Measure.pi {i : Fin b.particles // i = root} (fun _ ↦ Torus b.side) Unique.fintype _
        (fun _ ↦ μ) :=
    congrArg (fun F ↦ @Measure.pi {i : Fin b.particles // i = root} (fun _ ↦ Torus b.side) F _
      (fun _ ↦ μ)) (Subsingleton.elim _ _)
  rw [hP] at hE
  exact h.comp hE

theorem configurationWave_mergeRoot (b : Box) (root : Fin b.particles) (k : ModeAssignment b.particles)
    (x : Torus b.side) (Y : BathConfiguration b root) :
    configurationWave b k ((splitRootConfiguration b root).symm (x, Y)) =
      planeWave b.side (k root) x *
        ∏ j : {i : Fin b.particles // i ≠ root}, planeWave b.side (k j) (Y j) := by
  rw [configurationWave_eq_prod_planeWave, Fintype.prod_eq_mul_prod_subtype_ne _ root]
  simp only [mergeRootConfiguration_root, mergeRootConfiguration_bath]

/-- Orthogonality of the normalized single-particle waves against physical volume. -/
theorem integral_conj_planeWave_mul_planeWave (L : SideLength) (p q : Mode) :
    (∫ x : Torus L, conj (planeWave L p x) * planeWave L q x) =
      if p = q then (1 : ℂ) else 0 := by
  classical
  let b : Box := ⟨1, L⟩
  let u : ModeAssignment b.particles := fun _ ↦ p
  let v : ModeAssignment b.particles := fun _ ↦ q
  have heq (X : Configuration b) :
      conj (configurationWave b u X) * configurationWave b v X =
        conj (planeWave L p (X 0)) * planeWave L q (X 0) := by
    rw [configurationWave_eq_prod_planeWave, configurationWave_eq_prod_planeWave]
    exact congrArg₂ (fun a b : ℂ ↦ conj a * b) (Fin.prod_univ_one _) (Fin.prod_univ_one _)
  let e := MeasurableEquiv.funUnique (Fin 1) (Torus L)
  have hPres : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) (Torus L)
  have hI := hPres.integral_comp e.measurableEmbedding (fun x ↦ conj (planeWave L p x) * planeWave L q x)
  change (∫ X : Configuration b, conj (planeWave L p (X 0)) * planeWave L q (X 0)) = _ at hI
  rw [← hI]
  have hb : (∫ X : Configuration b, conj (planeWave L p (X 0)) * planeWave L q (X 0)) =
      ⟪configurationFourierBasis b u, configurationFourierBasis b v⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [configurationFourierBasis_ae_eq b u, configurationFourierBasis_ae_eq b v] with X hu hv
    rw [RCLike.inner_apply, hu, hv, ← heq, mul_comm]
  rw [hb, orthonormal_iff_ite.mp (configurationFourierBasis b).orthonormal]
  have huv : u = v ↔ p = q := ⟨fun h ↦ congrFun h 0, fun h ↦ funext (fun _ ↦ h)⟩
  exact if_congr huv rfl rfl

end
end BoseEinstein
