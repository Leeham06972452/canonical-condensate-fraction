import BoseEinstein.CanonicalClosedTwoCutLaw
import BoseEinstein.CanonicalOpenMarkedCuts

/-! # The diagonal open density is the closed root-position marginal -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- Forgetting the lifted branches gives the product of the two physical
endpoint kernels at the independently assigned cuts. -/
theorem map_fixedTwoCutLoopMeasure_endpoints (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (τ σ : Equiv.Perm (Fin b.particles)) :
    (fixedTwoCutLoopMeasure b v t τ σ).map Prod.fst = (EndpointVolume b).withDensity
      (fun p ↦ ENNReal.ofReal
        (interactionKernel b v t (p.1, relabelConfiguration b τ p.2) *
          interactionKernel b v t (p.1, relabelConfiguration b σ p.2))) := by
  let F (ρ : Equiv.Perm (Fin b.particles)) (p : LabelledEndpoints b) := (p.1, relabelConfiguration b ρ p.2)
  have hF (ρ : Equiv.Perm (Fin b.particles)) : Measurable (F ρ) :=
    measurable_fst.prodMk ((relabelConfiguration b ρ).measurable.comp measurable_snd)
  let F₁ (r : LoopPathSample b) : LabelledEndpoints b × LoopBranch b := (F τ r.1, r.2.1)
  let F₂ (r : LoopPathSample b) : LabelledEndpoints b × LoopBranch b := (F σ r.1, r.2.2)
  have h₁ : Measurable F₁ := ((hF τ).comp measurable_fst).prodMk measurable_snd.fst
  have h₂ : Measurable F₂ := ((hF σ).comp measurable_fst).prodMk measurable_snd.snd
  let g (r : LabelledEndpoints b × (LoopBranch b × LoopBranch b)) :=
    loopBranchWeight b v t (F τ r.1) r.2.1 * loopBranchWeight b v t (F σ r.1) r.2.2
  have hg : Measurable g := by
    have h := ((measurable_loopBranchWeight b v t).comp h₁).mul
      ((measurable_loopBranchWeight b v t).comp h₂)
    change Measurable g at h
    exact h
  refine (map_fst_withDensity_prod (μ := EndpointVolume b) (g := g) hg).trans
    (congrArg ((EndpointVolume b).withDensity) (funext fun p ↦ ?_))
  have hEach (ρ : Equiv.Perm (Fin b.particles)) :
      (∫⁻ r, loopBranchWeight b v t (F ρ p) r ∂loopBranchReference b) =
        ENNReal.ofReal (interactionKernel b v t (F ρ p)) :=
    (lintegral_loopBranchWeight b v t (F ρ p)).trans (ofReal_interactionKernel b v ht (F ρ p)).symm
  change (∫⁻ r : LoopBranch b × LoopBranch b, loopBranchWeight b v t (F τ p) r.1 *
    loopBranchWeight b v t (F σ p) r.2 ∂(loopBranchReference b).prod (loopBranchReference b)) = _
  calc
    _ = (∫⁻ r, loopBranchWeight b v t (F τ p) r ∂loopBranchReference b) *
        (∫⁻ r, loopBranchWeight b v t (F σ p) r ∂loopBranchReference b) :=
      lintegral_prod_mul (measurable_loopBranchWeight_at b v t (F τ p)).aemeasurable
        (measurable_loopBranchWeight_at b v t (F σ p)).aemeasurable
    _ = _ := (congrArg₂ (· * ·) (hEach τ) (hEach σ)).trans
      (ENNReal.ofReal_mul (interactionKernel_nonneg b v t (F τ p))).symm

/-- With fixed cut permutations, the exact closed law of the root position is
the diagonal of the two-cut physical open density against torus volume. -/
theorem map_fixedTwoCutLoopMeasure_root_eq_openRootDensityDiagonal
    (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t) (root : Fin b.particles)
    (τ σ : Equiv.Perm (Fin b.particles)) :
    (fixedTwoCutLoopMeasure b v t τ σ).map (fun p ↦ p.1.2 root) =
      (volume : Measure (Torus b.side)).withDensity (fun x ↦ openRootDensityTwoCuts b v t root τ σ x x) := by
  let C := Configuration b
  let B := BathConfiguration b root
  let X := Torus b.side
  let split := splitRootConfiguration b root
  let e : LabelledEndpoints b ≃ᵐ X × (C × B) :=
    ((MeasurableEquiv.refl C).prodCongr split).trans
      (MeasurableEquiv.prodAssoc.symm.trans
        (((MeasurableEquiv.prodComm : C × X ≃ᵐ X × C).prodCongr (MeasurableEquiv.refl B)).trans
          MeasurableEquiv.prodAssoc))
  have hSplit := (MeasurePreserving.id (volume : Measure C)).prod
    (measurePreserving_splitRootConfiguration b root)
  have hSwap := (Measure.measurePreserving_swap (μ := (volume : Measure C)) (ν := (volume : Measure X))).prod
    (MeasurePreserving.id (volume : Measure B))
  have he : MeasurePreserving e (EndpointVolume b)
      ((volume : Measure X).prod ((volume : Measure C).prod (volume : Measure B))) :=
    (measurePreserving_prodAssoc (volume : Measure X) (volume : Measure C) (volume : Measure B)).comp
      (hSwap.comp (((measurePreserving_prodAssoc (volume : Measure C) (volume : Measure X)
        (volume : Measure B)).symm MeasurableEquiv.prodAssoc).comp hSplit))
  let f (p : LabelledEndpoints b) := ENNReal.ofReal
    (interactionKernel b v t (p.1, relabelConfiguration b τ p.2) *
      interactionKernel b v t (p.1, relabelConfiguration b σ p.2))
  have hf : Measurable f := (((measurable_interactionKernel b v t).comp
    (measurable_fst.prodMk ((relabelConfiguration b τ).measurable.comp measurable_snd))).mul
    ((measurable_interactionKernel b v t).comp
      (measurable_fst.prodMk ((relabelConfiguration b σ).measurable.comp measurable_snd)))).ennreal_ofReal
  let g := f ∘ e.symm
  have hg : Measurable g := hf.comp e.symm.measurable
  have hPull : g ∘ e = f := by funext p; simp [g]
  have hMap : (fun p : LabelledEndpoints b ↦ p.2 root) = Prod.fst ∘ e := rfl
  have hRoot : Measurable (fun p : LabelledEndpoints b ↦ p.2 root) :=
    (measurable_pi_apply root).comp measurable_snd
  change (fixedTwoCutLoopMeasure b v t τ σ).map ((fun p : LabelledEndpoints b ↦ p.2 root) ∘ Prod.fst) = _
  rw [← Measure.map_map hRoot measurable_fst,
    map_fixedTwoCutLoopMeasure_endpoints b v ht τ σ, hMap, ← Measure.map_map measurable_fst e.measurable]
  change (((EndpointVolume b).withDensity f).map e).map Prod.fst = _
  rw [← hPull, map_withDensity_comp_of_preserving he hg, map_fst_withDensity_prod hg]
  congr 1
  funext x
  exact lintegral_prod (g ∘ Prod.mk x) (hg.comp measurable_prodMk_left).aemeasurable

end
end BoseEinstein
