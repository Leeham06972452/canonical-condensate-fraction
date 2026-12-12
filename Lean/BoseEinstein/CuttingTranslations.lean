import BoseEinstein.CuttingRetainedDerivative
import Mathlib.MeasureTheory.Group.Integral

/-!
# Common translations preserve the physical form
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

private def uniformConfigurationShift (b : Box) (z : Torus b.side) : Configuration b := fun _ ↦ z

private theorem measurePreserving_uniformConfigurationShift (b : Box) (z : Torus b.side) :
    MeasurePreserving (fun X : Configuration b ↦ X + uniformConfigurationShift b z) volume volume := by
  let _ := configurationVolume_isAddHaarMeasure b
  exact measurePreserving_add_right volume (uniformConfigurationShift b z)

/-- Translate all the particle positions by the same torus point. -/
def cuttingTranslationL2 (b : Box) (z : Torus b.side) : ConfigurationL2 b →ₗᵢ[ℂ] ConfigurationL2 b :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun X ↦ X + uniformConfigurationShift b z)
    (measurePreserving_uniformConfigurationShift b z)

theorem cuttingTranslationL2_ae (b : Box) (z : Torus b.side) (ψ : ConfigurationL2 b) :
    cuttingTranslationL2 b z ψ =ᵐ[volume] fun X ↦ ψ (fun i ↦ X i + z) :=
  Lp.coeFn_compMeasurePreserving ψ (measurePreserving_uniformConfigurationShift b z)

private theorem torusDistance_shift_eq (L : SideLength) (x y z : Torus L) :
    torusDistance L (x + z) (y + z) = torusDistance L x y := by
  unfold torusDistance
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply, Pi.add_apply, dist_add_right]

private theorem shift_mem_allowed_iff (b : Box) (v : Interaction) (z : Torus b.side) (X : Configuration b) :
    X + uniformConfigurationShift b z ∈ v.allowed b ↔ X ∈ v.allowed b := by
  cases v with
  | bounded _ => rfl
  | hardSphere a =>
    simp only [Interaction.allowed, mem_hardSphereDomain, Pi.add_apply, uniformConfigurationShift,
      torusDistance_shift_eq]

private theorem pairEnergy_uniformConfigurationShift (b : Box) (v : Interaction) (z : Torus b.side)
    (X : Configuration b) : v.pairEnergy b (X + uniformConfigurationShift b z) = v.pairEnergy b X := by
  cases v with
  | hardSphere _ => rfl
  | bounded w =>
    simp only [Interaction.pairEnergy, Pi.add_apply, uniformConfigurationShift, add_sub_add_right_eq_sub]

private theorem projectConfiguration_add_for_shift (b : Box) (X Y : LiftedConfiguration b) :
    projectConfiguration b (X + Y) = projectConfiguration b X + projectConfiguration b Y := by
  funext i j
  exact AddCircle.coe_add (p := b.side.val) (X i j) (Y i j)

private def shiftSmoothFormTest (b : Box) (v : Interaction) (z : Torus b.side)
    (f : SmoothTest b v) : SmoothTest b v := by
  let a := uniformConfigurationShift b z
  let f' (X : Configuration b) := f.toFun (X + a)
  apply SmoothTest.ofContDiff b v f'
  · have h (Y : LiftedConfiguration b) :
        f' (projectConfiguration b Y) = f.toFun (projectConfiguration b (Y + liftConfiguration b a)) := by
      simp only [f', projectConfiguration_add_for_shift, project_liftConfiguration]
    simp_rw [h]
    exact f.smooth.comp (contDiff_id.add contDiff_const)
  · intro X hX
    have h := tsupport_comp_subset_preimage f.toFun (continuous_id.add continuous_const :
      Continuous (fun X : Configuration b ↦ X + a)) hX
    exact (shift_mem_allowed_iff b v z X).1 (f.support_allowed h)

private theorem derivative_shiftSmoothFormTest (b : Box) (v : Interaction) (z : Torus b.side)
    (f : SmoothTest b v) (p : Direction b) (X : Configuration b) :
    coordinateDerivative b (shiftSmoothFormTest b v z f).toFun p X =
      coordinateDerivative b f.toFun p (X + uniformConfigurationShift b z) := by
  let a := uniformConfigurationShift b z
  let g := shiftSmoothFormTest b v z f
  let e := cellDirection p
  change fderiv ℝ (fun Y : LiftedConfiguration b ↦ g.toFun (projectConfiguration b Y))
      (liftConfiguration b X) e =
    fderiv ℝ (fun Y : LiftedConfiguration b ↦ f.toFun (projectConfiguration b Y))
      (liftConfiguration b (X + a)) e
  rw [fderiv_apply_eq_deriv_line ((g.smooth.differentiable (by simp)) _),
    fderiv_apply_eq_deriv_line ((f.smooth.differentiable (by simp)) _)]
  congr 1
  funext t
  change f.toFun (projectConfiguration b (liftConfiguration b X + t • e) + a) =
    f.toFun (projectConfiguration b (liftConfiguration b (X + a) + t • e))
  rw [projectConfiguration_add_for_shift, projectConfiguration_add_for_shift,
    project_liftConfiguration, project_liftConfiguration, add_right_comm X]

/-- The common translation on wave and gradient data. -/
def cuttingTranslationJet (b : Box) (z : Torus b.side) : Jet b →L[ℂ] Jet b :=
  let L := (cuttingTranslationL2 b z).toContinuousLinearMap
  L.prodMap (ContinuousLinearMap.pi (fun p : Direction b ↦ L.comp (ContinuousLinearMap.proj p)))

theorem cuttingTranslationJet_fst (b : Box) (z : Torus b.side) (u : Jet b) :
    (cuttingTranslationJet b z u).1 = cuttingTranslationL2 b z u.1 := rfl

private theorem cuttingTranslationL2_toLp_of_shift (b : Box) (z : Torus b.side)
    {f g : Configuration b → ℂ} (hf : MemLp f 2 (volume : Measure (Configuration b)))
    (hg : MemLp g 2 (volume : Measure (Configuration b)))
    (h : ∀ X, g X = f (X + uniformConfigurationShift b z)) :
    cuttingTranslationL2 b z (hf.toLp f) = hg.toLp g := by
  apply Lp.ext
  let hQ := measurePreserving_uniformConfigurationShift b z
  have hF := hf.coeFn_toLp.comp_tendsto hQ.quasiMeasurePreserving.tendsto_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving (hf.toLp f) hQ, hF, hg.coeFn_toLp] with X h₁ h₂ h₃
  change cuttingTranslationL2 b z (hf.toLp f) X = (hf.toLp f) (X + uniformConfigurationShift b z) at h₁
  change (hf.toLp f) (X + uniformConfigurationShift b z) = f (X + uniformConfigurationShift b z) at h₂
  rw [h₁, h₂, h₃, h X]

private theorem cuttingTranslationJet_smooth (b : Box) (v : Interaction) (z : Torus b.side)
    (f : SmoothTest b v) :
    cuttingTranslationJet b z f.jet = (shiftSmoothFormTest b v z f).jet := by
  let g := shiftSmoothFormTest b v z f
  refine Prod.ext ?_ (funext fun p ↦ ?_)
  · exact cuttingTranslationL2_toLp_of_shift b z f.memLp g.memLp (fun _ ↦ rfl)
  · exact cuttingTranslationL2_toLp_of_shift b z (f.partial_memLp p) (g.partial_memLp p)
      (derivative_shiftSmoothFormTest b v z f p)

private theorem cuttingTranslationL2_isBosonic (b : Box) (z : Torus b.side) (ψ : ConfigurationL2 b)
    (hψ : IsBosonic b ψ) : IsBosonic b (cuttingTranslationL2 b z ψ) := by
  intro σ
  let a := uniformConfigurationShift b z
  let hR := measurePreserving_relabelConfiguration b σ
  let hS := measurePreserving_uniformConfigurationShift b z
  have h := cuttingTranslationL2_ae b z ψ
  have hR' := h.comp_tendsto hR.quasiMeasurePreserving.tendsto_ae
  have hS' := (hψ σ).comp_tendsto hS.quasiMeasurePreserving.tendsto_ae
  filter_upwards [h, hR', hS'] with X h₁ h₂ h₃
  change cuttingTranslationL2 b z ψ X = ψ (X + a) at h₁
  change cuttingTranslationL2 b z ψ (relabelConfiguration b σ X) =
    ψ (relabelConfiguration b σ X + a) at h₂
  change ψ (fun i ↦ (X + a) (σ i)) = ψ (X + a) at h₃
  have hX := funext (relabelConfiguration_apply b σ X)
  rw [← hX, h₂, h₁]
  convert h₃ using 2
  funext i
  rw [Pi.add_apply, Pi.add_apply, relabelConfiguration_apply]
  rfl

/-- Common translation acts within the bosonic form domain for either repulsion. -/
theorem cuttingTranslationJet_mem_formDomain (b : Box) (v : Interaction) (z : Torus b.side)
    {u : Jet b} (hu : u ∈ formDomain b v) : cuttingTranslationJet b z u ∈ formDomain b v := by
  have h : MapsTo (cuttingTranslationJet b z) (smoothJetSubmodule b v) (smoothJetSubmodule b v) := by
    rintro _ ⟨f, rfl⟩
    exact ⟨shiftSmoothFormTest b v z f, (cuttingTranslationJet_smooth b v z f).symm⟩
  exact ⟨h.closure (cuttingTranslationJet b z).continuous hu.1,
    cuttingTranslationL2_isBosonic b z u.1 hu.2⟩

/-- Translation preserves the mean kinetic and pair energies. -/
theorem quadraticEnergy_cuttingTranslationJet (b : Box) (v : Interaction) (z : Torus b.side)
    (u : Jet b) : quadraticEnergy b v (cuttingTranslationJet b z u) = quadraticEnergy b v u := by
  unfold quadraticEnergy
  have hKin (p : Direction b) : ‖(cuttingTranslationJet b z u).2 p‖ = ‖u.2 p‖ :=
    (cuttingTranslationL2 b z).norm_map (u.2 p)
  simp only [hKin, cuttingTranslationJet_fst]
  congr 1
  let a := uniformConfigurationShift b z
  let _ := configurationVolume_isAddHaarMeasure b
  calc
    _ = ∫ X : Configuration b, v.pairEnergy b (X + a) * ‖u.1 (X + a)‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [cuttingTranslationL2_ae b z u.1] with X hX
      change cuttingTranslationL2 b z u.1 X = u.1 (X + a) at hX
      rw [hX, pairEnergy_uniformConfigurationShift]
    _ = _ := integral_add_right_eq_self (fun X ↦ v.pairEnergy b X * ‖u.1 X‖ ^ 2) a

end
end BoseEinstein
