import BoseEinstein.BosonicInteraction
import BoseEinstein.BosonicProjection
import BoseEinstein.HardSphereUpstreamForm
import BoseEinstein.SoftHeatContinuity
import OAI.Analysis.HardSphere.Geometry.AllowedProjection

/-!
# Relabelling in the path law

Relabelling both the initial configuration and its Brownian noises
preserves the free path law. Both the hard-sphere survival condition
and the bounded interaction weight are invariant under this action.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ComplexConjugate InnerProductSpace

noncomputable section

private theorem continuous_relabelConfiguration (b : Box) (σ : Equiv.Perm (Fin b.particles)) :
    Continuous (relabelConfiguration b σ : Configuration b → Configuration b) := by
  apply continuous_pi
  intro i
  simpa only [relabelConfiguration_apply] using
    (continuous_apply (σ i) : Continuous (fun X : Configuration b ↦ X (σ i)))

/-- The same particle permutation at every time on a path. -/
def relabelPath (b : Box) (σ : Equiv.Perm (Fin b.particles))
    (ω : ConfigurationPath b.particles b.side) : ConfigurationPath b.particles b.side :=
  (⟨relabelConfiguration b σ, continuous_relabelConfiguration b σ⟩ : C(Configuration b, Configuration b)).comp ω

@[simp] theorem relabelPath_apply (b : Box) (σ : Equiv.Perm (Fin b.particles)) (ω : ConfigurationPath b.particles b.side)
    (u : Time) : relabelPath b σ ω u = relabelConfiguration b σ (ω u) := rfl

private theorem continuous_relabelPath (b : Box) (σ : Equiv.Perm (Fin b.particles)) :
    Continuous (relabelPath b σ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ConfigurationPath b.particles b.side × Time ↦
    relabelConfiguration b σ (p.1 p.2))
  exact (continuous_relabelConfiguration b σ).comp (continuous_fst.eval continuous_snd)

private def relabelNoise (b : Box) (σ : Equiv.Perm (Fin b.particles)) :
    CoordinatePaths b.particles ≃ᵐ CoordinatePaths b.particles :=
  MeasurableEquiv.piCongrLeft (fun _ : Direction b ↦ C(Time, ℝ))
    (σ.prodCongr (Equiv.refl (Fin 3))).symm

private theorem relabelNoise_apply (b : Box) (σ : Equiv.Perm (Fin b.particles))
    (w : CoordinatePaths b.particles) (i : Fin b.particles) (j : Fin 3) :
    relabelNoise b σ w (i, j) = w (σ i, j) := by
  simp [relabelNoise, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

private theorem relabelNoise_preserving (b : Box) (σ : Equiv.Perm (Fin b.particles)) :
    MeasurePreserving (relabelNoise b σ) (coordinateWiener b.particles) (coordinateWiener b.particles) :=
  measurePreserving_piCongrLeft (fun _ : Direction b ↦ wiener) (σ.prodCongr (Equiv.refl (Fin 3))).symm

theorem freePathLaw_relabel_preserving (b : Box) (σ : Equiv.Perm (Fin b.particles)) (t : ℝ) :
    MeasurePreserving (relabelPath b σ) (freePathLaw b.particles b.side t) (freePathLaw b.particles b.side t) := by
  refine ⟨(continuous_relabelPath b σ).measurable, ?_⟩
  let μ := wienerSampleMeasure b
  have hS := sampledTrajectory_preserving b t
  have hP := (relabelNoise_preserving b σ).prod (measurePreserving_relabelConfiguration b σ)
  have he : relabelPath b σ ∘ sampledTrajectory b t =
      sampledTrajectory b t ∘ Prod.map (relabelNoise b σ) (relabelConfiguration b σ) := by
    funext p
    apply ContinuousMap.ext
    intro u
    funext i j
    simp only [Function.comp_def, relabelPath_apply, sampledTrajectory, freeTrajectory,
      ContinuousMap.coe_mk, Prod.map, relabelConfiguration_apply, relabelNoise_apply]
  calc
    _ = μ.map (relabelPath b σ ∘ sampledTrajectory b t) := by
      rw [← Measure.map_map (continuous_relabelPath b σ).measurable hS.measurable, hS.map_eq]
    _ = μ.map (sampledTrajectory b t ∘ Prod.map (relabelNoise b σ) (relabelConfiguration b σ)) :=
      congrArg (fun f ↦ μ.map f) he
    _ = _ := by rw [← Measure.map_map hS.measurable hP.measurable, hP.map_eq, hS.map_eq]

theorem relabelPath_mem_staysAllowed (b : Box) (a : {a : ℝ // 0 < a}) (σ : Equiv.Perm (Fin b.particles))
    (ω : ConfigurationPath b.particles b.side) :
    relabelPath b σ ω ∈ staysAllowed b.particles b.side a.val ↔ ω ∈ staysAllowed b.particles b.side a.val := by
  simp only [staysAllowed, Set.mem_ofPred_eq, Set.range_subset_iff, HardSphereCompatibility.allowed_eq b a,
    relabelPath_apply, relabelConfiguration_mem_hardSphereDomain]

theorem killedPathLaw_relabel_preserving (b : Box) (a : {a : ℝ // 0 < a})
    (σ : Equiv.Perm (Fin b.particles)) (t : ℝ) :
    MeasurePreserving (relabelPath b σ) (killedPathLaw b.particles b.side a.val t)
      (killedPathLaw b.particles b.side a.val t) := by
  have h := freePathLaw_relabel_preserving b σ t
  refine ⟨h.measurable, ?_⟩
  have hA := (staysAllowed_open b.particles b.side a.val).measurableSet
  have hpre : relabelPath b σ ⁻¹' staysAllowed b.particles b.side a.val = staysAllowed b.particles b.side a.val :=
    Set.ext (relabelPath_mem_staysAllowed b a σ)
  ext S hS
  rw [Measure.map_apply h.measurable hS, killedPathLaw, Measure.restrict_apply (h.measurable hS),
    Measure.restrict_apply hS, ← hpre, ← preimage_inter, ← Measure.map_apply h.measurable (hS.inter hA), h.map_eq, hpre]

theorem softPathWeight_relabel (b : Box) (v : BoundedRepulsion) (σ : Equiv.Perm (Fin b.particles))
    (t : ℝ) (ω : ConfigurationPath b.particles b.side) : softPathWeight b v t (relabelPath b σ ω) = softPathWeight b v t ω := by
  simp only [softPathWeight, relabelPath_apply, Interaction.pairEnergy_relabel]

private theorem integral_weightedEndpoints_relabel (b : Box) (σ : Equiv.Perm (Fin b.particles)) (t : ℝ)
    (μ : Measure (ConfigurationPath b.particles b.side)) (hμ : μ ≤ freePathLaw b.particles b.side t)
    (hp : MeasurePreserving (relabelPath b σ) μ μ) (w : ConfigurationPath b.particles b.side → ℂ)
    (hm : Measurable w) (hw : ∀ ω, w (relabelPath b σ ω) = w ω) (f g : ConfigurationL2 b) :
    (∫ ω, conj (relabelL2 b σ f (ω 0)) * w ω * relabelL2 b σ g (ω 1) ∂μ) =
      ∫ ω, conj (f (ω 0)) * w ω * g (ω 1) ∂μ := by
  let F (ω : ConfigurationPath b.particles b.side) := conj (f (ω 0)) * w ω * g (ω 1)
  have hF : Measurable F := by
    have hf : Measurable (fun ω : ConfigurationPath b.particles b.side ↦ f (ω 0)) :=
      (Lp.stronglyMeasurable f).measurable.comp (continuous_eval_const (0 : Time)).measurable
    have hg : Measurable (fun ω : ConfigurationPath b.particles b.side ↦ g (ω 1)) :=
      (Lp.stronglyMeasurable g).measurable.comp (continuous_eval_const (1 : Time)).measurable
    exact (((continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp hf).mul hm).mul hg
  have hf := (freePathLaw_marginal b.particles b.side t 0).quasiMeasurePreserving.ae (relabelL2_ae_eq b σ f)
  have hg := (freePathLaw_marginal b.particles b.side t 1).quasiMeasurePreserving.ae (relabelL2_ae_eq b σ g)
  calc
    _ = ∫ ω, F (relabelPath b σ ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards [(ae_mono hμ) hf, (ae_mono hμ) hg] with ω h0 h1
      change relabelL2 b σ f (ω 0) = f (fun i ↦ ω 0 (σ i)) at h0
      change relabelL2 b σ g (ω 1) = g (fun i ↦ ω 1 (σ i)) at h1
      dsimp only [F]
      have he (u : Time) : relabelConfiguration b σ (ω u) = fun i ↦ ω u (σ i) :=
        funext (relabelConfiguration_apply b σ (ω u))
      rw [hw, h0, h1, relabelPath_apply, relabelPath_apply, he 0, he 1]
    _ = _ := by
      rw [← integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable, hp.map_eq]

private theorem relabelL2_one_apply (b : Box) (f : ConfigurationL2 b) : relabelL2 b 1 f = f := by
  apply Lp.ext
  filter_upwards [relabelL2_ae_eq b 1 f] with X hX
  simpa only [Equiv.Perm.one_apply, funext_iff] using hX

private theorem operator_relabel_commute_of_pairing (b : Box) (σ : Equiv.Perm (Fin b.particles))
    (T : ConfigurationL2 b →L[ℂ] ConfigurationL2 b)
    (h : ∀ x y, ⟪relabelL2 b σ x, T (relabelL2 b σ y)⟫_ℂ = ⟪x, T y⟫_ℂ)
    (g : ConfigurationL2 b) : T (relabelL2 b σ g) = relabelL2 b σ (T g) := by
  apply ext_inner_left ℂ
  intro f
  let f' := relabelL2 b σ⁻¹ f
  have hf : relabelL2 b σ f' = f := by
    change relabelL2 b σ (relabelL2 b σ⁻¹ f) = f
    rw [relabelL2_mul, mul_inv_cancel]
    exact relabelL2_one_apply b f
  calc
    _ = ⟪relabelL2 b σ f', T (relabelL2 b σ g)⟫_ℂ :=
      congrArg (fun x : ConfigurationL2 b ↦ ⟪x, T (relabelL2 b σ g)⟫_ℂ) hf.symm
    _ = ⟪f', T g⟫_ℂ := h f' g
    _ = ⟪relabelL2 b σ f', relabelL2 b σ (T g)⟫_ℂ := ((relabelL2 b σ).inner_map_map f' (T g)).symm
    _ = _ := by rw [hf]

theorem killedTransition_relabel (b : Box) (a : {a : ℝ // 0 < a})
    (σ : Equiv.Perm (Fin b.particles)) (t : ℝ) (g : ConfigurationL2 b) :
    killedTransition b.particles b.side a.val t (relabelL2 b σ g) =
      relabelL2 b σ (killedTransition b.particles b.side a.val t g) := by
  apply operator_relabel_commute_of_pairing
  intro f g
  rw [killedTransition_pairing, killedTransition_pairing]
  simpa only [mul_one] using integral_weightedEndpoints_relabel b σ t (killedPathLaw b.particles b.side a.val t)
    Measure.restrict_le_self (killedPathLaw_relabel_preserving b a σ t) (fun _ ↦ 1) measurable_const
    (fun _ ↦ rfl) f g

theorem softPathTransition_relabel (b : Box) (v : BoundedRepulsion)
    (σ : Equiv.Perm (Fin b.particles)) {t : ℝ} (ht : 0 ≤ t) (g : ConfigurationL2 b) :
    softPathTransition b v t ht (relabelL2 b σ g) =
      relabelL2 b σ (softPathTransition b v t ht g) := by
  apply operator_relabel_commute_of_pairing
  intro f g
  rw [softPathTransition_pairing, softPathTransition_pairing]
  exact integral_weightedEndpoints_relabel b σ t (freePathLaw b.particles b.side t) le_rfl
    (freePathLaw_relabel_preserving b σ t) (fun ω ↦ (softPathWeight b v t ω : ℂ))
    (Complex.continuous_ofReal.measurable.comp (measurable_softPathWeight b v t))
    (fun ω ↦ congrArg Complex.ofReal (softPathWeight_relabel b v σ t ω)) f g

/-- The killed path operator maps symmetric functions into the supported
symmetric Dirichlet subspace of the labelled space. -/
theorem exists_hardSphereL2_killedTransition (b : Box) (a : {a : ℝ // 0 < a}) (t : ℝ) (g : BosonicL2 b) :
    ∃ ψ : HardSphereL2 b a.val, ψ.val.val = killedTransition b.particles b.side a.val t g.val := by
  let g' := killedTransition b.particles b.side a.val t g.val
  have hg := (isBosonic_iff_fixed b g.val).mp ((mem_bosonicSubmodule b g.val).mp g.property)
  have hb : g' ∈ bosonicSubmodule b := by
    rw [mem_bosonicSubmodule, isBosonic_iff_fixed]
    intro σ
    rw [← killedTransition_relabel b a σ t g.val, hg σ]
  refine ⟨⟨⟨g', hb⟩, (mem_hardSphereSubmodule b a.val ⟨g', hb⟩).mpr ?_⟩, rfl⟩
  simpa only [HardSphereCompatibility.allowed_eq b a] using
    killedTransition_support b.particles b.side a.val t g.val

end
end BoseEinstein
