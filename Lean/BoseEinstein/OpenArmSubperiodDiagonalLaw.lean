import BoseEinstein.OpenArmSubperiodOpenRootPinnedArray

/-! # Closed subperiod law in diagonal fixed-root coordinates -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Separate the distinguished phase-zero position from the other outer endpoints. -/
def subperiodDiagonalEndpointEquiv (b : Box) (root : Fin b.particles) :
    LabelledEndpoints b ≃ᵐ Torus b.side × SubperiodOpenRootEndpointData b root :=
  ((MeasurableEquiv.refl (Configuration b)).prodCongr (splitRootConfiguration b root)).trans
    (MeasurableEquiv.prodAssoc.symm.trans
      (((MeasurableEquiv.prodComm : Configuration b × Torus b.side ≃ᵐ
        Torus b.side × Configuration b).prodCongr (MeasurableEquiv.refl (BathConfiguration b root))).trans
        MeasurableEquiv.prodAssoc))

theorem measurePreserving_subperiodDiagonalEndpointEquiv (b : Box) (root : Fin b.particles) :
    MeasurePreserving (subperiodDiagonalEndpointEquiv b root) (EndpointVolume b)
      ((volume : Measure (Torus b.side)).prod
        ((volume : Measure (Configuration b)).prod (volume : Measure (BathConfiguration b root)))) := by
  let μ := (volume : Measure (Torus b.side))
  let ν := (volume : Measure (Configuration b))
  let η := (volume : Measure (BathConfiguration b root))
  have hSplit := (MeasurePreserving.id ν).prod (measurePreserving_splitRootConfiguration b root)
  have hSwap := (Measure.measurePreserving_swap (μ := ν) (ν := μ)).prod (MeasurePreserving.id η)
  exact (measurePreserving_prodAssoc μ ν η).comp
    (hSwap.comp (((measurePreserving_prodAssoc ν μ η).symm MeasurableEquiv.prodAssoc).comp hSplit))

/-- Extract the distinguished position from the closed outer endpoints and
leave the midpoint, bath, exterior records, and indexed singleton arms. -/
def subperiodDiagonalCoordinates (b : Box) (root : Fin b.particles)
    (p : SubperiodOuterRecord b × ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side)) :
    Torus b.side × (SubperiodEndpointRecord b (SubperiodOpenRootEndpointData b root) ×
      ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side)) :=
  let e := subperiodDiagonalEndpointEquiv b root p.1.1
  (e.1, ((e.2, p.1.2), p.2))

theorem measurable_subperiodDiagonalCoordinates (b : Box) (root : Fin b.particles) :
    Measurable (subperiodDiagonalCoordinates b root) := by
  have h : Measurable (fun p : SubperiodOuterRecord b ×
      ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side) ↦
        subperiodDiagonalEndpointEquiv b root p.1.1) :=
    (subperiodDiagonalEndpointEquiv b root).measurable.comp measurable_fst.fst
  exact h.fst.prodMk ((h.snd.prodMk measurable_fst.snd).prodMk measurable_snd)

/-- A nested pinned-array test is measurable jointly in the two outer
configurations before any distinguished coordinate is fixed. -/
theorem measurable_lintegral_subperiodOuterPinnedArray (b : Box) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles))
    (assign : Fin 2 → Equiv.Perm (Fin b.particles))
    {f : SubperiodOuterRecord b × ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side) → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable (fun e : LabelledEndpoints b ↦ ∫⁻ q, f ((e, q.1), q.2)
      ∂subperiodTwoHalfRecordLaw b l r (subperiodOuterBranchEndpoints b τ e)
        (subperiodOuterBranchEndpoints b σ e) ⊗ₘ subperiodPinnedArmArrayKernel b hr
          (subperiodOuterBranchEndpoints b τ e) (subperiodOuterBranchEndpoints b σ e) assign) := by
  let K := subperiodOuterRecordKernel b l
  let η := subperiodOuterArmArrayKernel b hr τ σ assign
  let H := subperiodOuterHeat b l r τ σ
  let G (z : SubperiodOuterRecord b) := H z * ∫⁻ a, f (z, a) ∂η z
  have hK : IsFiniteKernel K := subperiodOuterRecordKernel_isFinite b hl
  have hη : IsMarkovKernel η := subperiodOuterArmArrayKernel_isMarkov b hr τ σ assign
  have hH : Measurable H := measurable_subperiodOuterHeat b l r τ σ
  have hG : Measurable G := hH.mul (hf.lintegral_kernel_prod_right' (κ := η))
  convert hG.lintegral_kernel_prod_right' (κ := K) using 1
  funext e
  let e₁ := subperiodOuterBranchEndpoints b τ e
  let e₂ := subperiodOuterBranchEndpoints b σ e
  let ηe := subperiodPinnedArmArrayKernel b hr e₁ e₂ assign
  let fe (q : SubperiodTwoHalfRecord b × ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side)) :=
    f ((e, q.1), q.2)
  have hηe : IsMarkovKernel ηe := subperiodPinnedArmArrayKernel_isMarkov b hr e₁ e₂ assign
  have hKe : IsFiniteMeasure (K e) := hK.isFiniteMeasure e
  have hfe : Measurable fe := hf.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hHe : Measurable (fun z ↦ H (e, z)) := hH.comp measurable_prodMk_left
  change (∫⁻ q, fe q ∂subperiodTwoHalfRecordLaw b l r e₁ e₂ ⊗ₘ ηe) = ∫⁻ z, G (e, z) ∂K e
  rw [subperiodTwoHalfRecordLaw_eq_withDensity_outer b hl r τ σ e, Measure.lintegral_compProd hfe,
    lintegral_withDensity_eq_lintegral_mul _ hHe (hfe.lintegral_kernel_prod_right' (κ := ηe))]
  apply lintegral_congr
  intro z
  change H (e, z) * (∫⁻ a, f ((e, z), a) ∂ηe z) = H (e, z) * (∫⁻ a, f ((e, z), a) ∂η (e, z))
  rw [subperiodOuterArmArrayKernel_apply b hr τ σ assign e z]

/-- The actual closed canonical subperiod law disintegrates over physical
root volume into the diagonal of the fixed open-root law. The test retains
the full exterior record and independently pinned arm array. -/
theorem lintegral_fixedTwoCutLoopMeasure_subperiodDiagonal (b : Box) (v : Interaction) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (root : Fin b.particles)
    (τ σ : Equiv.Perm (Fin b.particles)) (assign : Fin 2 → Equiv.Perm (Fin b.particles))
    {f : Torus b.side × (SubperiodEndpointRecord b (SubperiodOpenRootEndpointData b root) ×
      ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side)) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f (subperiodDiagonalCoordinates b root (fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ assign p))
        ∂fixedTwoCutLoopMeasure b v (l + r) τ σ) =
      ∫⁻ x, ∫⁻ p, f (x, p) ∂subperiodOpenRootPinnedArrayMeasure b v l hr root τ σ assign x x
        ∂(volume : Measure (Torus b.side)) := by
  let Y := SubperiodOpenRootEndpointData b root
  let A := (Fin b.particles × Fin 2) → ConfigurationPath 1 b.side
  let e := subperiodDiagonalEndpointEquiv b root
  let ν := (volume : Measure (Configuration b)).prod (volume : Measure (BathConfiguration b root))
  let test := f ∘ subperiodDiagonalCoordinates b root
  let Wo := OpenArmFreezeContext.subperiodFreezeWeight assign (fun _ _ a ↦ a)
    (subperiodOuterExterior b) v l r
  let W := OpenArmFreezeContext.subperiodFreezeWeight assign (fun _ _ a ↦ a)
    (subperiodOpenRootExterior b root) v l r
  let F (p : LabelledEndpoints b) := ∫⁻ q, Wo ((p, q.1), q.2) * test ((p, q.1), q.2)
    ∂subperiodTwoHalfRecordLaw b l r (subperiodOuterBranchEndpoints b τ p)
      (subperiodOuterBranchEndpoints b σ p) ⊗ₘ subperiodPinnedArmArrayKernel b hr
        (subperiodOuterBranchEndpoints b τ p) (subperiodOuterBranchEndpoints b σ p) assign
  have hTest : Measurable test := hf.comp (measurable_subperiodDiagonalCoordinates b root)
  have hWo : Measurable Wo := OpenArmFreezeContext.measurable_subperiodFreezeWeight assign (fun _ _ a ↦ a)
    (subperiodOuterExterior b) v l r (fun _ ↦ measurable_snd) (measurable_subperiodOuterExterior b)
  have hW : Measurable W := OpenArmFreezeContext.measurable_subperiodFreezeWeight assign (fun _ _ a ↦ a)
    (subperiodOpenRootExterior b root) v l r (fun _ ↦ measurable_snd) (measurable_subperiodOpenRootExterior b root)
  have hF : Measurable F := measurable_lintegral_subperiodOuterPinnedArray b hl hr τ σ assign (hWo.mul hTest)
  have he := measurePreserving_subperiodDiagonalEndpointEquiv b root
  calc
    _ = ∫⁻ p, F p ∂EndpointVolume b :=
      lintegral_fixedTwoCutLoopMeasure_subperiodPinnedArmArray b v hl hr τ σ assign hTest
    _ = ∫⁻ p, (F ∘ e.symm) p ∂(volume : Measure (Torus b.side)).prod ν :=
      MeasurePreserving.lintegral_map_equiv F e.symm (he.symm e)
    _ = ∫⁻ x, ∫⁻ z, F (e.symm (x, z)) ∂ν ∂(volume : Measure (Torus b.side)) :=
      lintegral_prod (F ∘ e.symm) (hF.comp e.symm.measurable).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro x
      let e₁ := subperiodOpenRootPins b root τ x
      let e₂ := subperiodOpenRootPins b root σ x
      let h₁ := measurable_subperiodOpenRootPins b root τ x
      let h₂ := measurable_subperiodOpenRootPins b root σ x
      have hFx : Measurable (fun p : SubperiodEndpointRecord b Y × A ↦ f (x, p)) :=
        hf.comp measurable_prodMk_left
      rw [subperiodOpenRootPinnedArrayMeasure, lintegral_subperiodEndpointPinnedPrior b e₁ e₂ h₁ h₂ ν
        hl hr assign hW hFx]
      apply lintegral_congr
      intro z
      unfold F
      have hPins (π : Equiv.Perm (Fin b.particles)) :
          subperiodOuterBranchEndpoints b π (e.symm (x, z)) = subperiodOpenRootPins b root π x z := rfl
      rw [hPins τ, hPins σ]
      apply lintegral_congr
      intro q
      have hCoords : subperiodDiagonalCoordinates b root ((e.symm (x, z), q.1), q.2) =
          (x, ((z, q.1), q.2)) := by
        change ((e (e.symm (x, z))).1, (((e (e.symm (x, z))).2, q.1), q.2)) = _
        rw [e.apply_symm_apply]
      exact congrArg₂ (· * ·) rfl (congrArg f hCoords)

end
end BoseEinstein
