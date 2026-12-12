import BoseEinstein.OpenArmSubperiodDiagonalLaw
import BoseEinstein.OpenArmSplitSubperiodLiftedLaw
import BoseEinstein.OpenArmCanonicalSubperiodFreezeLoss

/-! # The closed subperiod law in lifted split-root coordinates -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Preserve the windings, bridge noise and exterior paths while extracting
the distinguished pin from the closed phase-zero configuration. -/
def liftedSubperiodDiagonalCoordinates (b : Box) (root : Fin b.particles)
    (p : CanonicalSubperiodArmArray b) :
    Torus b.side × (SubperiodSplitRecord b root × ((Fin b.particles × Fin 2) → SubperiodSplitArm b)) :=
  let e := subperiodDiagonalEndpointEquiv b root p.1.1
  (e.1, ((e.2, p.1.2), p.2))

theorem measurable_liftedSubperiodDiagonalCoordinates (b : Box) (root : Fin b.particles) :
    Measurable (liftedSubperiodDiagonalCoordinates b root) := by
  have h := (subperiodDiagonalEndpointEquiv b root).measurable.comp
    (measurable_fst.fst : Measurable fun p : CanonicalSubperiodArmArray b ↦ p.1.1)
  exact h.fst.prodMk ((h.snd.prodMk measurable_fst.snd).prodMk measurable_snd)

private theorem subperiodLiftedDiagonal_armKernel (b : Box) {r : ℝ} (hr : 0 < r)
    (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles)) (x : Torus b.side)
    (z : SubperiodOpenRootEndpointData b root) (q : SubperiodTwoHalfRecord b) :
    openArmProductKernel (canonicalSubperiodLiftKernel b hr τ σ)
        ((subperiodDiagonalEndpointEquiv b root).symm (x, z), q) =
      openArmProductKernel (subperiodSplitLiftedKernel b hr root τ σ x x) (z, q) := by
  change Measure.pi (fun j ↦ canonicalSubperiodLiftKernel b hr τ σ j
    ((subperiodDiagonalEndpointEquiv b root).symm (x, z), q)) =
      Measure.pi (fun j ↦ subperiodSplitLiftedKernel b hr root τ σ x x j (z, q))
  apply congrArg Measure.pi
  funext j
  rw [canonicalSubperiodLiftKernel, subperiodSplitLiftedKernel, Kernel.comap_apply, Kernel.comap_apply]
  rfl

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 2000000 in
/-- The original closed lifted branch disintegrates over the distinguished
pin into the same lifted split law evaluated on the diagonal. Tests may see
all winding and bridge data used in the freezing observations. -/
theorem lintegral_canonicalSubperiodLiftedBranchMeasure_diagonal (b : Box) (v : Interaction)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (root : Fin b.particles)
    (τ σ : Equiv.Perm (Fin b.particles))
    {f : Torus b.side × (SubperiodSplitRecord b root × ((Fin b.particles × Fin 2) → SubperiodSplitArm b)) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ p, f (liftedSubperiodDiagonalCoordinates b root p) ∂canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) =
      ∫⁻ x, ∫⁻ p, f (x, p) ∂subperiodSplitLiftedLaw b v l hr root τ σ x x
        ∂(volume : Measure (Torus b.side)) := by
  let μ := (volume : Measure (Torus b.side))
  let ν := (volume : Measure (Configuration b)).prod (volume : Measure (BathConfiguration b root))
  let e := subperiodDiagonalEndpointEquiv b root
  let K := subperiodOuterRecordKernel b l
  let L := openArmProductKernel (canonicalSubperiodLiftKernel b hr τ σ)
  let W := subperiodFreezeWeight (subperiodCanonicalAssignment τ σ)
      (fun _ _ (a : CanonicalSubperiodLift b) ↦ openArmPinnedSamplePath b.side r a.2)
      (subperiodOuterExterior b) v l r
  let G (p : CanonicalSubperiodArmArray b) :=
    (subperiodOuterHeat b l r τ σ p.1 * W p) * f (liftedSubperiodDiagonalCoordinates b root p)
  let H (q : SubperiodOuterRecord b) := ∫⁻ a, G (q, a) ∂L q
  let F (p : LabelledEndpoints b) := ∫⁻ q, H (p, q) ∂K p
  have hK : IsFiniteKernel K := subperiodOuterRecordKernel_isFinite b hl
  have hL : IsMarkovKernel L := inferInstanceAs
    (IsMarkovKernel (openArmProductKernel (canonicalSubperiodLiftKernel b hr τ σ)))
  have hPrior : IsFiniteMeasure (subperiodOuterRecordLaw b l) := subperiodOuterRecordLaw_isFinite b hl
  have hHeat := (measurable_subperiodOuterHeat b l r τ σ).comp
    (measurable_fst : Measurable fun p : CanonicalSubperiodArmArray b ↦ p.1)
  have hW : Measurable W := measurable_subperiodFreezeWeight (subperiodCanonicalAssignment τ σ)
    (fun _ _ (a : CanonicalSubperiodLift b) ↦ openArmPinnedSamplePath b.side r a.2)
    (subperiodOuterExterior b) v l r
    (fun _ ↦ (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd)
    (measurable_subperiodOuterExterior b)
  have hTest : Measurable (f ∘ liftedSubperiodDiagonalCoordinates b root) :=
    hf.comp (measurable_liftedSubperiodDiagonalCoordinates b root)
  have hG : Measurable G := (hHeat.mul hW).mul hTest
  have hH : Measurable H := hG.lintegral_kernel_prod_right' (κ := L)
  have hF : Measurable F := hH.lintegral_kernel_prod_right' (κ := K)
  calc
    _ = ∫⁻ p, F p ∂EndpointVolume b := by
      change (∫⁻ p, (f ∘ liftedSubperiodDiagonalCoordinates b root) p
        ∂(subperiodOuterRecordLaw b l ⊗ₘ L).withDensity ((subperiodOuterHeat b l r τ σ ∘ Prod.fst) * W)) = _
      rw [lintegral_withDensity_eq_lintegral_mul _ (hHeat.mul hW) hTest]
      change (∫⁻ p, G p ∂subperiodOuterRecordLaw b l ⊗ₘ L) = _
      rw [Measure.lintegral_compProd hG]
      exact Measure.lintegral_compProd hH
    _ = ∫⁻ p, F (e.symm p) ∂μ.prod ν :=
      MeasurePreserving.lintegral_map_equiv F e.symm
        ((measurePreserving_subperiodDiagonalEndpointEquiv b root).symm e)
    _ = ∫⁻ x, ∫⁻ z, F (e.symm (x, z)) ∂ν ∂μ :=
      lintegral_prod (F ∘ e.symm) (hF.comp e.symm.measurable).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro x
      let e₁ := subperiodOpenRootPins b root τ x
      let e₂ := subperiodOpenRootPins b root σ x
      let he₁ := measurable_subperiodOpenRootPins b root τ x
      let he₂ := measurable_subperiodOpenRootPins b root σ x
      let Kx := subperiodEndpointRecordKernel b e₁ e₂ he₁ he₂ l
      let Lx := openArmProductKernel (subperiodSplitLiftedKernel b hr root τ σ x x)
      let Wx := subperiodFreezeWeight (subperiodCanonicalAssignment τ σ)
        (subperiodSplitTrajectory b root r) (subperiodOpenRootExterior b root) v l r
      let T (p : SubperiodSplitRecord b root × ((Fin b.particles × Fin 2) → SubperiodSplitArm b)) :=
        f (x, p)
      let Gx (p : SubperiodSplitRecord b root × ((Fin b.particles × Fin 2) → SubperiodSplitArm b)) :=
        (subperiodSplitHeat b root τ σ x x l r p.1 * Wx p) * T p
      have hKx : IsFiniteKernel Kx := subperiodEndpointRecordKernel_isFinite b e₁ e₂ he₁ he₂ hl
      have hLx : IsMarkovKernel Lx := inferInstanceAs
        (IsMarkovKernel (openArmProductKernel (subperiodSplitLiftedKernel b hr root τ σ x x)))
      have hPriorx : IsFiniteMeasure (subperiodSplitRecordLaw b root τ σ x x l) :=
        subperiodSplitRecordLaw_isFinite b root τ σ x x hl
      have hWx : Measurable Wx := measurable_subperiodFreezeWeight (subperiodCanonicalAssignment τ σ)
        (subperiodSplitTrajectory b root r) (subperiodOpenRootExterior b root) v l r
        (measurable_subperiodSplitTrajectory b root r) (measurable_subperiodOpenRootExterior b root)
      have hD : Measurable fun p : SubperiodSplitRecord b root ×
          ((Fin b.particles × Fin 2) → SubperiodSplitArm b) ↦
          subperiodSplitHeat b root τ σ x x l r p.1 * Wx p :=
        ((measurable_subperiodSplitHeat b root τ σ x x l r).comp measurable_fst).mul hWx
      have hT : Measurable T := hf.comp measurable_prodMk_left
      have hGx : Measurable Gx := hD.mul hT
      have hHx := hGx.lintegral_kernel_prod_right' (κ := Lx)
      rw [subperiodSplitLiftedLaw, lintegral_withDensity_eq_lintegral_mul _ hD hT]
      change _ = ∫⁻ p, Gx p ∂subperiodSplitRecordLaw b root τ σ x x l ⊗ₘ Lx
      rw [Measure.lintegral_compProd hGx]
      change (∫⁻ z, F (e.symm (x, z)) ∂ν) =
        ∫⁻ q, (∫⁻ a, Gx (q, a) ∂Lx q) ∂ν ⊗ₘ Kx
      rw [Measure.lintegral_compProd hHx]
      apply lintegral_congr
      intro z
      let p := e.symm (x, z)
      have hRecord : K p = Kx z := by
        change subperiodOuterRecordKernel b l p = subperiodEndpointRecordKernel b e₁ e₂ he₁ he₂ l z
        rw [subperiodOuterRecordKernel_apply b hl, subperiodEndpointRecordKernel_apply b e₁ e₂ he₁ he₂ hl]
        rfl
      change (∫⁻ q, H (p, q) ∂K p) = ∫⁻ q, (∫⁻ a, Gx ((z, q), a) ∂Lx (z, q)) ∂Kx z
      rw [hRecord]
      apply lintegral_congr
      intro q
      have hArm : L (p, q) = Lx (z, q) := subperiodLiftedDiagonal_armKernel b hr root τ σ x z q
      change (∫⁻ a, G ((p, q), a) ∂L (p, q)) = ∫⁻ a, Gx ((z, q), a) ∂Lx (z, q)
      rw [hArm]
      apply lintegral_congr
      intro a
      have hCoords : liftedSubperiodDiagonalCoordinates b root ((p, q), a) = (x, ((z, q), a)) := by
        change ((e p).1, (((e p).2, q), a)) = _
        rw [show e p = (x, z) from e.apply_symm_apply _]
      unfold G Gx T
      rw [hCoords]
      rfl

end
end BoseEinstein
