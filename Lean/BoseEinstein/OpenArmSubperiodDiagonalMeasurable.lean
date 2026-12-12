import BoseEinstein.OpenArmCanonicalSurvivingDiagonalCount

/-! # Measurability of the physical split law along the closed diagonal -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open OAI.HardSphere
open scoped ENNReal Classical

open private subperiodLiftedDiagonal_armKernel from BoseEinstein.OpenArmSubperiodLiftedDiagonal
open private measurableSet_canonicalSubperiodLiftedSurvives from BoseEinstein.OpenArmCanonicalSurvivingDiagonalCount

noncomputable section

set_option synthInstance.maxSize 512

variable (b : Box) (v : Interaction) (root : Fin b.particles)

local notation "I" => Fin b.particles
local notation "P" => Equiv.Perm I
local notation "X" => Torus b.side
local notation "A" => (I × Fin 2) → SubperiodSplitArm b
local notation "Y" => SubperiodSplitRecord b root × A

set_option maxHeartbeats 1800000 in
/-- Evaluating the exact diagonal split law on a measurable closed
observable gives a measurable function of the common root position. -/
theorem measurable_lintegral_subperiodSplitLiftedLaw_diagonal {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (τ σ : P) {f : CanonicalSubperiodArmArray b → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun x : X ↦ ∫⁻ p, f (subperiodDiagonalClosedRecord b root x p.1, p.2)
      ∂subperiodSplitLiftedLaw b v l hr root τ σ x x) := by
  let e := subperiodDiagonalEndpointEquiv b root
  let ν := (volume : Measure (Configuration b)).prod (volume : Measure (BathConfiguration b root))
  let K := subperiodOuterRecordKernel b l
  let L := openArmProductKernel (canonicalSubperiodLiftKernel b hr τ σ)
  let W := subperiodFreezeWeight (subperiodCanonicalAssignment τ σ)
    (fun _ _ (a : CanonicalSubperiodLift b) ↦ openArmPinnedSamplePath b.side r a.2)
    (subperiodOuterExterior b) v l r
  let G (p : CanonicalSubperiodArmArray b) := (subperiodOuterHeat b l r τ σ p.1 * W p) * f p
  let H (p : SubperiodOuterRecord b) := ∫⁻ a, G (p, a) ∂L p
  let U (p : LabelledEndpoints b) := ∫⁻ q, H (p, q) ∂K p
  have : IsFiniteKernel K := subperiodOuterRecordKernel_isFinite b hl
  have : IsMarkovKernel L := inferInstanceAs (IsMarkovKernel (openArmProductKernel (canonicalSubperiodLiftKernel b hr τ σ)))
  have hW : Measurable W := measurable_subperiodFreezeWeight (subperiodCanonicalAssignment τ σ)
    (fun _ _ (a : CanonicalSubperiodLift b) ↦ openArmPinnedSamplePath b.side r a.2)
    (subperiodOuterExterior b) v l r
    (fun _ ↦ (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd)
    (measurable_subperiodOuterExterior b)
  have hG : Measurable G := (((measurable_subperiodOuterHeat b l r τ σ).comp measurable_fst).mul hW).mul hf
  have hH : Measurable H := hG.lintegral_kernel_prod_right' (κ := L)
  have hU : Measurable U := hH.lintegral_kernel_prod_right' (κ := K)
  have hResult : Measurable (fun x : X ↦ ∫⁻ p, U (e.symm (x, p)) ∂ν) :=
    (hU.comp e.symm.measurable).lintegral_prod_right'
  convert hResult using 1
  funext x
  let pin₁ := subperiodOpenRootPins b root τ x
  let pin₂ := subperiodOpenRootPins b root σ x
  let Kx := subperiodEndpointRecordKernel b pin₁ pin₂ (measurable_subperiodOpenRootPins b root τ x)
    (measurable_subperiodOpenRootPins b root σ x) l
  let Lx := openArmProductKernel (subperiodSplitLiftedKernel b hr root τ σ x x)
  let Wx := subperiodFreezeWeight (subperiodCanonicalAssignment τ σ)
    (subperiodSplitTrajectory b root r) (subperiodOpenRootExterior b root) v l r
  let close (p : Y) := (subperiodDiagonalClosedRecord b root x p.1, p.2)
  let Gx (p : Y) := (subperiodSplitHeat b root τ σ x x l r p.1 * Wx p) * f (close p)
  have hKx : IsFiniteKernel Kx := subperiodEndpointRecordKernel_isFinite b pin₁ pin₂
    (measurable_subperiodOpenRootPins b root τ x) (measurable_subperiodOpenRootPins b root σ x) hl
  have : IsMarkovKernel Lx := inferInstanceAs (IsMarkovKernel (openArmProductKernel (subperiodSplitLiftedKernel b hr root τ σ x x)))
  have : IsFiniteMeasure (subperiodSplitRecordLaw b root τ σ x x l) :=
    subperiodSplitRecordLaw_isFinite b root τ σ x x hl
  have hWx : Measurable Wx := measurable_subperiodFreezeWeight (subperiodCanonicalAssignment τ σ)
    (subperiodSplitTrajectory b root r) (subperiodOpenRootExterior b root) v l r
    (measurable_subperiodSplitTrajectory b root r) (measurable_subperiodOpenRootExterior b root)
  have hClose : Measurable close := (((e.symm.measurable.comp (measurable_const.prodMk measurable_fst.fst)).prodMk
    measurable_fst.snd).prodMk measurable_snd)
  have hDensity : Measurable (fun p : Y ↦ subperiodSplitHeat b root τ σ x x l r p.1 * Wx p) :=
    ((measurable_subperiodSplitHeat b root τ σ x x l r).comp measurable_fst).mul hWx
  have hGx : Measurable Gx := hDensity.mul (hf.comp hClose)
  change (∫⁻ p, (f ∘ close) p ∂(subperiodSplitRecordLaw b root τ σ x x l ⊗ₘ Lx).withDensity
      (fun p ↦ subperiodSplitHeat b root τ σ x x l r p.1 * Wx p)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hDensity (hf.comp hClose)]
  change (∫⁻ p, Gx p ∂subperiodSplitRecordLaw b root τ σ x x l ⊗ₘ Lx) = _
  rw [Measure.lintegral_compProd hGx]
  change (∫⁻ p, (∫⁻ a, Gx (p, a) ∂Lx p) ∂ν ⊗ₘ Kx) = _
  rw [Measure.lintegral_compProd (hGx.lintegral_kernel_prod_right' (κ := Lx))]
  apply lintegral_congr
  intro p
  have hK : Kx p = K (e.symm (x, p)) := by
    change subperiodEndpointRecordKernel b pin₁ pin₂ (measurable_subperiodOpenRootPins b root τ x)
      (measurable_subperiodOpenRootPins b root σ x) l p = subperiodOuterRecordKernel b l (e.symm (x, p))
    rw [subperiodEndpointRecordKernel_apply b pin₁ pin₂ _ _ hl, subperiodOuterRecordKernel_apply b hl]
    rfl
  unfold U
  rw [hK]
  apply lintegral_congr
  intro z
  have hL : Lx (p, z) = L (e.symm (x, p), z) := (subperiodLiftedDiagonal_armKernel b hr root τ σ x p z).symm
  unfold H
  rw [hL]
  rfl

/-- The actual survivor slice sum, with the common root pin varying,
is measurable. This result does not use a positive expansion hypothesis. -/
theorem measurable_canonicalSubperiodSurvivingSplitDiagonalMass {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (τ σ : P) (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
    (baseline : OpenArmPhysicalFreezeRecord I (I × Fin 2) b.side) (S : Finset I) (fill : SubperiodSplitArm b) :
    Measurable (canonicalSubperiodSurvivingSplitDiagonalMass b r radius regularity clearance anchorCap visitorCap
      v l hr root τ σ baseline S fill) := by
  let D := canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
  let E : Set (CanonicalSubperiodArmArray b) := {p | root ∉ (D.dynamicGeometry baseline).terminalSet S D.markPosition p}
  have hE : MeasurableSet E := measurableSet_canonicalSubperiodLiftedSurvives b r radius regularity clearance
    anchorCap visitorCap baseline root S
  let f := E.indicator (1 : CanonicalSubperiodArmArray b → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hE
  convert measurable_lintegral_subperiodSplitLiftedLaw_diagonal b v root hl hr τ σ hf using 1
  funext x
  let D' := subperiodSplitFreezeData b root x x r radius regularity clearance anchorCap visitorCap
  let E' : Set Y := {p | root ∉ (D'.dynamicGeometry baseline).terminalSet S D'.markPosition p}
  let close (p : Y) := (subperiodDiagonalClosedRecord b root x p.1, p.2)
  have hClose : Measurable close := (((((subperiodDiagonalEndpointEquiv b root).symm.measurable.comp
    (measurable_const.prodMk measurable_fst.fst)).prodMk measurable_fst.snd).prodMk measurable_snd))
  have hE' : close ⁻¹' E = E' := by
    ext p
    let G := D.dynamicGeometry baseline
    let G' := D'.dynamicGeometry baseline
    change root ∉ G.terminalSet S D.markPosition (close p) ↔ root ∉ G'.terminalSet S D'.markPosition p
    constructor
    · intro h
      have hF := (canonicalSubperiodDiagonalTerminalSet_eq_iff b root x r radius regularity clearance anchorCap
        visitorCap baseline p.1 p.2 S h).mp rfl
      exact hF.symm ▸ h
    · intro h
      have hF := (canonicalSubperiodDiagonalTerminalSet_eq_iff b root x r radius regularity clearance anchorCap
        visitorCap baseline p.1 p.2 S h).mpr rfl
      exact hF.symm ▸ h
  have hE'Meas : MeasurableSet E' := hE' ▸ hE.preimage hClose
  rw [canonicalSubperiodSurvivingSplitDiagonalMass_eq_measure b r radius regularity clearance anchorCap visitorCap
    v hl hr root τ σ baseline S fill x]
  change subperiodSplitLiftedLaw b v l hr root τ σ x x E' = ∫⁻ p, f (close p) ∂subperiodSplitLiftedLaw b v l hr root τ σ x x
  rw [← lintegral_indicator_one hE'Meas]
  apply lintegral_congr
  intro p
  have hp : close p ∈ E ↔ p ∈ E' := Set.ext_iff.mp hE' p
  simp [f, Set.indicator, hp]

end
end BoseEinstein
