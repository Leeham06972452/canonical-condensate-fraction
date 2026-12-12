import BoseEinstein.CanonicalSubperiodTerminalNativeGibbs
import BoseEinstein.CanonicalSubperiodTerminalCellIntensity
import BoseEinstein.CanonicalSubperiodTerminalPairComplementReadout

/-! # Sampling physical labels with their literal unary masses -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal Classical

open private refinedPairMass_eq_fixedPairMass from BoseEinstein.CanonicalSubperiodTerminalPhysicalPairWeights

noncomputable section

variable (b : Box) (j : CanonicalSubperiodPairStratum b)

local instance nativeSamplerEquivMeasurableSpace {A B : Type} : MeasurableSpace (A ≃ B) := ⊤
local instance nativeSamplerEquivMeasurableSingleton {A B : Type} : MeasurableSingletonClass (A ≃ B) :=
  ⟨fun _ ↦ trivial⟩

local notation "F" => Subtype.val (Sigma.fst (Sigma.fst j))
local notation "s" => Sigma.snd (Sigma.fst j)
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "τ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd j))
local notation "σ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd (Sigma.snd j)))
local notation "π" => Sigma.snd (Sigma.snd (Sigma.snd j))
local notation "Anchor" => CanonicalSubperiodPairAnchor b j
local notation "Names" => (CanonicalFreeMarks D ≃ Anchor)
local notation "Pos" => Torus b.side
local notation "Paired" => CanonicalSubperiodPairFibre b j
local notation "Ω" => SubperiodRemainder b
local notation "E[" c "]" => CanonicalSubperiodPairCellFibre b j c
local notation "split[" c "]" => canonicalSubperiodPairCellSplit b j c
local notation "initial" => canonicalRepresentativeFreeAnchors D τ
local notation "nameLaw" => (Fintype.card Names : ℝ≥0∞)⁻¹ • (Measure.count : Measure Names)

private theorem isProbabilityMeasure_pairNameLaw : IsProbabilityMeasure (nameLaw) := by
  let : Nonempty Names := ⟨initial⟩
  have hCard : (Fintype.card Names : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := Names)).ne'
  refine ⟨?_⟩
  rw [Measure.smul_apply, smul_eq_mul, Measure.count_univ]
  simp only [ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel hCard (by simp)

private theorem const_prod_comp_measure
    {E X Y : Type*} [MeasurableSpace E] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure E) [SFinite μ] (ν : Measure X) [SFinite ν] (K : Kernel E Y) [IsSFiniteKernel K] :
    ((Kernel.const E ν) ×ₖ K) ∘ₘ μ = ν.prod (K ∘ₘ μ) := by
  rw [Measure.comp_eq_comp_const_apply, Kernel.const_prod_comp, Kernel.prod_apply, Kernel.const_apply,
    ← Measure.comp_eq_comp_const_apply]

/-- After drawing retained physical positions from the Gibbs kernel,
independently assign names and erase the nominated physical pair. -/
def canonicalSubperiodPairCellLabelKernel {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m)
    (κ : Kernel E[c] (c.1 → Pos)) (a : c.1) : Kernel E[c] Ω :=
  ((Kernel.const E[c] (nameLaw)) ×ₖ (Kernel.id ×ₖ κ)).map
    (fun p : Names × (E[c] × (c.1 → Pos)) ↦ canonicalSubperiodPairNamedErase b F s τ σ π p.1 a.val
      (split[c].symm p.2))

private theorem measurable_pairCellLabelRead {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m) (a : c.1) :
    Measurable (fun p : Names × (E[c] × (c.1 → Pos)) ↦
      canonicalSubperiodPairNamedErase b F s τ σ π p.1 a.val (split[c].symm p.2)) :=
  measurable_from_prod_countable_right fun n ↦
    (measurable_canonicalSubperiodPairNamedErase b F s τ σ π n a.val).comp split[c].symm.measurable

theorem isMarkovKernel_canonicalSubperiodPairCellLabelKernel {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m)
    (κ : Kernel E[c] (c.1 → Pos)) [IsMarkovKernel κ] (a : c.1) :
    IsMarkovKernel (canonicalSubperiodPairCellLabelKernel b j c κ a) := by
  have := isProbabilityMeasure_pairNameLaw b j
  exact Kernel.IsMarkovKernel.map _ (measurable_pairCellLabelRead b j c a)


variable (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "ν[" q "]" => canonicalSubperiodPairFibreMeasure b v l hr radius regularity clearance
  anchorCap visitorCap baseline fill q j
local notation "weight" => canonicalSubperiodPairCellEndpointWeight b j v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "intensity" => canonicalSubperiodTerminalCellIntensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "marginal" => canonicalSubperiodTerminalCellMarginal v l hr radius regularity clearance
  anchorCap visitorCap baseline fill

/-- The physical endpoint sampler first chooses a compact label by its
actual unary mass, then samples the retained positions and erases the label
with independently uniform original names. -/
def canonicalSubperiodPairCellEndpointSampler {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) (κ : Kernel E[c] (c.1 → Pos))
    (site : Child m) (denom : ℝ) (Q : Set Pos) (fallback : Ω) : Kernel E[c] Ω :=
  deletionEndpointSampler (canonicalSubperiodPairCellLabelKernel b j c κ)
    (Kernel.const E[c] (Measure.dirac fallback)) (fun a ↦ weight hm c a site denom Q)
    (fun a ↦ measurable_canonicalSubperiodPairCellEndpointWeight b j v hr radius regularity clearance
      anchorCap visitorCap baseline fill hm c a site denom Q)

local notation "sampler" => canonicalSubperiodPairCellEndpointSampler b j v hr radius regularity clearance
  anchorCap visitorCap baseline fill

theorem isMarkovKernel_canonicalSubperiodPairCellEndpointSampler {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) (κ : Kernel E[c] (c.1 → Pos)) [IsMarkovKernel κ]
    (site : Child m) {denom : ℝ} (hD : 0 ≤ denom) (Q : Set Pos) (fallback : Ω) :
    IsMarkovKernel (sampler hm c κ site denom Q fallback) := by
  have (a : c.1) : IsMarkovKernel (canonicalSubperiodPairCellLabelKernel b j c κ a) :=
    isMarkovKernel_canonicalSubperiodPairCellLabelKernel b j c κ a
  exact isMarkovKernel_deletionEndpointSampler _ _ _ _
    (fun a e ↦ canonicalSubperiodPairCellEndpointWeight_nonneg b j v hr radius regularity clearance
      anchorCap visitorCap baseline fill hm c a site hD Q e)

set_option synthInstance.maxHeartbeats 130000 in
private theorem nativePairSource_sFinite (hl : 0 < l) (q : ℝ) : SFinite ν[q] := by
  let ac := (canonicalFreeAssignmentPairNames D τ σ).symm (π, initial)
  have : IsFiniteMeasure (subperiodMarkExteriorPrior b l) := subperiodMarkExteriorPrior_isFinite b hl
  let ρ := canonicalSubperiodFrozenMarkPrior b l hr ac.1.val ac.2.val F
  have : IsFiniteMeasure ρ := by unfold ρ canonicalSubperiodFrozenMarkPrior; infer_instance
  let μ := ρ.prod (volume : Measure (UnfrozenMarkPositions b F))
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  let P := canonicalSubperiodClosedSelectionSummand b v l hr ac.1.val ac.2.val F radius regularity clearance
    anchorCap visitorCap baseline fill q s
  have : SFinite P := by
    change SFinite (μ.withDensity _)
    exact Measure.withDensity.instSFinite
  rw [refinedPairMass_eq_fixedPairMass b j v l hr radius regularity clearance anchorCap visitorCap baseline
    fill hl q]
  exact inferInstanceAs (SFinite (P.map (canonicalSubperiodPairedPositionReadout b F τ s ac.1)))



end
end BoseEinstein
