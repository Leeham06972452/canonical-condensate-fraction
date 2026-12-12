import BoseEinstein.CanonicalSubperiodTerminalNativeGibbs
import BoseEinstein.CanonicalSubperiodTerminalNativeSamplerBind
import BoseEinstein.CanonicalSubperiodTerminalCellKernel

/-! # The physical samplers of the canonical terminal rectangle -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable (b : Box) (j : CanonicalSubperiodPairStratum b)
  (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Pos" => Torus b.side
local notation "Ω" => SubperiodRemainder b
local notation "F" => Subtype.val (Sigma.fst (Sigma.fst j))
local notation "s" => Sigma.snd (Sigma.fst j)
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "τ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd j))
local notation "initial" => canonicalRepresentativeFreeAnchors D τ
local notation "E[" c "]" => CanonicalSubperiodPairCellFibre b j c
local notation "out[" c "]" => canonicalSubperiodPairCellExteriorEquiv b j initial c
local notation "pos[" c "]" => canonicalSubperiodPairCellRetainedPositionsEquiv b j initial c
local notation "law" => canonicalSubperiodPairCellLaw_disintegrates b j v l hr radius regularity clearance
  anchorCap visitorCap baseline fill

/-- Disintegrate the actual selected closed law in its named exterior coordinates. -/
def canonicalSubperiodTerminalRepresentativeKernel (hl : 0 < l) (hSide : r ≤ b.side.val ^ 2)
    (q : ℝ) {m : ℕ} (hm : 0 < m) (c : CanonicalSubperiodPairCellCode b j m) :=
  (law hl hSide q hm c).choose

local notation "named" => canonicalSubperiodTerminalRepresentativeKernel b j v l hr radius regularity clearance
  anchorCap visitorCap baseline fill

theorem isMarkovKernel_canonicalSubperiodTerminalRepresentativeKernel (hl : 0 < l)
    (hSide : r ≤ b.side.val ^ 2) (q : ℝ) {m : ℕ} (hm : 0 < m) (c : CanonicalSubperiodPairCellCode b j m) :
    IsMarkovKernel (named hl hSide q hm c) := (law hl hSide q hm c).choose_spec.1

/-- The retained positions in the native, physical pairing coordinates. -/
def canonicalSubperiodTerminalGibbsKernel (hl : 0 < l) (hSide : r ≤ b.side.val ^ 2)
    (q : ℝ) {m : ℕ} (hm : 0 < m) (c : CanonicalSubperiodPairCellCode b j m) : Kernel E[c] (c.1 → Pos) :=
  ((named hl hSide q hm c).map pos[c]).comap (MeasurableEquiv.symm out[c]) (MeasurableEquiv.measurable _)

local notation "gibbs" => canonicalSubperiodTerminalGibbsKernel b j v l hr radius regularity clearance
  anchorCap visitorCap baseline fill

theorem isMarkovKernel_canonicalSubperiodTerminalGibbsKernel (hl : 0 < l)
    (hSide : r ≤ b.side.val ^ 2) (q : ℝ) {m : ℕ} (hm : 0 < m) (c : CanonicalSubperiodPairCellCode b j m) :
    IsMarkovKernel (gibbs hl hSide q hm c) := by
  have := isMarkovKernel_canonicalSubperiodTerminalRepresentativeKernel b j v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl hSide q hm c
  have := Kernel.IsMarkovKernel.map (named hl hSide q hm c) (pos[c]).measurable
  unfold canonicalSubperiodTerminalGibbsKernel
  infer_instance

theorem canonicalSubperiodTerminalGibbsKernel_compProd (hl : 0 < l)
    (hSide : r ≤ b.side.val ^ 2) (q : ℝ) {m : ℕ} (hm : 0 < m) (c : CanonicalSubperiodPairCellCode b j m) :
    ((canonicalSubperiodPairFibreMeasure b v l hr radius regularity clearance anchorCap visitorCap
      baseline fill q j).restrict {p | canonicalSubperiodPairCellCode b j hm p = c}).map
        (canonicalSubperiodPairCellSplit b j c) =
    (canonicalSubperiodTerminalCellMarginal v l hr radius regularity clearance anchorCap visitorCap
      baseline fill q hm ⟨j, c⟩) ⊗ₘ gibbs hl hSide q hm c := (law hl hSide q hm c).choose_spec.2.2.2

omit j in
/-- The original physical endpoint sampler at each terminal cell. -/
def canonicalSubperiodTerminalPhysicalSampler (hl : 0 < l) (hSide : r ≤ b.side.val ^ 2)
    (q : ℝ) {m : ℕ} (hm : 0 < m) (site : Child m) (denom : ℝ) (Q : Set Pos) (fallback : Ω)
    (k : CanonicalSubperiodTerminalCellIndex b m) :
    Kernel (CanonicalSubperiodPairCellFibre b k.1 k.2) Ω :=
  canonicalSubperiodPairCellEndpointSampler b k.1 v hr radius regularity clearance anchorCap visitorCap
    baseline fill hm k.2 (canonicalSubperiodTerminalGibbsKernel b k.1 v l hr radius regularity clearance
      anchorCap visitorCap baseline fill hl hSide q hm k.2) site denom Q fallback

local notation "sampler" => canonicalSubperiodTerminalPhysicalSampler b v l hr radius regularity clearance
  anchorCap visitorCap baseline fill

omit j v l hr radius regularity clearance anchorCap visitorCap baseline fill in
/-- A value for the Markov kernel on fibres with zero endpoint intensity. -/
def canonicalSubperiodZeroIntensityRemainder (hN : 0 < b.particles) : Ω := by
  let i : Fin b.particles := ⟨0, hN⟩
  let frozen : survivingSubperiodFrozenSets b i := ⟨⟨∅, by simp⟩, by simp [survivingSubperiodFrozenSets]⟩
  let selected : subperiodRootFreeSelections b i frozen.val.val :=
    ⟨fun _ ↦ false, by simp [subperiodRootFreeSelections, subperiodSplitRecordedMarkSet, frozen]⟩
  let recorded := subperiodSplitRecordedMarkSet b frozen.val.val selected.val
  let idKey : CanonicalRecordedAnchors recorded :=
    ⟨fun _ ↦ _, ⟨Equiv.refl _, rfl⟩⟩
  let tag : SubperiodRemainderTag b := ⟨i, frozen, selected, idKey, idKey⟩
  refine ⟨tag, ((0, fun j ↦ ?_), 0)⟩
  exact (Finset.notMem_empty j.val.1 j.property).elim

omit j in
theorem isMarkovKernel_canonicalSubperiodTerminalPhysicalSampler (hl : 0 < l) (hSide : r ≤ b.side.val ^ 2)
    (q : ℝ) {m : ℕ} (hm : 0 < m) (site : Child m) {denom : ℝ} (hD : 0 ≤ denom) (Q : Set Pos)
    (fallback : Ω) (k : CanonicalSubperiodTerminalCellIndex b m) :
    IsMarkovKernel (sampler hl hSide q hm site denom Q fallback k) := by
  have := isMarkovKernel_canonicalSubperiodTerminalGibbsKernel b k.1 v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl hSide q hm k.2
  exact isMarkovKernel_canonicalSubperiodPairCellEndpointSampler b k.1 v hr radius regularity clearance
    anchorCap visitorCap baseline fill hm k.2 _ site hD Q fallback

omit j in
theorem canonicalSubperiodTerminalPhysicalSampler_matches (hl : 0 < l) (hSide : r ≤ b.side.val ^ 2)
    (q : ℝ) {m : ℕ} (hm : 0 < m) (site : Child m) {denom : ℝ} (hD : 0 ≤ denom) (Q : Set Pos)
    (fallback : Ω) : CanonicalSubperiodTerminalCellKernelMatches b v l hr radius regularity clearance
      anchorCap visitorCap baseline fill hm q site denom Q (sampler hl hSide q hm site denom Q fallback) := by
  intro k
  have := isMarkovKernel_canonicalSubperiodTerminalGibbsKernel b k.1 v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl hSide q hm k.2
  exact canonicalSubperiodPairCellEndpointSampler_bind b k.1 v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl q hm k.2 _
    (canonicalSubperiodTerminalGibbsKernel_compProd b k.1 v l hr radius regularity clearance
      anchorCap visitorCap baseline fill hl hSide q hm k.2) site hD Q fallback

end
end BoseEinstein
