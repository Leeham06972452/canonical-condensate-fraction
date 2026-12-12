import BoseEinstein.CanonicalSubperiodTerminalNativeEndpointRouteMixture
import BoseEinstein.DeletionTransportUniformNameTV

/-! # Averaging the fixed original-root comparison in a physical cell -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable (b : Box) (j : CanonicalSubperiodPairStratum b)
  (v : Interaction) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "F" => Subtype.val (Sigma.fst (Sigma.fst j))
local notation "s" => Sigma.snd (Sigma.fst j)
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "τ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd j))
local notation "σ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd (Sigma.snd j)))
local notation "Free" => CanonicalFreeMarks D
local notation "Pos" => Torus b.side
local notation "Ω" => SubperiodRemainder b
local notation "E[" c "]" => CanonicalSubperiodPairCellFibre b j c
local notation "tag[" root "]" => canonicalSubperiodPairOriginalRootTag b F s τ σ root
local notation "initial" => canonicalRepresentativeFreeAnchors D τ

local notation "weight" => canonicalSubperiodPairCellEndpointWeight b j v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "intensity" => canonicalSubperiodTerminalCellIntensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "sampler" => canonicalSubperiodPairCellEndpointSampler b j v hr radius regularity clearance
  anchorCap visitorCap baseline fill

/-- The signed site-weighted law with the original deleted particle name fixed. -/
def canonicalSubperiodPairCellFixedRootEndpointLaw {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) (κ : Kernel E[c] (c.1 → Pos)) [IsMarkovKernel κ]
    (site : Child m) (denom : ℝ) (Q : Set Pos) (e : E[c]) (root : Free) : SignedMeasure Ω :=
  ∑ a : c.1, (weight hm c a site denom Q e / intensity hm ⟨j, c⟩ site denom Q e) •
    deletionCanonicalUniformRouteLaw b tag[root] (canonicalSubperiodPairCellRouteEmbedding b j c root) a
      (canonicalSubperiodPairCellRouteHeld b j c root e) e.1 e.2.1 (κ e)

local notation "fixed" => canonicalSubperiodPairCellFixedRootEndpointLaw b j v hr radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 1200000 in
/-- The same error for every original root bounds the actual endpoint samplers. -/
theorem canonicalSubperiodPairCellEndpointSampler_totalVariation_le_of_fixedRoots
    {m : ℕ} (hm : 0 < m) (c : CanonicalSubperiodPairCellCode b j m) (κ : Kernel E[c] (c.1 → Pos))
    [IsMarkovKernel κ] (siteU siteV : Child m) {denomU denomV : ℝ} (hDU : 0 ≤ denomU) (hDV : 0 ≤ denomV)
    (U V : Set Pos) (fallback : Ω) (e : E[c])
    (hU : 0 < intensity hm ⟨j, c⟩ siteU denomU U e) (hV : 0 < intensity hm ⟨j, c⟩ siteV denomV V e)
    {ε : ℝ≥0∞} (hTV : ∀ root : Free,
      ((fixed hm c κ siteU denomU U e root) - (fixed hm c κ siteV denomV V e root)).totalVariation univ ≤ ε) :
    let _ := isMarkovKernel_canonicalSubperiodPairCellEndpointSampler b j v hr radius regularity clearance anchorCap
      visitorCap baseline fill hm c κ siteU hDU U fallback
    let _ := isMarkovKernel_canonicalSubperiodPairCellEndpointSampler b j v hr radius regularity clearance anchorCap
      visitorCap baseline fill hm c κ siteV hDV V fallback
    (((sampler hm c κ siteU denomU U fallback e).toSignedMeasure) -
      ((sampler hm c κ siteV denomV V fallback e).toSignedMeasure)).totalVariation univ ≤ ε := by
  intro _ _
  have hc : Nonempty c.1 := by
    by_contra! h
    exact hU.ne' (by simp [canonicalSubperiodTerminalCellIntensity, deletionLabelWeight])
  have : Nonempty Free := ⟨(initial).symm (Classical.choice hc).val⟩
  obtain ⟨_, hu⟩ := canonicalSubperiodPairCellEndpointSampler_toSignedMeasure_eq_fixedRootSum b j v hr
    radius regularity clearance anchorCap visitorCap baseline fill hm c κ siteU hDU U fallback e hU
  obtain ⟨_, hv⟩ := canonicalSubperiodPairCellEndpointSampler_toSignedMeasure_eq_fixedRootSum b j v hr
    radius regularity clearance anchorCap visitorCap baseline fill hm c κ siteV hDV V fallback e hV
  rw [hu, hv]
  exact deletionUniformSignedName_totalVariation_le (fixed hm c κ siteU denomU U e)
    (fixed hm c κ siteV denomV V e) hTV

end
end BoseEinstein
