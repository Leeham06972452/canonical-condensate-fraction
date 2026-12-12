import BoseEinstein.CanonicalSubperiodTerminalPhysicalSampler
import BoseEinstein.DeletionTransportMeasuredEndpointWeights

/-! # Positive physical completions on the native terminal exterior -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal Classical

open private measurableSet_nativeCompactExterior from BoseEinstein.CanonicalSubperiodTerminalNativeGibbs

noncomputable section

variable (b : Box) (j : CanonicalSubperiodPairStratum b)
  (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "F" => Subtype.val (Sigma.fst (Sigma.fst j))
local notation "s" => Sigma.snd (Sigma.fst j)
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "τ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd j))
local notation "σ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd (Sigma.snd j)))
local notation "π" => Sigma.snd (Sigma.snd (Sigma.snd j))
local notation "Pos" => Torus b.side
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "initial" => canonicalRepresentativeFreeAnchors D τ
local notation "Assignments" => canonicalFreeAssignmentPairNames D τ σ

set_option maxHeartbeats 1750000 in
/-- Almost every actual native cell exterior has its recorded compact
pairs, the physical frozen incoming pins, and a positive completion of all
live positions preserving every observed outside coordinate. -/
theorem canonicalSubperiodTerminalCellMarginal_positiveCompletion_ae
    (hl : 0 < l) (hSide : r ≤ b.side.val ^ 2) (q : ℝ) {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) :
    let n := initial
    let a := (Assignments).symm (π, n)
    let R := canonicalSubperiodPairCellNamedRetained b j n c
    let E := canonicalSubperiodPairCellExteriorEquiv b j n c
    let η := canonicalSubperiodTerminalCellMarginal v l hr radius regularity clearance anchorCap visitorCap
      baseline fill q hm ⟨j, c⟩
    ∀ᵐ p ∂η,
      let e := E.symm p
      canonicalSubperiodPhysicalCompactPairs b j (torusMeshWidth b.side m) p.1 = c.1 ∧
        CanonicalSubperiodFrozenIncomingPins b (t := r) F e.1 ∧
        ∃ u : Live → Pos, (∀ i : {i // i ∉ R}, u i.val = e.2 i) ∧
          ∀ i, canonicalSubperiodPairedArmFactor b v hr a.1.val a.2.val F radius regularity clearance
            anchorCap visitorCap baseline fill e.1 i (u i) ≠ 0 := by
  intro n a R E η
  let cells := canonicalSubperiodPairCellNamedCells b j n c
  let M := canonicalSubperiodClosedSelectionSummand b v l hr a.1.val a.2.val F radius regularity clearance
    anchorCap visitorCap baseline fill q s
  let P := canonicalSubperiodCommonCellLaw b v l hr a.1.val a.2.val F radius regularity clearance
    anchorCap visitorCap baseline fill q s cells
  let T := splitOpenArmRecordedPositions (Z := Obs) (X := Pos) R
  let ξ := P.map (Prod.fst ∘ T)
  let B : Set (Obs × ({i : Live // i ∉ R} → Pos)) :=
    {e | canonicalSubperiodPhysicalCompactPairs b j (torusMeshWidth b.side m) e.1 = c.1}
  obtain ⟨_, _, _, hη, _⟩ := canonicalSubperiodPairCellLaw_disintegrates b j v l hr radius regularity
    clearance anchorCap visitorCap baseline fill hl hSide q hm c
  have hMap : η = (ξ.restrict B).map E := hη
  have hB : MeasurableSet B := measurableSet_nativeCompactExterior b j n c
  let g (p : Obs × (Live → Pos)) := ENNReal.ofReal ((canonicalSubperiodCutoffEndpointModel b v hr
    a.1.val a.2.val F radius regularity clearance anchorCap visitorCap baseline fill p.1).selectionWeight q s p.2)
  have hg : Measurable g := (measurable_canonicalSubperiodCutoffSelectionWeight b v hr a.1.val a.2.val F
    radius regularity clearance anchorCap visitorCap baseline fill q s).ennreal_ofReal
  have hLe : ξ.restrict B ≤ M.map (Prod.fst ∘ T) :=
    Measure.restrict_le_self.trans (Measure.map_mono (Measure.restrict_le_self (μ := M))
      (measurable_fst.comp T.measurable))
  have hSupp := canonicalSubperiodRouteEnvironment_completion_ae b v hr a.1.val a.2.val F radius regularity
    clearance anchorCap visitorCap baseline fill hl R g hg
  rw [hMap, E.measurableEmbedding.ae_map_iff]
  filter_upwards [(ae_mono hLe) hSupp, ae_restrict_mem (μ := ξ) hB] with e hs he
  have hA : canonicalSubperiodPhysicalCompactPairs b j (torusMeshWidth b.side m) e.1 = c.1 := he
  have hPins := canonicalSubperiodFrozenIncomingPins_of_observed b (t := r) a.1.val a.2.val F
    radius regularity clearance anchorCap visitorCap e.1 0 hs.1
  have hObs : (E e).1 = e.1 := rfl
  dsimp only
  rw [E.symm_apply_apply, hObs]
  exact ⟨hA, hPins, hs.2⟩


open private measurableSet_pairCellNamedCells from BoseEinstein.CanonicalSubperiodTerminalNativeGibbs

/-- Retained labels have no site-cell indicator in representative names. -/
theorem canonicalSubperiodPairCellNamedCells_retained_univ
    {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m) :
    ∀ i : canonicalSubperiodPairCellNamedRetained b j initial c,
      canonicalSubperiodPairCellNamedCells b j initial c i.val = univ := by
  intro i
  obtain ⟨a, ha, he⟩ := Finset.mem_map.mp i.property
  have hv : ((initial).symm a).val = i.val.val := congrArg (fun k : Live ↦ k.val) he
  have hi : i.val.val ∉ D := hv ▸ ((initial).symm a).property
  have hName : initial ⟨i.val.val, hi⟩ = a :=
    (congrArg (initial : CanonicalFreeMarks D → _) (Subtype.ext hv.symm)).trans ((initial).apply_symm_apply a)
  unfold canonicalSubperiodPairCellNamedCells
  rw [dite_eq_left hi]
  exact dite_eq_left (hName.symm ▸ ha)

/-- The representative raw Gibbs section appearing in the fixed-tag
comparison. The unary already includes frozen pins and the conditional
law adds exactly the masks from observed outside positions. -/
def canonicalSubperiodTerminalRepresentativeRawGibbs
    {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m)
    (e : Obs × ({i : Live // i ∉ canonicalSubperiodPairCellNamedRetained b j initial c} → Pos)) :
    Measure (canonicalSubperiodPairCellNamedRetained b j initial c → Pos) :=
  let ac := (Assignments).symm (π, initial)
  let R := canonicalSubperiodPairCellNamedRetained b j initial c
  let unary := canonicalSubperiodRetainedUnary b v hr ac.1.val ac.2.val F radius regularity clearance
    anchorCap visitorCap baseline fill e.1
  deletionExteriorConditional volume (deletionRetainedPositionWeight R
    (fun x y ↦ torusDistance b.side x y ≤ clearance) unary) e.2

local notation "raw" => canonicalSubperiodTerminalRepresentativeRawGibbs b j v hr radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 1900000 in
/-- The chosen representative version agrees almost everywhere with
the exact raw Gibbs section used in the fixed-tag comparison theorem. -/
theorem canonicalSubperiodTerminalRepresentativeKernel_eq_rawGibbs_ae
    (hl : 0 < l) (hSide : r ≤ b.side.val ^ 2) (q : ℝ) {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) :
    let η := canonicalSubperiodTerminalCellMarginal v l hr radius regularity clearance anchorCap visitorCap
      baseline fill q hm ⟨j, c⟩
    let E := canonicalSubperiodPairCellExteriorEquiv b j initial c
    ∀ᵐ p ∂η,
      canonicalSubperiodTerminalRepresentativeKernel b j v l hr radius regularity clearance anchorCap
        visitorCap baseline fill hl hSide q hm c (E.symm p) = raw c (E.symm p) := by
  intro η E
  let n := initial
  let ac := (Assignments).symm (π, n)
  let R := canonicalSubperiodPairCellNamedRetained b j n c
  let cells := canonicalSubperiodPairCellNamedCells b j n c
  let T := splitOpenArmRecordedPositions (Z := Obs) (X := Pos) R
  let P := canonicalSubperiodCommonCellLaw b v l hr ac.1.val ac.2.val F radius regularity clearance
    anchorCap visitorCap baseline fill q s cells
  let B : Set (Obs × ({i : Live // i ∉ R} → Pos)) :=
    {e | canonicalSubperiodPhysicalCompactPairs b j (torusMeshWidth b.side m) e.1 = c.1}
  let ξ := (P.map (Prod.fst ∘ T)).restrict B
  have h := (canonicalSubperiodPairCellLaw_disintegrates b j v l hr radius regularity clearance anchorCap
    visitorCap baseline fill hl hSide q hm c).choose_spec.2
  have hMap : η = ξ.map E := h.2.1
  rw [hMap, E.measurableEmbedding.ae_map_iff]
  filter_upwards [h.1] with e he
  rw [E.symm_apply_apply]
  calc
    _ = _ := he
    _ = _ := canonicalSubperiodCommonCellConditional_eq_retained b v hr ac.1.val ac.2.val F radius regularity
      clearance anchorCap visitorCap baseline fill cells (measurableSet_pairCellNamedCells b j n c) R
      (canonicalSubperiodPairCellNamedCells_retained_univ b j c) e

end
end BoseEinstein
