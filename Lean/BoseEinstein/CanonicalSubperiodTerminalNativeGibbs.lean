import BoseEinstein.CanonicalSubperiodTerminalPairExteriorEquiv

/-! # Conditional Gibbs law on the native paired exterior -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal Classical

open private commonCellLaw_sFinite from BoseEinstein.CanonicalSubperiodTerminalCommonEnvironment
open private refinedPairMass_eq_fixedPairMass from BoseEinstein.CanonicalSubperiodTerminalPhysicalPairWeights

noncomputable section

variable (b : Box) (j : CanonicalSubperiodPairStratum b)

local notation "F" => Subtype.val (Sigma.fst (Sigma.fst j))
local notation "s" => Sigma.snd (Sigma.fst j)
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "τ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd j))
local notation "σ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd (Sigma.snd j)))
local notation "π" => Sigma.snd (Sigma.snd (Sigma.snd j))
local notation "Anchor" => CanonicalSubperiodPairAnchor b j
local notation "Names" => (CanonicalFreeMarks D ≃ Anchor)
local notation "Pos" => Torus b.side
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "Fixed" => CanonicalSubperiodRecordedLiveMark b F s
local notation "G" => Obs × (Live → Pos)
local notation "Paired" => CanonicalSubperiodPairFibre b j
local notation "Assignments" => canonicalFreeAssignmentPairNames D τ σ
local notation "initial" => canonicalRepresentativeFreeAnchors D τ
local notation "label" => canonicalSubperiodPairLiveName b j
local notation "R[" n "," c "]" => canonicalSubperiodPairCellNamedRetained b j n c
local notation "E[" n "," c "]" => Obs × ({i : Live // i ∉ R[n, c]} → Pos)
local notation "Q[" c "]" => CanonicalSubperiodPairCellFibre b j c
local notation "S[" n "," c "]" => splitOpenArmRecordedPositions (Z := Obs) (X := Pos) R[n, c]
local notation "out[" n "," c "]" => canonicalSubperiodPairCellExteriorEquiv b j n c

/-- Split the native pair array into the measured exterior and the retained
physical positions. -/
def canonicalSubperiodPairCellSplit {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m) :
    Paired ≃ᵐ (Q[c] × (c.1 → Pos)) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((splitOpenArmRecordedPositions (Z := Obs × (Fixed → Pos)) (X := Pos) c.1).trans
      (MeasurableEquiv.prodAssoc.prodCongr (MeasurableEquiv.refl (c.1 → Pos))))

/-- Coordinate change on the retained positions. -/
def canonicalSubperiodPairCellRetainedPositionsEquiv (n : Names) {m : ℕ}
    (c : CanonicalSubperiodPairCellCode b j m) : (R[n, c] → Pos) ≃ᵐ (c.1 → Pos) where
  toFun u a := u (canonicalSubperiodPairCellRetainedEquiv b j n c a)
  invFun u i := u ((canonicalSubperiodPairCellRetainedEquiv b j n c).symm i)
  left_inv u := funext fun i ↦ congrArg u (Equiv.apply_symm_apply _ i)
  right_inv u := funext fun a ↦ congrArg u (Equiv.symm_apply_apply _ a)
  measurable_toFun := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun _ ↦ measurable_pi_apply _

local notation "U[" n "," c "]" => canonicalSubperiodPairCellRetainedPositionsEquiv b j n c

/-- Splitting off the compact variables commutes with reading the native
pair array from the representative coordinates. -/
theorem canonicalSubperiodPairCellSplit_fromNames (n : Names) {m : ℕ}
    (c : CanonicalSubperiodPairCellCode b j m) (p : G) :
    canonicalSubperiodPairCellSplit b j c (canonicalSubperiodPairCellFromNames b j n p) =
      (out[n, c].prodCongr U[n, c]) (S[n, c] p) := by
  refine Prod.ext (canonicalSubperiodPairCellFromNamedExterior_split b j n c p).symm ?_
  funext a
  exact canonicalSubperiodPairCellFromNames_free b j n a.val p

/-- The only nontrivial named cell constraints are the cells of exposed
free marks. Retained and recorded labels have no additional constraint. -/
def canonicalSubperiodPairCellNamedCells (n : Names) {m : ℕ}
    (c : CanonicalSubperiodPairCellCode b j m) (i : Live) : Set Pos :=
  if hi : i.val ∉ D then
    let a := n (⟨i.val, hi⟩ : CanonicalFreeMarks D)
    if ha : a ∈ c.1 then univ else torusMeshCell b.side (c.2 ⟨a, ha⟩)
  else univ

local notation "cells[" n "," c "]" => canonicalSubperiodPairCellNamedCells b j n c

private theorem measurableSet_pairCellNamedCells (n : Names) {m : ℕ}
    (c : CanonicalSubperiodPairCellCode b j m) (i : Live) : MeasurableSet (cells[n, c] i) := by
  unfold canonicalSubperiodPairCellNamedCells
  split
  · dsimp only
    split
    · exact MeasurableSet.univ
    · exact measurableSet_torusMeshCell b.side _
  · exact MeasurableSet.univ

private theorem namedLive_eq_pair (n : Names) (i : Live) (hi : i.val ∉ D) :
    label n (n ⟨i.val, hi⟩) = i :=
  Subtype.ext (congrArg (fun f : CanonicalFreeMarks D ↦ f.val)
    (n.symm_apply_apply (⟨i.val, hi⟩ : CanonicalFreeMarks D)))

private theorem pairCellNamedRetained_free (n : Names) {m : ℕ}
    (c : CanonicalSubperiodPairCellCode b j m) :
    R[n, c] ⊆ Finset.univ.filter (fun i ↦ ∀ k : RemainingArm F,
      canonicalSubperiodRemainingPair b F k = i → s k = false) := by
  intro i hi
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk ↦ ?_⟩
  apply Bool.eq_false_iff.mpr
  intro h
  exact (n.symm a).property (congrArg (fun x : Live ↦ x.val) hk ▸ mem_subperiodSplitRecordedMarkSet_of_selected b F s k h)


private theorem nativeCellCode_eq_iff {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) (p : Paired) :
    canonicalSubperiodPairCellCode b j hm p = c ↔
      (∀ a : {a : Anchor // a ∉ c.1}, p.2.2 a.val ∈ torusMeshCell b.side (c.2 a)) ∧
      canonicalSubperiodPhysicalCompactPairs b j (torusMeshWidth b.side m) p.1 = c.1 := by
  let I := canonicalSubperiodPhysicalCompactPairs b j (torusMeshWidth b.side m) p.1
  obtain ⟨R, code⟩ := c
  change (⟨I, fun a ↦ torusRouteHome b.side hm (p.2.2 a.val)⟩ : CanonicalSubperiodPairCellCode b j m) =
    ⟨R, code⟩ ↔ (∀ a : {a : Anchor // a ∉ R}, p.2.2 a.val ∈ torusMeshCell b.side (code a)) ∧ I = R
  constructor
  · intro h
    have hR : I = R := congrArg Sigma.fst h
    subst R
    have hCode := (Sigma.mk.inj_iff.mp h).2.eq
    exact ⟨fun a ↦ (torusRouteHome_eq_iff b.side hm _ _).mp (congrFun hCode a), rfl⟩
  · rintro ⟨h, hR⟩
    subst R
    exact congrArg (Sigma.mk I) (funext fun a ↦ (torusRouteHome_eq_iff b.side hm _ _).mpr (h a))

/-- Native and representative descriptions of the same measured slice.
The compact-set test only reads the frozen exterior. -/
theorem canonicalSubperiodPairCellNamedCode_eq_iff (n : Names) {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) (p : G) :
    canonicalSubperiodPairCellCode b j hm (canonicalSubperiodPairCellFromNames b j n p) = c ↔
      (∀ i, p.2 i ∈ cells[n, c] i) ∧
      canonicalSubperiodPhysicalCompactPairs b j (torusMeshWidth b.side m) p.1 = c.1 := by
  rw [nativeCellCode_eq_iff]
  simp_rw [canonicalSubperiodPairCellFromNames_free]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · intro h i
    by_cases hi : i.val ∉ D
    · let a := n (⟨i.val, hi⟩ : CanonicalFreeMarks D)
      by_cases ha : a ∈ c.1
      · have he : cells[n, c] i = univ := by
          unfold canonicalSubperiodPairCellNamedCells
          rw [dite_eq_left hi]
          exact dite_eq_left ha
        rw [he]
        exact mem_univ _
      · have he : cells[n, c] i = torusMeshCell b.side (c.2 ⟨a, ha⟩) := by
          unfold canonicalSubperiodPairCellNamedCells
          rw [dite_eq_left hi]
          exact dite_eq_right ha
        rw [he, ← namedLive_eq_pair b j n i hi]
        exact h ⟨a, ha⟩
    · have he : cells[n, c] i = univ := dite_eq_right hi
      rw [he]
      exact mem_univ _
  · intro h a
    let i := label n a.val
    have hi : i.val ∉ D := (n.symm a.val).property
    have ha : n (⟨i.val, hi⟩ : CanonicalFreeMarks D) = a.val := n.apply_symm_apply _
    have he : cells[n, c] i = torusMeshCell b.side (c.2 a) := by
      have hNot : n (⟨i.val, hi⟩ : CanonicalFreeMarks D) ∉ c.1 := ha.symm ▸ a.property
      unfold canonicalSubperiodPairCellNamedCells
      rw [dite_eq_left hi, dite_eq_right hNot]
      exact congrArg (fun k ↦ torusMeshCell b.side (c.2 k)) (Subtype.ext ha)
    exact he ▸ h i

private theorem measurableSet_nativeCompactExterior (n : Names) {m : ℕ}
    (c : CanonicalSubperiodPairCellCode b j m) :
    MeasurableSet {e : E[n, c] |
      canonicalSubperiodPhysicalCompactPairs b j (torusMeshWidth b.side m) e.1 = c.1} := by
  let R (e : E[n, c]) := canonicalSubperiodPhysicalCompactPairs b j (torusMeshWidth b.side m) e.1
  have he : {e | R e = c.1} = ⋂ a : Anchor, {e | a ∈ R e ↔ a ∈ c.1} := by
    ext e
    exact ⟨fun h ↦ mem_iInter.mpr fun a ↦ by change a ∈ R e ↔ a ∈ c.1; rw [h],
      fun h ↦ Finset.ext fun a ↦ mem_iInter.mp h a⟩
  rw [he]
  apply MeasurableSet.iInter
  intro a
  have h : MeasurableSet {e | a ∈ R e} :=
    measurable_fst (measurableSet_mem_canonicalSubperiodPhysicalCompactPairs b j (torusMeshWidth b.side m) a)
  by_cases ha : a ∈ c.1
  · simp only [ha, iff_true]
    exact h
  · simp only [ha, iff_false]
    exact h.compl


private theorem restrict_compProd_fst_preimage
    {E X : Type*} [MeasurableSpace E] [MeasurableSpace X] (ν : Measure E) [SFinite ν]
    (K : Kernel E X) [IsSFiniteKernel K] {B : Set E} (hB : MeasurableSet B) :
    (ν ⊗ₘ K).restrict (Prod.fst ⁻¹' B) = (ν.restrict B) ⊗ₘ K := by
  have hInd : Measurable (B.indicator (1 : E → ℝ≥0∞)) := measurable_const.indicator hB
  rw [← withDensity_indicator_one hB, Measure.withDensity_compProd hInd,
    ← withDensity_indicator_one (measurable_fst hB)]
  congr 1

private theorem map_compProd_both_equiv {A B X Y : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure A) [SFinite μ] (K : Kernel A X) [IsSFiniteKernel K]
    (e : A ≃ᵐ B) (f : X ≃ᵐ Y) :
    (μ ⊗ₘ K).map (e.prodCongr f) =
      (μ.map e) ⊗ₘ (K.map f).comap e.symm e.symm.measurable := by
  rw [← map_compProd_baseEquiv μ e (K.map f), Measure.compProd_map f.measurable,
    Measure.map_map (e.prodCongr (MeasurableEquiv.refl Y)).measurable (measurable_id.prodMap f.measurable)]
  rfl

variable (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "ν[" q "]" => canonicalSubperiodPairFibreMeasure b v l hr radius regularity clearance
  anchorCap visitorCap baseline fill q j

set_option maxHeartbeats 2900000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- The actual native cell law is the measured exterior followed by the
representative Gibbs kernel transported through the two exact coordinate
equivalences. Restricting to a compact-set stratum only restricts the
exterior marginal. -/
theorem canonicalSubperiodPairCellLaw_disintegrates
    (hl : 0 < l) (hSide : r ≤ b.side.val ^ 2) (q : ℝ) {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) :
    let n := initial
    let ac := (Assignments).symm (π, n)
    let P := canonicalSubperiodCommonCellLaw b v l hr ac.1.val ac.2.val F radius regularity clearance
      anchorCap visitorCap baseline fill q s cells[n, c]
    let ξ := P.map (Prod.fst ∘ S[n, c])
    let B : Set E[n, c] := {e | canonicalSubperiodPhysicalCompactPairs b j (torusMeshWidth b.side m) e.1 = c.1}
    let W := fun p : E[n, c] × (R[n, c] → Pos) ↦ deletionRetainedPositionWeight R[n, c]
      (fun x y ↦ torusDistance b.side x y ≤ clearance)
      (canonicalSubperiodCellUnary b v hr ac.1.val ac.2.val F radius regularity clearance
        anchorCap visitorCap baseline fill cells[n, c] p.1.1) (p.1.2, p.2)
    let M := (ν[q]).restrict {p | canonicalSubperiodPairCellCode b j hm p = c}
    let η := M.map (canonicalSubperiodPairCellRead b j c)
    ∃ κ : Kernel E[n, c] (R[n, c] → Pos), IsMarkovKernel κ ∧
      (κ =ᵐ[ξ.restrict B] deletionExteriorConditional volume W) ∧
      η = (ξ.restrict B).map out[n, c] ∧
      M.map (canonicalSubperiodPairCellSplit b j c) =
        η ⊗ₘ ((κ.map U[n, c]).comap out[n, c].symm out[n, c].symm.measurable) := by
  intro n ac P ξ B W M η
  let T := S[n, c]
  let read := canonicalSubperiodPairCellFromNames b j n
  let A : Set Paired := {p | canonicalSubperiodPairCellCode b j hm p = c}
  let P₀ := canonicalSubperiodClosedSelectionSummand b v l hr ac.1.val ac.2.val F radius regularity clearance
    anchorCap visitorCap baseline fill q s
  let C : Set G := {p | ∀ i, p.2 i ∈ cells[n, c] i}
  let E := Prod.fst ∘ T
  have hE : Measurable E := measurable_fst.comp T.measurable
  have hB : MeasurableSet B := measurableSet_nativeCompactExterior b j n c
  have hRead : Measurable read := measurable_canonicalSubperiodPairCellFromNames b j n
  have hBase : P₀.map read = ν[q] :=
    (refinedPairMass_eq_fixedPairMass b j v l hr radius regularity clearance anchorCap visitorCap baseline
      fill hl q).symm
  have hPull : read ⁻¹' A = E ⁻¹' B ∩ C := by
    ext p
    exact (canonicalSubperiodPairCellNamedCode_eq_iff b j n hm c p).trans and_comm
  have hRestriction : M = (P.restrict (E ⁻¹' B)).map read := by
    change (ν[q]).restrict A = _
    rw [← hBase, Measure.restrict_map hRead (measurableSet_canonicalSubperiodPairCellCode_eq b j hm c), hPull]
    change (P₀.restrict (E ⁻¹' B ∩ C)).map read = ((P₀.restrict C).restrict (E ⁻¹' B)).map read
    rw [Measure.restrict_restrict (hE hB)]
  have hη : η = (ξ.restrict B).map out[n, c] := by
    rw [show η = M.map (canonicalSubperiodPairCellRead b j c) from rfl, hRestriction,
      ← map_canonicalSubperiodPairCellFromNamedExterior b j n c]
    change (((P.restrict (E ⁻¹' B)).map E).map out[n, c]) = _
    rw [← Measure.restrict_map hE hB]
  obtain ⟨κ, hκ, hG, hP⟩ := canonicalSubperiodCommonCellLaw_disintegrates b v l hr ac.1.val ac.2.val F
    radius regularity clearance anchorCap visitorCap baseline fill hl hSide q s cells[n, c]
    (measurableSet_pairCellNamedCells b j n c) R[n, c] (pairCellNamedRetained_free b j n c)
  let := hκ
  have : SFinite P := commonCellLaw_sFinite b v l hr ac.1.val ac.2.val F radius regularity clearance
    anchorCap visitorCap baseline fill hl q s cells[n, c]
  have : SFinite ξ := by unfold ξ; infer_instance
  have hPN : (P.restrict (E ⁻¹' B)).map T = (ξ.restrict B) ⊗ₘ κ := by
    change (P.restrict (T ⁻¹' (Prod.fst ⁻¹' B))).map T = _
    rw [← Measure.restrict_map T.measurable (measurable_fst hB)]
    change (P.map T).restrict (Prod.fst ⁻¹' B) = _
    rw [show P.map T = ξ ⊗ₘ κ from hP, restrict_compProd_fst_preimage ξ κ hB]
  refine ⟨κ, hκ, ae_restrict_of_ae hG, hη, ?_⟩
  let S := canonicalSubperiodPairCellSplit b j c
  let V := out[n, c].prodCongr U[n, c]
  have hSplit : S ∘ read = V ∘ T := funext (canonicalSubperiodPairCellSplit_fromNames b j n c)
  rw [hRestriction, Measure.map_map S.measurable hRead, hSplit, ← Measure.map_map V.measurable T.measurable, hPN,
    map_compProd_both_equiv (ξ.restrict B) κ out[n, c] U[n, c], ← hη]

end
end BoseEinstein
