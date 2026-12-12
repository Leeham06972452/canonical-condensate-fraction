import BoseEinstein.CanonicalSubperiodTerminalHitReplacement
import BoseEinstein.CanonicalSubperiodTerminalNativeEndpointAtoms
import BoseEinstein.CanonicalSubperiodTerminalNativeArmScales
import BoseEinstein.GoodSiteCandidateCaps

/-! # Native local Gibbs bounds for terminal-hit replacement -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal Classical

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
local notation "pairing" => Sigma.snd (Sigma.snd (Sigma.snd j))
local notation "initial" => canonicalRepresentativeFreeAnchors D τ
local notation "ac" => Equiv.symm (canonicalFreeAssignmentPairNames D τ σ) (pairing, initial)
local notation "Pos" => Torus b.side
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "R[" c "]" => canonicalSubperiodPairCellNamedRetained b j initial c
local notation "out[" c "]" => canonicalSubperiodPairCellExteriorEquiv b j initial c
local notation "lift[" c "]" => canonicalSubperiodPairCellRetainedEquiv b j initial c
local notation "cells[" c "]" => canonicalSubperiodPairCellNamedCells b j initial c
local notation "η" => canonicalSubperiodTerminalCellMarginal v l hr radius regularity clearance anchorCap
  visitorCap baseline fill
local notation "Γ" => canonicalSubperiodTerminalGibbsKernel b j v l hr radius regularity clearance anchorCap
  visitorCap baseline fill
local notation "native" => canonicalSubperiodPairCellEndpointUnary b j v hr radius regularity clearance anchorCap
  visitorCap baseline fill
local notation "unary" => canonicalSubperiodRetainedUnary b v hr (Subtype.val (Prod.fst ac))
  (Subtype.val (Prod.snd ac)) F radius regularity clearance anchorCap visitorCap baseline fill
local notation "route" => canonicalSubperiodRouteUnary b v hr (Subtype.val (Prod.fst ac))
  (Subtype.val (Prod.snd ac)) F radius regularity clearance anchorCap visitorCap baseline fill
local notation "armAnchor" => canonicalSubperiodRouteArmAnchor b (Subtype.val (Prod.fst ac))
  (Subtype.val (Prod.snd ac)) F
local notation "routeAnchor" => canonicalSubperiodRouteAnchor b (Subtype.val (Prod.fst ac))
  (Subtype.val (Prod.snd ac)) F
local notation "paired" => canonicalSubperiodPairedArmFactor b v hr (Subtype.val (Prod.fst ac))
  (Subtype.val (Prod.snd ac)) F radius regularity clearance anchorCap visitorCap baseline fill
local notation "common" => canonicalSubperiodCommonUnary b v hr (Subtype.val (Prod.fst ac))
  (Subtype.val (Prod.snd ac)) F radius regularity clearance anchorCap visitorCap baseline fill

set_option maxHeartbeats 1700000 in
/-- The native conditional one-body factors have positive mass on almost
every measured exterior. Freezing and exposure divide the raw uniform
density bound by at most the lower bound for the surviving mass. The
physical incoming anchors bound the full directed exclusion degree. -/
theorem canonicalSubperiodTerminalNativeHitLocalBounds_ae
    (hl : 0 < l) (hSide : r ≤ b.side.val ^ 2) (cutoff : ℝ)
    {m : ℕ} (hm : 0 < m) (hRadius : radius = torusMeshWidth b.side m)
    (c : CanonicalSubperiodPairCellCode b j m) (hs : 0 ≤ clearance) (hsr : clearance ≤ radius)
    (hCell : ((visitorCap + anchorCap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) ≤ radius ^ 3 / 2)
    {lower upper : ℝ} (hLower : 0 < lower) (hUpper : 0 < upper)
    (hArm : CanonicalSubperiodTerminalNativeArmDensityBounds b j v l hr radius regularity clearance anchorCap
      visitorCap baseline fill cutoff lower upper hm c) :
    let G := deletionRetainedUnaryDensityConstant lower upper
    let M₀ := max G 2 / radius ^ 3
    let massFloor := 1 - M₀ * (((visitorCap + anchorCap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))
    let bad (x y : Pos) := torusDistance b.side x y ≤ clearance
    0 < massFloor →
    ∀ᵐ p ∂η cutoff hm ⟨j, c⟩, let e := out[c].symm p;
      (∀ i x, unary e.1 i x ≠ 0 → torusDistance b.side (routeAnchor e.1 i) x ≤ 6 * radius) ∧
      ∀ i : R[c],
        let g := deletionRetainedPositionUnary R[c] bad (unary e.1) e.2 i
        Integrable g volume ∧ 0 < (∫ x, g x) ∧
        (∀ᵐ x ∂(volume : Measure Pos), deletionNormalizedDensity volume g x ≤ M₀ / massFloor) ∧
        (deletionIncidentEdges (deletionTorusAnchorEdges b.side (fun i : R[c] ↦ routeAnchor e.1 i.val)
          radius clearance) i).card ≤ 2 * anchorCap := by
  intro G M₀ massFloor bad hFloor
  have hCompletion := canonicalSubperiodTerminalCellMarginal_positiveCompletion_ae b j v l hr radius
    regularity clearance anchorCap visitorCap baseline fill hl hSide cutoff hm c
  unfold CanonicalSubperiodTerminalNativeArmDensityBounds at hArm
  filter_upwards [hCompletion, hArm] with p hComp hArmAt
  obtain ⟨hCompact, hPins, u, huOut, hu⟩ := hComp
  obtain ⟨hUpperAt, hLowerAt⟩ := hArmAt
  let e := (out[c]).symm p
  let R := R[c]
  let J := ↥F ⊕ {i : Live // i ∉ R}
  let fixed : Finset J := Finset.univ
  let center : J → Pos := Sum.elim (fun k : ↥F ↦ e.1.1.2 k) e.2
  let mask := deletionRetainedFixedAllowed b.side fixed center clearance
  let home (i : R) := torusRouteHome b.side hm
    (canonicalSubperiodPhysicalPairAnchor b j p.1 ((lift[c]).symm i).val 0)
  let f (i : R) := route e.1 i.val
  let g := deletionRetainedPositionUnary R bad (unary e.1) e.2
  have hradius : 0 < radius := by
    rw [hRadius]
    exact div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hM : 0 ≤ M₀ := div_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans (le_max_right _ _)) (by positivity)
  refine ⟨?_, ?_⟩
  · intro i x hx
    have hPaired := paired_ne_zero_of_canonicalSubperiodRetainedUnary b v hr ac.1.val ac.2.val F
      radius regularity clearance anchorCap visitorCap baseline fill e.1 i x hx
    exact canonicalSubperiodPairedArmFactor_reach b v hr ac.1.val ac.2.val F radius regularity
      clearance anchorCap visitorCap baseline fill e.1 i 0 x hPaired
  have hMask : mask ⊆ canonicalSubperiodFixedAllowed b F clearance e.1 := by
    rw [canonicalSubperiodFixedAllowed_eq_routeMask]
    intro z hz
    change z ∉ ⋃ k ∈ fixed, deletionTorusExclusionBall b.side (center k) clearance at hz
    simp only [Set.mem_compl_iff, Set.mem_iUnion] at hz ⊢
    rintro ⟨k, _, hk⟩
    exact hz ⟨Sum.inl k, Finset.mem_univ _, hk⟩
  have hCount (i : R) : (fixed.filter fun k ↦ torusDistance b.side
      (armAnchor e.1 i.val 0) (center k) ≤ 7 * radius).card ≤ visitorCap + anchorCap := by
    let emb : J ↪ (↥F ⊕ Live) := (Function.Embedding.refl (↥F)).sumMap ⟨Subtype.val, Subtype.val_injective⟩
    refine (Finset.card_le_card_of_injOn emb (t := (Finset.univ : Finset (↥F ⊕ Live)).filter fun k ↦
      torusDistance b.side (armAnchor e.1 i.val 0) (Sum.elim (fun k : ↥F ↦ e.1.1.2 k) u k) ≤ 7 * radius)
      ?_ emb.injective.injOn).trans ?_
    · intro k hk
      have h := (Finset.mem_filter.mp hk).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      cases k with
      | inl k => exact h
      | inr k =>
        change torusDistance b.side (armAnchor e.1 i.val 0) (u k.val) ≤ 7 * radius
        rw [huOut k]
        exact h
    · exact card_canonicalSubperiodRouteCenters_le b v hr ac.1.val ac.2.val F radius regularity clearance
        anchorCap visitorCap baseline fill e.1 hPins u hu i.val hradius
  have hU (i : R) := canonicalSubperiodRouteUnary_bounds b v hr ac.1.val ac.2.val F
    radius regularity clearance anchorCap visitorCap baseline fill hm hRadius e.1 i.val (home i)
    (canonicalSubperiodPairCellRepresentativeHome_mem b j hm c p i)
    (hRadius.symm ▸ canonicalSubperiodPairCellRepresentative_retained b j c p hCompact i)
    fixed center hs hsr hMask hLower hUpper (hUpperAt i) (hLowerAt i) (hCount i) hCell
  have hPoint (i : R) (x : Pos) : f i x ≤ M₀ := ((hU i).2.2.2.2.1 x).2.trans
    (div_le_div_of_nonneg_right (le_max_left G 2) (by positivity))
  have hf : DeletionGibbsUnaryBounds volume M₀ (fun i (_ : Unit) ↦ f i) :=
    ⟨fun i _ ↦ (hU i).2.1, fun i _ ↦ (hU i).2.2.2.1, fun i _ x ↦ ((hU i).2.2.2.2.1 x).1,
      fun i _ ↦ ae_of_all _ (hPoint i)⟩
  obtain ⟨_, hNorm, _, _, _⟩ := deletionTorusFixedMask_normalized_bounds b.side
    (fun i : R ↦ armAnchor e.1 i.val 0) fixed center f hs hsr hM hf hPoint
    (fun i ↦ (hU i).2.2.2.2.2.2) hCount hFloor
  have hCommon (i : R) : common cells[c] R i e = g i := by
    unfold canonicalSubperiodCommonUnary g deletionRetainedPositionUnary canonicalSubperiodCellUnary
    rw [canonicalSubperiodPairCellNamedCells_retained_univ b j c i, indicator_univ]
  have hOutside : MeasurableSet (deletionRetainedPositionMask R bad e.2) := by
    change MeasurableSet (deletionRetainedPositionMask R (fun x y : Pos ↦ torusDistance b.side x y ≤ clearance) e.2)
    rw [deletionRetainedPositionMask_torus]
    exact (MeasurableSet.iUnion fun j ↦ measurableSet_deletionTorusExclusionBall b.side (e.2 j) clearance).compl
  intro i
  have hGInt : Integrable (g i) volume :=
    (integrable_canonicalSubperiodRetainedUnary b v hr ac.1.val ac.2.val F radius regularity clearance
      anchorCap visitorCap baseline fill hSide e.1 i.val).indicator hOutside
  have hNormEq : deletionNormalizedDensity volume (g i) =
      deletionNormalizedDensity volume (mask.indicator (f i)) := by
    rw [← hCommon i]
    exact canonicalSubperiodCommonUnary_normalized_eq_route b v hr ac.1.val ac.2.val F
      radius regularity clearance anchorCap visitorCap baseline fill cells[c] R i
      (canonicalSubperiodPairCellNamedCells_retained_univ b j c i) e (hU i).1.ne'
  have hNormalized : (∫ x, deletionNormalizedDensity volume (g i) x) = 1 := by
    rw [hNormEq]
    exact hNorm.normalized i ()
  have hGNonneg (x : Pos) : 0 ≤ g i x := by
    unfold g deletionRetainedPositionUnary canonicalSubperiodRetainedUnary
    exact indicator_nonneg (fun y _ ↦ indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) y) x
  have hGPos : 0 < ∫ x, g i x := by
    refine lt_of_le_of_ne (integral_nonneg hGNonneg) ?_
    intro hZero
    simp [deletionNormalizedDensity, hZero.symm] at hNormalized
  have hCap : ∀ᵐ x ∂(volume : Measure Pos), deletionNormalizedDensity volume (g i) x ≤ M₀ / massFloor := by
    rw [hNormEq]
    exact hNorm.upper i ()
  have hNonzero : ∃ x, g i x ≠ 0 := by
    by_contra! h
    exact hGPos.ne' (by simp [h])
  obtain ⟨x, hx⟩ := hNonzero
  have hDegree := canonicalSubperiodRetainedAnchorEdges_incident_le b v hr ac.1.val ac.2.val F
    radius regularity clearance anchorCap visitorCap baseline fill hradius.le hsr cells[c] R e i x
    (show common cells[c] R i e x ≠ 0 from hCommon i ▸ hx)
  exact ⟨hGInt, hGPos, hCap, hDegree⟩

/-- The native terminal-hit replacement follows from the measured arm
scales and physical exclusion volume. -/
theorem canonicalSubperiodPairCellHitProbability_sub_unary_le_of_nativeArmDensityBounds_ae
    (hl : 0 < l) (hSide : r ≤ b.side.val ^ 2) (cutoff : ℝ)
    {m : ℕ} (hm : 0 < m) (hRadius : radius = torusMeshWidth b.side m)
    (c : CanonicalSubperiodPairCellCode b j m) {Q : Set Pos} (hQ : MeasurableSet Q)
    (hs : 0 ≤ clearance) (hsr : clearance ≤ radius)
    (hCell : ((visitorCap + anchorCap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) ≤ radius ^ 3 / 2)
    {lower upper : ℝ} (hLower : 0 < lower) (hUpper : 0 < upper)
    (hArm : CanonicalSubperiodTerminalNativeArmDensityBounds b j v l hr radius regularity clearance anchorCap
      visitorCap baseline fill cutoff lower upper hm c) :
    let vol := 4 * Real.pi * clearance ^ 3
    let M₀ := max (deletionRetainedUnaryDensityConstant lower upper) 2 / radius ^ 3
    let massFloor := 1 - M₀ * (((visitorCap + anchorCap : ℕ) : ℝ) * vol)
    let M := M₀ / massFloor
    let loss := M * (((2 * anchorCap : ℕ) : ℝ) * vol)
    0 < massFloor → loss < 1 →
    ∀ᵐ p ∂η cutoff hm ⟨j, c⟩, ∀ a : c.1,
      |(∫ x in Q, deletionNormalizedDensity volume (native c p a) x) -
        (Γ hl hSide cutoff hm c p).real {u | u a ∈ Q}| ≤ loss := by
  intro vol M₀ massFloor M loss hFloor hLoss
  have hradius : 0 < radius := by
    rw [hRadius]
    exact div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hM₀ : 0 ≤ M₀ := div_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans (le_max_right _ _)) (by positivity)
  exact canonicalSubperiodPairCellHitProbability_sub_unary_le_ae b j v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl hSide cutoff hm c hQ (div_nonneg hM₀ hFloor.le) hs hLoss
    (canonicalSubperiodTerminalNativeHitLocalBounds_ae b j v l hr radius regularity clearance anchorCap visitorCap
      baseline fill hl hSide cutoff hm hRadius c hs hsr hCell hLower hUpper hArm hFloor)

end
end BoseEinstein
