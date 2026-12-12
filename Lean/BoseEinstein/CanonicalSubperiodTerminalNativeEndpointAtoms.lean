import BoseEinstein.CanonicalSubperiodTerminalNativeFixedRootTV

/-! # Native endpoint atoms on the accepted intensity region -/
namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped Classical ENNReal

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
local notation "pairing" => Sigma.snd (Sigma.snd (Sigma.snd j))
local notation "initial" => canonicalRepresentativeFreeAnchors D τ
local notation "ac" => Equiv.symm (canonicalFreeAssignmentPairNames D τ σ) (pairing, initial)
local notation "Pos" => Torus b.side
local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "E[" c "]" => CanonicalSubperiodPairCellFibre b j c
local notation "out[" c "]" => canonicalSubperiodPairCellExteriorEquiv b j initial c
local notation "R[" c "]" => canonicalSubperiodPairCellNamedRetained b j initial c
local notation "lift[" c "]" => canonicalSubperiodPairCellRetainedEquiv b j initial c
local notation "cells[" c "]" => canonicalSubperiodPairCellNamedCells b j initial c
local notation "density" => canonicalSubperiodRecordedArmDensity b v hr (Subtype.val (Prod.fst ac))
  (Subtype.val (Prod.snd ac)) Finset.univ F radius regularity clearance anchorCap visitorCap baseline fill
local notation "anchor" => canonicalSubperiodRouteArmAnchor b (Subtype.val (Prod.fst ac))
  (Subtype.val (Prod.snd ac)) F
local notation "paired" => canonicalSubperiodPairedArmFactor b v hr (Subtype.val (Prod.fst ac))
  (Subtype.val (Prod.snd ac)) F radius regularity clearance anchorCap visitorCap baseline fill
local notation "route" => canonicalSubperiodRouteUnary b v hr (Subtype.val (Prod.fst ac))
  (Subtype.val (Prod.snd ac)) F radius regularity clearance anchorCap visitorCap baseline fill
local notation "weight" => canonicalSubperiodPairCellEndpointWeight b j v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "intensity" => canonicalSubperiodTerminalCellIntensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 3100000 in
/-- An actual terminal label on the accepted intensity region has atom
bounded by a constant times the reciprocal of the physical mesh width. -/
theorem canonicalSubperiodPairCellEndpointProbability_le
    {m : ℕ} (hm : 0 < m) (hRadius : radius = torusMeshWidth b.side m) (hLarge : 1 ≤ radius)
    (c : CanonicalSubperiodPairCellCode b j m) (p : E[c])
    (hCompact : canonicalSubperiodPhysicalCompactPairs b j (torusMeshWidth b.side m) p.1 = c.1)
    (hPins : CanonicalSubperiodFrozenIncomingPins b (t := r) F (out[c].symm p).1)
    (u : Live → Pos) (hu : ∀ i, paired (out[c].symm p).1 i (u i) ≠ 0)
    (huOut : ∀ i : {i : Live // i ∉ R[c]}, u i.val = (out[c].symm p).2 i)
    (hs : 0 ≤ clearance) (hsr : clearance ≤ radius)
    (hCell : ((visitorCap + anchorCap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) ≤ radius ^ 3 / 2)
    {lower upper δ : ℝ} (hLowerPos : 0 < lower) (hUpperPos : 0 < upper) (hδ : 0 < δ)
    (hUpper : ∀ (i : R[c]) d z, density (canonicalSubperiodRouteArm b F i.val d) ((out[c].symm p).1, z) ≤
      ENNReal.ofReal (upper / radius ^ 3))
    (hLower : ∀ (i : R[c]) d z, z ∈ canonicalSubperiodFixedAllowed b F clearance (out[c].symm p).1 →
      torusDistance b.side (anchor (out[c].symm p).1 i.val d) z ≤ 4 * radius →
      ENNReal.ofReal (lower / radius ^ 3) ≤ density (canonicalSubperiodRouteArm b F i.val d) ((out[c].symm p).1, z))
    (site : Child m) (Q : Set Pos) (hQ : 0 < (volume : Measure Pos).real Q) (a : c.1) :
    let G := deletionRetainedUnaryDensityConstant lower upper
    let M := max G 2 / radius ^ 3
    let d := 1 - M * (((visitorCap + anchorCap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))
    let I := intensity hm ⟨j, c⟩ site ((volume : Measure Pos).real Q) Q p
    0 < d → δ / 2 ≤ I →
    weight hm c a site ((volume : Measure Pos).real Q) Q p / I ≤
      (2 * (max G 2 / d) / δ) / radius := by
  intro G M d I hd hI
  let e := (out[c]).symm p
  let R := R[c]
  let J := ↥F ⊕ {i : Live // i ∉ R}
  let fixed : Finset J := Finset.univ
  let center : J → Pos := Sum.elim (fun k : ↥F ↦ e.1.1.2 k) e.2
  let mask := deletionRetainedFixedAllowed b.side fixed center clearance
  let home (i : R) := torusRouteHome b.side hm
    (canonicalSubperiodPhysicalPairAnchor b j p.1 ((lift[c]).symm i).val 0)
  let f (i : R) := route e.1 i.val
  let g (i : R) := deletionNormalizedDensity volume (mask.indicator (f i))
  let labels := Finset.univ.filter (fun i : R ↦ e ∈ canonicalSubperiodPairCellRepresentativeHome b j hm c site i)
  have hradius := zero_lt_one.trans_le hLarge
  have hG : 0 ≤ max G 2 := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_right _ _)
  have hMask : mask ⊆ canonicalSubperiodFixedAllowed b F clearance e.1 := by
    rw [canonicalSubperiodFixedAllowed_eq_routeMask]
    intro z hz
    change z ∉ ⋃ k ∈ fixed, deletionTorusExclusionBall b.side (center k) clearance at hz
    simp only [Set.mem_compl_iff, Set.mem_iUnion] at hz ⊢
    rintro ⟨k, _, hk⟩
    exact hz ⟨Sum.inl k, Finset.mem_univ _, hk⟩
  have hCount (i : R) : (fixed.filter fun k ↦ torusDistance b.side
      (anchor e.1 i.val 0) (center k) ≤ 7 * radius).card ≤ visitorCap + anchorCap := by
    let emb : J ↪ (↥F ⊕ Live) := (Function.Embedding.refl (↥F)).sumMap ⟨Subtype.val, Subtype.val_injective⟩
    refine (Finset.card_le_card_of_injOn emb (t := (Finset.univ : Finset (↥F ⊕ Live)).filter fun k ↦
      torusDistance b.side (anchor e.1 i.val 0) (Sum.elim (fun k : ↥F ↦ e.1.1.2 k) u k) ≤ 7 * radius)
      ?_ emb.injective.injOn).trans ?_
    · intro k hk
      have h := (Finset.mem_filter.mp hk).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      cases k with
      | inl k => exact h
      | inr k =>
        change torusDistance b.side (anchor e.1 i.val 0) (u k.val) ≤ 7 * radius
        rw [huOut k]
        exact h
    · exact card_canonicalSubperiodRouteCenters_le b v hr ac.1.val ac.2.val F radius regularity clearance
        anchorCap visitorCap baseline fill e.1 hPins u hu i.val hradius
  have hU (i : R) := canonicalSubperiodRouteUnary_bounds b v hr ac.1.val ac.2.val F
    radius regularity clearance anchorCap visitorCap baseline fill hm hRadius e.1 i.val (home i)
    (canonicalSubperiodPairCellRepresentativeHome_mem b j hm c p i)
    (hRadius.symm ▸ canonicalSubperiodPairCellRepresentative_retained b j c p hCompact i)
    fixed center hs hsr hMask hLowerPos hUpperPos (hUpper i) (hLower i) (hCount i) hCell
  have hPoint (i : R) (z : Pos) : f i z ≤ M := ((hU i).2.2.2.2.1 z).2.trans
    (div_le_div_of_nonneg_right (le_max_left G 2) (by positivity))
  have hf : DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ f i) :=
    ⟨fun i _ ↦ (hU i).2.1, fun i _ ↦ (hU i).2.2.2.1, fun i _ z ↦ ((hU i).2.2.2.2.1 z).1,
      fun i _ ↦ ae_of_all _ (hPoint i)⟩
  have hMass (i : R) : (∫ z, (paired e.1 i.val z).toReal) ≠ 0 := (hU i).1.ne'
  obtain ⟨_, hg, _, _, _⟩ := deletionTorusFixedMask_normalized_bounds b.side
    (fun i : R ↦ anchor e.1 i.val 0) fixed center f hs hsr (div_nonneg hG (by positivity)) hf hPoint
    (fun i ↦ (hU i).2.2.2.2.2.2) hCount hd
  have hExact : I = deletionEndpointIntensity (μ := volume) labels Q 1 g := by
    have hSum := canonicalSubperiodCommonLabelWeight_sum_eq_routeIntensity b v hr ac.1.val ac.2.val F
      radius regularity clearance anchorCap visitorCap baseline fill cells[c] R
      (canonicalSubperiodPairCellNamedCells_retained_univ b j c)
      (canonicalSubperiodPairCellRepresentativeHome b j hm c site) e 1 Q hMass
    calc
      _ = _ := canonicalSubperiodTerminalCellIntensity_eq_representative b j v hr radius regularity clearance
        anchorCap visitorCap baseline fill hm c site ((volume : Measure Pos).real Q) Q p
      _ = _ := by simpa only [one_mul] using hSum
  have hP := canonicalSubperiodPairCellEndpointProbability_eq_routeProbability b j v hr radius regularity
    clearance anchorCap visitorCap baseline fill hm c a site hQ.ne' Q p hMass
  change _ = deletionEndpointLabelProbability (μ := volume) labels Q g (lift[c] a) at hP
  rw [hP]
  have hBound (i : R) : ∀ᵐ z ∂(volume : Measure Pos), g i z ≤ (max G 2 / d) / radius ^ 3 := by
    filter_upwards [hg.upper i ()] with z hz
    exact hz.trans_eq (by change (max G 2 / radius ^ 3) / d = (max G 2 / d) / radius ^ 3; ring)
  simpa only [mul_one] using deletionEndpointLabelProbability_le (μ := volume) (G := max G 2 / d)
    (α := 1) (c := 1) labels Q g zero_lt_one hradius zero_lt_one (div_nonneg hG hd.le) hδ hQ
    (by simpa using deletionMarkingScale_subperiod hLarge) (fun i _ ↦ hg.integrable i ())
    (fun i _ ↦ hBound i) (hExact ▸ hI) (lift[c] a)

end
end BoseEinstein
