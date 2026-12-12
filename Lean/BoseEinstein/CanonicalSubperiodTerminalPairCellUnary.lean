import BoseEinstein.CanonicalSubperiodTerminalPhysicalPairWeights

/-! # The terminal unary is a measurable function of the native exterior -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal Classical

open private namedBath_anchorArray namedBath_center from BoseEinstein.CanonicalSubperiodTerminalPairNameUnary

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
local notation "Paired" => CanonicalSubperiodPairFibre b j
local notation "Assignments" => canonicalFreeAssignmentPairNames D τ σ
local notation "tag[" n "," a "]" => canonicalSubperiodPairNamedTag b F s τ σ π n a
local notation "named[" n "," a "]" => canonicalSubperiodPairNamedAssignment b F s τ σ π n a
local notation "bath[" n "," a "," p "]" => canonicalSubperiodPairNamedBath b F s τ σ π n a p
local notation "root[" n "," a "]" => canonicalSubperiodPairNamedRoot b F s τ n a

private theorem pairNamedOtherRetained_iff
    (n : Names) (a : Anchor) (p : Paired) (width : ℝ)
    (k : {k : Fin b.particles // k ≠ (n.symm a).val}) :
    k ∈ subperiodTerminalOtherRetained tag[n, a] bath[n, a, p] named[n, a] width ↔
      ∃ hk : k.val ∉ D, n ⟨k.val, hk⟩ ∈ canonicalSubperiodPhysicalCompactPairs b j width p.1 := by
  let ac := (Assignments).symm (π, n)
  let pin (k : Fin b.particles) (d : Fin 2) :=
    (subperiodHalfAt (subperiodTerminalSplitRecord tag[n, a] bath[n, a, p]).1.2 d).1
      ((subperiodCanonicalAssignment ac.1.val ac.2.val d).symm k)
  have hPin (hk : k.val ∉ D) (d : Fin 2) :
      pin k.val d = canonicalSubperiodPhysicalPairAnchor b j p.1 (n ⟨k.val, hk⟩) d := by
    let a' := n (⟨k.val, hk⟩ : CanonicalFreeMarks D)
    have hRoot : (n.symm a').val = k.val :=
      congrArg Subtype.val (n.symm_apply_apply (⟨k.val, hk⟩ : CanonicalFreeMarks D))
    have he := canonicalSubperiodPairNamedAnchor_eq_physical b j n a' p d
    change (subperiodHalfAt (subperiodTerminalSplitRecord tag[n, a'] bath[n, a', p]).1.2 d).1
      ((subperiodCanonicalAssignment ac.1.val ac.2.val d).symm (n.symm a').val) = _ at he
    rw [namedBath_anchorArray, hRoot] at he
    unfold pin
    rw [namedBath_anchorArray]
    exact he
  change k ∈ (Finset.univ : Finset {k : Fin b.particles // k ≠ (n.symm a).val}).filter
      (fun k ↦ k.val ∉ D ∧ torusDistance b.side (pin k.val 0) (pin k.val 1) ≤ width) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, canonicalSubperiodPhysicalCompactPairs]
  constructor
  · rintro ⟨hk, h⟩
    exact ⟨hk, (congrArg₂ (torusDistance b.side) (hPin hk 0) (hPin hk 1)) ▸ h⟩
  · rintro ⟨hk, h⟩
    exact ⟨hk, (congrArg₂ (torusDistance b.side) (hPin hk 0) (hPin hk 1)).symm ▸ h⟩

private theorem pairNamedBathCenter_free
    (n : Names) (a : Anchor) (p : Paired) (k : {k : Fin b.particles // k ≠ (n.symm a).val}) (hk : k.val ∉ D) :
    subperiodTerminalBathCenter tag[n, a] bath[n, a, p] k = p.2.2 (n ⟨k.val, hk⟩) := by
  let ac := (Assignments).symm (π, n)
  have hE : (Assignments) ac = (π, n) := (Assignments).apply_symm_apply _
  have he := congrArg (fun x : (_ ≃ _) × Names ↦ x.2 (⟨k.val, hk⟩ : CanonicalFreeMarks D)) hE
  have hF : k.val ∉ F := fun h ↦ hk (subset_subperiodSplitRecordedMarkSet b F s h)
  rw [namedBath_center b F s τ σ π n a p k, dite_eq_right hF]
  change (canonicalSubperiodPairInsertNames b F s τ ac.1 p).2 ⟨k.val, hF⟩ = _
  simp only [canonicalSubperiodPairInsertNames, dite_eq_right hk]
  exact congrArg p.2.2 he


local notation "Fixed" => CanonicalSubperiodRecordedLiveMark b F s

/-- The physical one-body mask excludes the observed frozen, recorded, and
outside free marks. The remaining compact positions do not enter it. -/
def canonicalSubperiodPairCellAllowed (clearance : ℝ) {m : ℕ}
    (c : CanonicalSubperiodPairCellCode b j m) (e : CanonicalSubperiodPairCellFibre b j c) : Set Pos :=
  {x | (∀ k : ↥F, clearance < torusDistance b.side (e.1.1.2 k) x) ∧
    (∀ k : Fixed, clearance < torusDistance b.side (e.2.1 k) x) ∧
    ∀ k : {k : Anchor // k ∉ c.1}, clearance < torusDistance b.side (e.2.2 k) x}

set_option maxHeartbeats 1700000 in
private theorem pairNamedBathFixedMask_eq
    (clearance : ℝ) (n : Names) {m : ℕ} (hm : 0 < m) (c : CanonicalSubperiodPairCellCode b j m)
    (a : c.1) (p : Paired) (hc : canonicalSubperiodPairCellCode b j hm p = c) :
    let t := tag[n, a.val]
    let y := bath[n, a.val, p]
    let R := subperiodTerminalOtherRetained t y named[n, a.val] (torusMeshWidth b.side m)
    deletionRetainedFixedAllowed b.side (Finset.univ \ R) (subperiodTerminalBathCenter t y) clearance =
      canonicalSubperiodPairCellAllowed b j clearance c (canonicalSubperiodPairCellRead b j c p) := by
  intro t y R
  let K := {k : Fin b.particles // k ≠ (n.symm a.val).val}
  let center := subperiodTerminalBathCenter t y
  have hCompact : canonicalSubperiodPhysicalCompactPairs b j (torusMeshWidth b.side m) p.1 = c.1 :=
    congrArg Sigma.fst hc
  have hRet (k : K) : k ∈ R ↔ ∃ hk : k.val ∉ D, n ⟨k.val, hk⟩ ∈ c.1 :=
    (pairNamedOtherRetained_iff b j n a.val p (torusMeshWidth b.side m) k).trans
      (congrArg (fun U : Finset Anchor ↦ ∃ hk : k.val ∉ D, n ⟨k.val, hk⟩ ∈ U) hCompact).to_iff
  have hFixedNoRoot (k : Fin b.particles) (hk : k ∈ D) : k ≠ (n.symm a.val).val :=
    fun he ↦ (n.symm a.val).property (he ▸ hk)
  have hCenterF (k : K) (hk : k.val ∈ F) : center k = p.1.1.2 ⟨k.val, hk⟩ :=
    (namedBath_center b F s τ σ π n a.val p k).trans (dite_eq_left hk)
  have hCenterD (k : K) (hk : k.val ∈ D) (hF : k.val ∉ F) : center k = p.2.1 ⟨⟨k.val, hF⟩, hk⟩ := by
    change subperiodTerminalBathCenter tag[n, a.val] bath[n, a.val, p] k = _
    rw [namedBath_center b F s τ σ π n a.val p k, dite_eq_right hF]
    simp only [canonicalSubperiodPairInsertNames, dite_eq_left hk]
  have hCenterFree (k : K) (hk : k.val ∉ D) : center k = p.2.2 (n ⟨k.val, hk⟩) :=
    pairNamedBathCenter_free b j n a.val p k hk
  ext x
  simp only [deletionRetainedFixedAllowed, mem_compl_iff, mem_iUnion, not_exists, Finset.mem_sdiff,
    Finset.mem_univ, true_and, deletionTorusExclusionBall, mem_ofPred_eq, not_le]
  change (∀ k : K, k ∉ R → clearance < torusDistance b.side (center k) x) ↔
    (∀ k : ↥F, clearance < torusDistance b.side (p.1.1.2 k) x) ∧
    (∀ k : Fixed, clearance < torusDistance b.side (p.2.1 k) x) ∧
    ∀ k : {k : Anchor // k ∉ c.1}, clearance < torusDistance b.side (p.2.2 k.val) x
  constructor
  · intro h
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · have hk := subset_subperiodSplitRecordedMarkSet b F s k.property
      let k' : K := ⟨k.val, hFixedNoRoot k.val hk⟩
      have hNot : k' ∉ R := fun h ↦ by obtain ⟨hf, _⟩ := (hRet k').mp h; exact hf hk
      simpa only [hCenterF k' k.property] using h k' hNot
    · let k' : K := ⟨k.val.val, hFixedNoRoot k.val.val k.property⟩
      have hNot : k' ∉ R := fun h ↦ by obtain ⟨hf, _⟩ := (hRet k').mp h; exact hf k.property
      change clearance < torusDistance b.side (p.2.1 ⟨⟨k'.val, k.val.property⟩, k.property⟩) x
      simpa only [hCenterD k' k.property k.val.property] using h k' hNot
    · let name := n.symm k.val
      have hName : n name = k.val := n.apply_symm_apply _
      have hne : name.val ≠ (n.symm a.val).val := by
        intro he
        have hIdent : name = n.symm a.val := Subtype.ext he
        have hka : k.val = a.val := hName.symm.trans ((congrArg n hIdent).trans (n.apply_symm_apply a.val))
        exact k.property (hka.symm ▸ a.property)
      let k' : K := ⟨name.val, hne⟩
      have hNot : k' ∉ R := by
        intro h
        obtain ⟨hf, he⟩ := (hRet k').mp h
        exact k.property (hName ▸ (show n name ∈ c.1 from he))
      have hCenterEq : center k' = p.2.2 k.val :=
        (hCenterFree k' name.property).trans (congrArg p.2.2 hName)
      rw [← hCenterEq]
      exact h k' hNot
  · rintro ⟨hF, hD, hOut⟩ k hk
    by_cases hf : k.val ∈ F
    · rw [hCenterF k hf]
      exact hF ⟨k.val, hf⟩
    · by_cases hd : k.val ∈ D
      · rw [hCenterD k hd hf]
        exact hD ⟨⟨k.val, hf⟩, hd⟩
      · rw [hCenterFree k hd]
        exact hOut ⟨n ⟨k.val, hd⟩, fun he ↦ hk ((hRet k).mpr ⟨hd, he⟩)⟩


open private subperiodCommonLabel_pairedFactor_eq from BoseEinstein.CanonicalSubperiodTerminalCommonUnary

variable (v : Interaction) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "initial" => canonicalRepresentativeFreeAnchors D τ
local notation "raw" => subperiodTerminalRetainedUnaryRaw v hr radius regularity clearance
  anchorCap visitorCap baseline fill

/-- The physical tested pair factor with exactly the observed fixed masks. -/
def canonicalSubperiodPairCellEndpointUnary {m : ℕ}
    (c : CanonicalSubperiodPairCellCode b j m) (e : CanonicalSubperiodPairCellFibre b j c) (a : c.1) :
    Pos → ℝ :=
  let ac := (Assignments).symm (π, initial)
  (canonicalSubperiodPairCellAllowed b j clearance c e).indicator
    (fun x ↦ (canonicalSubperiodPairedArmFactor b v hr ac.1.val ac.2.val F radius regularity clearance
      anchorCap visitorCap baseline fill e.1 root[initial, a.val] x).toReal)

local notation "cellUnary" => canonicalSubperiodPairCellEndpointUnary b j v hr radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 1500000 in
theorem canonicalSubperiodPairCellEndpointUnary_eq
    {m : ℕ} (hm : 0 < m) (c : CanonicalSubperiodPairCellCode b j m)
    (a : c.1) (p : Paired) (hc : canonicalSubperiodPairCellCode b j hm p = c) :
    raw tag[initial, a.val] bath[initial, a.val, p] named[initial, a.val] (torusMeshWidth b.side m) =
      cellUnary c (canonicalSubperiodPairCellRead b j c p) a := by
  let n := initial
  let ac := (Assignments).symm (π, n)
  let P := canonicalSubperiodPairInsertNames b F s τ ac.1 p
  exact congrArg₂ (fun (A : Set Pos) (f : Pos → ℝ) ↦ A.indicator f)
    (pairNamedBathFixedMask_eq b j clearance n hm c a p hc)
    (funext fun x ↦ (subperiodCommonLabel_pairedFactor_eq b F s ac.1.val ac.2.val v hr radius regularity
      clearance anchorCap visitorCap baseline fill root[n, a.val] (n.symm a.val).property P x).symm)

/-- The unary endpoint mass is read from the physical exterior before
choosing the mark or drawing the retained positions. -/
def canonicalSubperiodPairCellEndpointWeight {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) (a : c.1)
    (site : Child m) (denom : ℝ) (Q : Set Pos) (e : CanonicalSubperiodPairCellFibre b j c) : ℝ :=
  if torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b j e.1 a.val 0) = site then
    (∫ x in Q, deletionNormalizedDensity volume (cellUnary c e a) x) / denom
  else 0

local notation "cellWeight" => canonicalSubperiodPairCellEndpointWeight b j v hr radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 1600000 in
/-- The literal unary tilt in the canonical pairing law is the pullback
of the measured exterior weight on its native compact/cell stratum. -/
theorem canonicalSubperiodPairTerminalUnaryWeight_eq_cellEndpointWeight
    {m : ℕ} (hm : 0 < m) (c : CanonicalSubperiodPairCellCode b j m)
    (a : c.1) (p : Paired) (hc : canonicalSubperiodPairCellCode b j hm p = c)
    (site : Child m) (denom : ℝ) (Q : Set Pos) :
    canonicalSubperiodPairTerminalUnaryWeight b F s τ σ v hr radius regularity clearance anchorCap
      visitorCap baseline fill π initial a.val site (torusMeshWidth b.side m) denom Q p =
      ENNReal.ofReal (cellWeight hm c a site denom Q (canonicalSubperiodPairCellRead b j c p)) := by
  let E := canonicalSubperiodPairCellRead b j c p
  let A : Set (SubperiodRemainderFibre b tag[initial, a.val]) :=
    {y | named[initial, a.val] ∈ subperiodTerminalSiteRetention site tag[initial, a.val] y}
  have hAt : bath[initial, a.val, p] ∈ A ↔
      torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b j E.1 a.val 0) = site := by
    refine (mem_subperiodTerminalSiteRetention site tag[initial, a.val] bath[initial, a.val, p] named[initial, a.val]).trans ?_
    refine (canonicalSubperiodPairNamedAtSite_iff_physical b j initial a.val p hm site).trans ?_
    rw [hc, and_iff_left a.property]
    rfl
  unfold canonicalSubperiodPairTerminalUnaryWeight canonicalSubperiodPairCellEndpointWeight
  dsimp only
  change A.indicator _ _ = ENNReal.ofReal (if torusRouteHome b.side hm
    (canonicalSubperiodPhysicalPairAnchor b j E.1 a.val 0) = site then _ else 0)
  by_cases h : torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b j E.1 a.val 0) = site
  · rw [indicator_of_mem (hAt.mpr h), ite_eq_left h]
    unfold subperiodTerminalRetainedUnaryDensity
    rw [canonicalSubperiodPairCellEndpointUnary_eq b j v hr radius regularity clearance anchorCap
      visitorCap baseline fill hm c a p hc]
  · rw [indicator_of_notMem (fun hp ↦ h (hAt.mp hp)), ite_eq_right h, ENNReal.ofReal_zero]


set_option maxHeartbeats 1000000 in
private theorem measurableSet_pairCellAllowed_joint (clearance : ℝ) {m : ℕ}
    (c : CanonicalSubperiodPairCellCode b j m) :
    MeasurableSet {p : CanonicalSubperiodPairCellFibre b j c × Pos |
      p.2 ∈ canonicalSubperiodPairCellAllowed b j clearance c p.1} := by
  let E := CanonicalSubperiodPairCellFibre b j c
  have hAllowed : MeasurableSet {w : Pos × Pos | clearance < torusDistance b.side w.1 w.2} :=
    measurableSet_lt measurable_const (continuous_torusDistance b.side).measurable
  have hDist {f : E × Pos → Pos} (hf : Measurable f) :
      MeasurableSet {p : E × Pos | clearance < torusDistance b.side (f p) p.2} := by
    have hPair : Measurable (fun p : E × Pos ↦ (f p, p.2)) := hf.prodMk measurable_snd
    exact hPair hAllowed
  have hF (k : ↥F) : Measurable (fun p : E × Pos ↦ p.1.1.1.2 k) :=
    (measurable_pi_apply k).comp measurable_fst.fst.fst.snd
  have hR (k : Fixed) : Measurable (fun p : E × Pos ↦ p.1.2.1 k) :=
    (measurable_pi_apply k).comp measurable_fst.snd.fst
  have hO (k : {k : Anchor // k ∉ c.1}) : Measurable (fun p : E × Pos ↦ p.1.2.2 k) :=
    (measurable_pi_apply k).comp measurable_fst.snd.snd
  have he : {p : E × Pos | p.2 ∈ canonicalSubperiodPairCellAllowed b j clearance c p.1} =
      (⋂ k : ↥F, {p : E × Pos | clearance < torusDistance b.side (p.1.1.1.2 k) p.2}) ∩
      (⋂ k : Fixed, {p : E × Pos | clearance < torusDistance b.side (p.1.2.1 k) p.2}) ∩
      (⋂ k : {k : Anchor // k ∉ c.1}, {p : E × Pos | clearance < torusDistance b.side (p.1.2.2 k) p.2}) := by
    ext p
    simp [canonicalSubperiodPairCellAllowed, and_assoc]
  rw [he]
  exact ((MeasurableSet.iInter fun k ↦ hDist (hF k)).inter (MeasurableSet.iInter fun k ↦ hDist (hR k))).inter
    (MeasurableSet.iInter fun k ↦ hDist (hO k))

set_option maxHeartbeats 1200000 in
theorem measurable_canonicalSubperiodPairCellEndpointUnary {m : ℕ}
    (c : CanonicalSubperiodPairCellCode b j m) (a : c.1) :
    Measurable (fun p : CanonicalSubperiodPairCellFibre b j c × Pos ↦ cellUnary c p.1 a p.2) := by
  let ac := (Assignments).symm (π, initial)
  let i := root[initial, a.val]
  unfold canonicalSubperiodPairCellEndpointUnary canonicalSubperiodPairedArmFactor
  refine ((Finset.measurable_prod Finset.univ (fun d _ ↦ ?_)).ennreal_toReal).indicator
    (measurableSet_pairCellAllowed_joint b j clearance c)
  exact (measurable_canonicalSubperiodRecordedArmDensity b v hr ac.1.val ac.2.val Finset.univ F radius
    regularity clearance anchorCap visitorCap baseline fill ⟨(i.val, d), i.property⟩).comp
      (measurable_fst.fst.prodMk measurable_snd)

theorem measurable_canonicalSubperiodPairCellEndpointWeight {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) (a : c.1)
    (site : Child m) (denom : ℝ) (Q : Set Pos) :
    Measurable (cellWeight hm c a site denom Q) := by
  have h := measurable_canonicalSubperiodPairCellEndpointUnary b j v hr radius regularity clearance
    anchorCap visitorCap baseline fill c a
  have hNorm : Measurable (fun p : CanonicalSubperiodPairCellFibre b j c × Pos ↦
      deletionNormalizedDensity volume (cellUnary c p.1 a) p.2) :=
    h.div (h.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_fst)
  have hHome : Measurable (fun e : CanonicalSubperiodPairCellFibre b j c ↦
      torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b j e.1 a.val 0)) :=
    (measurable_torusRouteHome b.side hm).comp
      ((measurable_canonicalSubperiodPhysicalPairAnchor b j a.val 0).comp measurable_fst)
  exact ((hNorm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict Q)).measurable.div_const denom).ite
    (measurableSet_eq_fun hHome measurable_const) measurable_const

theorem canonicalSubperiodPairCellEndpointWeight_nonneg {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) (a : c.1)
    (site : Child m) {denom : ℝ} (hD : 0 ≤ denom) (Q : Set Pos) (e : CanonicalSubperiodPairCellFibre b j c) :
    0 ≤ cellWeight hm c a site denom Q e := by
  have hRaw (x : Pos) : 0 ≤ cellUnary c e a x := indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
  unfold canonicalSubperiodPairCellEndpointWeight
  split
  · exact div_nonneg (integral_nonneg fun x ↦ div_nonneg (hRaw x) (integral_nonneg hRaw)) hD
  · exact le_rfl

end
end BoseEinstein
