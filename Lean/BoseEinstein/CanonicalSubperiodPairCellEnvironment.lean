import BoseEinstein.CanonicalSubperiodPairEnvironment
import BoseEinstein.DeletionTransportSubperiodRouteEnvironmentLaw

/-! # Compact pairs and exterior positions on the terminal mesh -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable (b : Box) (j : CanonicalSubperiodPairStratum b)

local notation "F" => Subtype.val (Sigma.fst (Sigma.fst j))
local notation "s" => Sigma.snd (Sigma.fst j)
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "τ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd j))
local notation "π" => Sigma.snd (Sigma.snd (Sigma.snd j))
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "Pos" => Torus b.side
local notation "Paired" => CanonicalSubperiodPairFibre b j

/-- Free pairs are indexed by their original incoming anchors. -/
abbrev CanonicalSubperiodPairAnchor := CanonicalAvailableAnchors D τ

local notation "Anchor" => CanonicalSubperiodPairAnchor b j

/-- The compact pairs and the home cells of the remaining free positions. -/
abbrev CanonicalSubperiodPairCellCode (m : ℕ) :=
  Σ R : Finset Anchor, {a : Anchor // a ∉ R} → Child m

/-- The two physical anchors read from the frozen record and the pairing. -/
def canonicalSubperiodPhysicalPairAnchor (e : Obs) (a : Anchor) (d : Fin 2) : Pos :=
  (subperiodHalfAt e.1.1.2 d).1 (if d = 0 then a.val else (π a).val)

theorem measurable_canonicalSubperiodPhysicalPairAnchor (a : Anchor) (d : Fin 2) :
    Measurable (fun e : Obs ↦ canonicalSubperiodPhysicalPairAnchor b j e a d) :=
  (measurable_pi_apply _).comp ((measurable_subperiodHalfAt d).fst.comp measurable_fst.fst.snd)

/-- Compactness is determined by the physical anchors. -/
def canonicalSubperiodPhysicalCompactPairs (width : ℝ) (e : Obs) : Finset Anchor :=
  Finset.univ.filter fun a ↦ torusDistance b.side (canonicalSubperiodPhysicalPairAnchor b j e a 0)
    (canonicalSubperiodPhysicalPairAnchor b j e a 1) ≤ width

set_option maxHeartbeats 800000 in
theorem measurableSet_mem_canonicalSubperiodPhysicalCompactPairs (width : ℝ) (a : Anchor) :
    MeasurableSet {e : Obs | a ∈ canonicalSubperiodPhysicalCompactPairs b j width e} := by
  let f (e : Obs) := (canonicalSubperiodPhysicalPairAnchor b j e a 0,
    canonicalSubperiodPhysicalPairAnchor b j e a 1)
  let g (p : Pos × Pos) := torusDistance b.side p.1 p.2
  have hf : Measurable f := (measurable_canonicalSubperiodPhysicalPairAnchor b j a 0).prodMk
    (measurable_canonicalSubperiodPhysicalPairAnchor b j a 1)
  have hg : Measurable g := (continuous_torusDistance b.side).measurable
  have he : {e : Obs | a ∈ canonicalSubperiodPhysicalCompactPairs b j width e} =
      {e : Obs | g (f e) ≤ width} := by
    ext e
    change a ∈ Finset.univ.filter (fun z : Anchor ↦ torusDistance b.side
      (canonicalSubperiodPhysicalPairAnchor b j e z 0) (canonicalSubperiodPhysicalPairAnchor b j e z 1) ≤
        width) ↔ g (f e) ≤ width
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ a)]
  rw [he]
  exact measurableSet_le (hg.comp hf) measurable_const

/-- The compact-pair indicator and the cell of each exposed free position. -/
def canonicalSubperiodPairCellCode {m : ℕ} (hm : 0 < m) (p : Paired) :
    CanonicalSubperiodPairCellCode b j m :=
  ⟨canonicalSubperiodPhysicalCompactPairs b j (torusMeshWidth b.side m) p.1,
    fun a ↦ torusRouteHome b.side hm (p.2.2 a.val)⟩

set_option maxHeartbeats 900000 in
theorem measurableSet_canonicalSubperiodPairCellCode_eq {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) :
    MeasurableSet {p : Paired | canonicalSubperiodPairCellCode b j hm p = c} := by
  classical
  let R (p : Paired) := canonicalSubperiodPhysicalCompactPairs b j (torusMeshWidth b.side m) p.1
  let S : Set Paired := ⋂ a : Anchor, {p | a ∈ R p ↔ a ∈ c.1}
  let C : Set Paired := ⋂ a : {a : Anchor // a ∉ c.1},
    {p | torusRouteHome b.side hm (p.2.2 a.val) = c.2 a}
  have hS : MeasurableSet S := by
    apply MeasurableSet.iInter
    intro a
    have h : MeasurableSet {p : Paired | a ∈ R p} :=
      measurable_fst (measurableSet_mem_canonicalSubperiodPhysicalCompactPairs b j (torusMeshWidth b.side m) a)
    by_cases ha : a ∈ c.1
    · simpa only [ha, iff_true] using h
    · have hc : MeasurableSet {p : Paired | a ∉ R p} := h.compl
      simpa only [ha, iff_false] using hc
  have hC : MeasurableSet C := by
    apply MeasurableSet.iInter
    intro a
    exact measurableSet_eq_fun ((measurable_torusRouteHome b.side hm).comp
      ((measurable_pi_apply a.val).comp measurable_snd.snd)) measurable_const
  have he : {p : Paired | canonicalSubperiodPairCellCode b j hm p = c} = S ∩ C := by
    ext p
    obtain ⟨K, code⟩ := c
    change (⟨R p, fun a ↦ torusRouteHome b.side hm (p.2.2 a.val)⟩ : CanonicalSubperiodPairCellCode b j m) =
      ⟨K, code⟩ ↔ p ∈ S ∩ C
    constructor
    · intro h
      have hR : R p = K := congrArg Sigma.fst h
      subst K
      have hCode := (Sigma.mk.inj_iff.mp h).2.eq
      exact ⟨mem_iInter.mpr fun _ ↦ Iff.rfl,
        mem_iInter.mpr fun a ↦ congrFun hCode a⟩
    · rintro ⟨hS', hC'⟩
      have hR : R p = K := Finset.ext fun a ↦ mem_iInter.mp hS' a
      subst K
      exact congrArg (Sigma.mk (R p)) (funext fun a ↦ mem_iInter.mp hC' a)
  exact he.symm ▸ hS.inter hC

/-- The recorded exterior includes the positions outside the compact set. -/
abbrev CanonicalSubperiodPairCellFibre {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m) :=
  Obs × ((CanonicalSubperiodRecordedLiveMark b F s → Pos) × ({a : Anchor // a ∉ c.1} → Pos))

/-- Drop exactly the compact free positions. -/
def canonicalSubperiodPairCellRead {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m) (p : Paired) :
    CanonicalSubperiodPairCellFibre b j c :=
  (p.1, p.2.1, fun a ↦ p.2.2 a.val)

theorem measurable_canonicalSubperiodPairCellRead {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m) :
    Measurable (canonicalSubperiodPairCellRead b j c) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk
    (Measurable.of_eval fun a ↦ (measurable_pi_apply a.val).comp measurable_snd.snd))

variable (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

/-- The normalized exterior law at the two terminal sites uses this same
physical pairing, compact set, and cell partition. -/
def canonicalSubperiodTerminalCellEnvironment (T : Temperature) (q : ℝ) {m : ℕ} (hm : 0 < m) :
    Measure (Σ k : Σ j, CanonicalSubperiodPairCellCode b j m, CanonicalSubperiodPairCellFibre b k.1 k.2) :=
  canonicalSubperiodPairMeasuredEnvironment b v l hr radius regularity clearance anchorCap visitorCap
    baseline fill T q (fun j ↦ canonicalSubperiodPairCellCode b j hm)
    (fun k ↦ canonicalSubperiodPairCellRead b k.1 k.2)

set_option maxHeartbeats 1000000 in
theorem isProbabilityMeasure_canonicalSubperiodTerminalCellEnvironment
    (T : Temperature) (hl : 0 < l) (hElapsed : l + r = T.val⁻¹ / 2)
    (hZ : 0 < interactionPartitionFunction b v T) (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hSplit : ∀ (left right : Equiv.Perm (Fin b.particles)) (frozen : Finset (Fin b.particles))
      (root : Fin b.particles) (hRoot : root ∉ frozen) (x : Pos),
      SubperiodSplitDeficitBoundAE b root v l hr left right frozen hRoot radius regularity clearance
        anchorCap visitorCap baseline fill ε x x)
    {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (canonicalSubperiodTerminalCellEnvironment b v l hr radius regularity clearance
      anchorCap visitorCap baseline fill T q hm) :=
  isProbabilityMeasure_canonicalSubperiodPairMeasuredEnvironment b v l hr radius regularity clearance
    anchorCap visitorCap baseline fill T hl hElapsed hZ hRange hRad hε hq hq₁ hScale hqSmall hSplit
    (fun j ↦ canonicalSubperiodPairCellCode b j hm) (fun k ↦ canonicalSubperiodPairCellRead b k.1 k.2)
    (fun j ↦ measurableSet_canonicalSubperiodPairCellCode_eq b j hm)
    (fun k ↦ measurable_canonicalSubperiodPairCellRead b k.1 k.2)

end
end BoseEinstein
