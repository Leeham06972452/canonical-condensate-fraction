import BoseEinstein.WarmTransportGlobalNamedDeletion

/-! Exact named deletion from the held Gibbs sections of the original closed law. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000

variable {b : Box} {T : Temperature} {k : ℕ}

local notation "X" => Torus b.side
local notation "B" => WarmTransportClosedBranch b
local notation "Rem" => WholePeriodCanonicalRemainder b T k
local notation "st[" a "]" => warmTransportClosedStitch b T k a
local notation "J[" a "]" => WarmTransportReservedSelection b T k a
local notation "t[" a "," i "]" => warmTransportReservedTag b T k a i
local notation "Name[" a "," i "]" => (st[a]).WarmTransportFreeRootCandidate (t[a,i]).frozen (t[a,i]).selection
local notation "n₀[" a "," i "]" => warmTransportReservedNamedRoot a i
local notation "N" => warmTransportReservedNamedRawEquiv (b := b) (T := T) (k := k)
local notation "C[" a "," i "]" => (st[a]).PhysicalFreezeBranchRecord (t[a,i]).frozen
local notation "I[" a "," i "]" => (st[a]).WarmTransportNonemptyRetainedIndex (t[a,i])
local notation "H[" a "," i "," j "]" => (st[a]).WarmTransportRefinedHeld (t[a,i]) (some j)
local notation "Pos[" j "]" => (Fin ((j).val.card - 1 + 1) → X)
local notation "E[" a "," i "," j "]" => (st[a]).warmTransportOrderedClosedRoute (t[a,i])
  ((st[a]).warmTransportRefinementOrder (t[a,i]) j) ((st[a]).warmTransportRefinementOrder_noRoot (t[a,i]) j)
local notation "S[" r "," sites "," a "," i "," j "]" =>
  (st[a]).warmTransportClosedRetainedStratum (t[a,i]) r sites j

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "P[" q "," a "," i "]" => warmTransportReservedPhysicalBranch b T k v r reg clearance cap visitors q a i
local notation "ν[" q "," sites "," a "," i "," j "]" => (st[a]).warmTransportHeldFibreMeasure
  (t[a,i]) r sites (P[q,a,i]) (some j)

/-- The conditional Gibbs kernel of a nonempty stratum of the actual
reserved physical section. -/
def warmTransportReservedHeldGibbsKernel {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {sites : Set X} (hSites : MeasurableSet sites) (a : B) (i : J[a]) (j : I[a,i]) :
    Kernel (H[a,i,j]) (Pos[j]) :=
  (exists_markov_warmTransportReservedHeldFibreMeasure b T k v r reg clearance cap visitors hq hq₁ hSites a i j).choose

local notation "κ[" hq "," hq₁ "," hSites "," a "," i "," j "]" =>
  warmTransportReservedHeldGibbsKernel v r reg clearance cap visitors hq hq₁ hSites a i j

instance isMarkovKernel_warmTransportReservedHeldGibbsKernel {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {sites : Set X} (hSites : MeasurableSet sites) (a : B) (i : J[a]) (j : I[a,i]) :
    IsMarkovKernel (κ[hq,hq₁,hSites,a,i,j]) :=
  (exists_markov_warmTransportReservedHeldFibreMeasure b T k v r reg clearance cap visitors hq hq₁ hSites a i j).choose_spec.1

/-- The same Gibbs kernel disintegrates the raw section against its raw
held marginal. The identity also includes zero-mass sections. -/
theorem map_warmTransportReservedPhysicalBranch_restrict_eq_heldGibbs {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {sites : Set X} (hSites : MeasurableSet sites) (a : B) (i : J[a]) (j : I[a,i]) :
    ((P[q,a,i]).restrict S[r,sites,a,i,j.val]).map E[a,i,j] =
      (ν[q,sites,a,i,j]) ⊗ₘ κ[hq,hq₁,hSites,a,i,j] := by
  let P := P[q,a,i]
  let m := P univ
  let Q := m⁻¹ • P
  let F := (st[a]).warmTransportHeldFibreMeasure (t[a,i]) r sites
  let e := E[a,i,j]
  let S := S[r,sites,a,i,j.val]
  let κ := κ[hq,hq₁,hSites,a,i,j]
  let _ : IsFiniteMeasure P := isFiniteMeasure_warmTransportReservedPhysicalBranch b T k v r reg clearance cap visitors hq hq₁ a i
  let _ : IsMarkovKernel κ := isMarkovKernel_warmTransportReservedHeldGibbsKernel v r reg clearance cap visitors hq hq₁ hSites a i j
  let _ : IsFiniteMeasure Q := ⟨by
    change (m⁻¹ • P) univ < ∞
    rw [Measure.smul_apply, smul_eq_mul]
    change m⁻¹ * m < ∞
    by_cases h0 : m = 0
    · simp [h0]
    · rw [ENNReal.inv_mul_cancel h0 (measure_ne_top P univ)]
      exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure (F Q (some j)) := by
    unfold F OpenArmWholePeriodStitch.warmTransportHeldFibreMeasure deletionRefinedFibreMeasure
    infer_instance
  have hNormalized : (Q.restrict S).map e = F Q (some j) ⊗ₘ κ :=
    (exists_markov_warmTransportReservedHeldFibreMeasure b T k v r reg clearance cap visitors hq hq₁ hSites a i j).choose_spec.2.2
  have hMass : m • Q = P := by
    by_cases h0 : m = 0
    · have hZero : P = 0 := Measure.measure_univ_eq_zero.mp h0
      rw [h0, zero_smul, hZero]
    · rw [show Q = m⁻¹ • P from rfl, smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top P univ), one_smul]
  have hScaled := congrArg (fun μ : Measure (H[a,i,j] × Pos[j]) ↦ m • μ) hNormalized
  change m • (Q.restrict S).map e = m • (F Q (some j) ⊗ₘ κ) at hScaled
  rw [← Measure.map_smul _ e.measurable.aemeasurable, ← Measure.restrict_smul, hMass] at hScaled
  have hFibre : m • F Q (some j) = F P (some j) := by
    unfold F OpenArmWholePeriodStitch.warmTransportHeldFibreMeasure deletionRefinedFibreMeasure
    rw [← Measure.map_smul _ ((st[a]).measurable_warmTransportHeldRefinementRead (t[a,i]) (some j)).aemeasurable,
      ← Measure.restrict_smul, hMass]
  rw [← Measure.compProd_smul_left, hFibre] at hScaled
  exact hScaled

/-- Original names other than the reserved mark on a physical section. -/
abbrev WarmTransportMovingNamedRoots (a : B) (i : J[a]) := {n : Name[a,i] // n ≠ n₀[a,i]}

local notation "Moving[" a "," i "]" => WarmTransportMovingNamedRoots a i

/-- The terminal hit is pulled back from the original named closed event to
the joint held and moving coordinates. -/
def warmTransportHeldNamedHit (r : ℝ) (home U : Set X) (a : B) (i : J[a]) (j : I[a,i])
    (n : Moving[a,i]) : Set (H[a,i,j] × Pos[j]) :=
  (E[a,i,j]).symm ⁻¹' (st[a]).warmTransportClosedTerminalEvent (t[a,i]).frozen r home U n.val.val

theorem measurableSet_warmTransportHeldNamedHit (r : ℝ) {home U : Set X}
    (hHome : MeasurableSet home) (hU : MeasurableSet U) (a : B) (i : J[a]) (j : I[a,i]) (n : Moving[a,i]) :
    MeasurableSet (warmTransportHeldNamedHit r home U a i j n) :=
  ((st[a]).measurableSet_warmTransportClosedTerminalEvent (t[a,i]).frozen r home U hHome hU n.val.val).preimage
    (E[a,i,j]).symm.measurable

/-- Reconstruct the actual closed record and erase a specified original
name into the common canonical remainder. -/
def warmTransportHeldNamedReadout (a : B) (i : J[a]) (j : I[a,i]) (n : Name[a,i]) :
    Kernel (H[a,i,j] × Pos[j]) Rem :=
  Kernel.deterministic (warmTransportNamedRawRead (N ⟨a, i, n⟩) ∘ (E[a,i,j]).symm)
    ((measurable_warmTransportNamedRawRead (N ⟨a, i, n⟩)).comp (E[a,i,j]).symm.measurable)

instance isMarkovKernel_warmTransportHeldNamedReadout (a : B) (i : J[a]) (j : I[a,i]) (n : Name[a,i]) :
    IsMarkovKernel (warmTransportHeldNamedReadout a i j n) := by
  unfold warmTransportHeldNamedReadout
  infer_instance

local notation "hit[" r "," home "," U "," a "," i "," j "]" => warmTransportHeldNamedHit r home U a i j
local notation "read[" a "," i "," j "]" => warmTransportHeldNamedReadout a i j

/-- Draw a moving original name using its Gibbs hit weight, draw the
coordinates conditioned on that hit, and erase that original name. -/
def warmTransportHeldNamedSampler (r : ℝ) {home U : Set X} (hHome : MeasurableSet home) (hU : MeasurableSet U)
    (a : B) (i : J[a]) (j : I[a,i]) (κ : Kernel (H[a,i,j]) (Pos[j])) [IsMarkovKernel κ] (d : ℝ) :
    Kernel (H[a,i,j]) Rem :=
  warmTransportHitEndpointSampler κ (hit[r,home,U,a,i,j])
    (measurableSet_warmTransportHeldNamedHit r hHome hU a i j)
    (fun n ↦ read[a,i,j] n.val)
    ((read[a,i,j] n₀[a,i]).comap (fun e ↦ (e, fun _ ↦ 0)) (measurable_id.prodMk measurable_const)) d

theorem isMarkovKernel_warmTransportHeldNamedSampler (r : ℝ) {home U : Set X}
    (hHome : MeasurableSet home) (hU : MeasurableSet U) (a : B) (i : J[a]) (j : I[a,i])
    (κ : Kernel (H[a,i,j]) (Pos[j])) [IsMarkovKernel κ] {d : ℝ} (hd : 0 ≤ d) :
    IsMarkovKernel (warmTransportHeldNamedSampler r hHome hU a i j κ d) := by
  have hMap : Measurable (fun e : H[a,i,j] ↦ (e, fun _ : Fin (j.val.card - 1 + 1) ↦ (0 : X))) :=
    measurable_id.prodMk measurable_const
  let _ := Kernel.IsMarkovKernel.comap (read[a,i,j] n₀[a,i]) hMap
  exact isMarkovKernel_warmTransportHitEndpointSampler κ (hit[r,home,U,a,i,j]) _ (fun n ↦ read[a,i,j] n.val) _ hd

local notation "A[" r "," home "," U "," a "," i "," n "]" =>
  (st[a]).warmTransportClosedTerminalEvent (t[a,i]).frozen r home U (n).val
local notation "rawRead[" a "," i "," n "]" => warmTransportNamedRawRead (N ⟨a, i, n⟩)

/-- The exact Gibbs mean of the moving terminal count is the weighting of
the held named sampler. -/
def warmTransportHeldNamedSamplerLaw (r : ℝ) {home U : Set X} (hHome : MeasurableSet home) (hU : MeasurableSet U)
    (a : B) (i : J[a]) (j : I[a,i]) (ν : Measure (H[a,i,j]))
    (κ : Kernel (H[a,i,j]) (Pos[j])) [IsMarkovKernel κ] (d : ℝ) : Measure Rem :=
  warmTransportHeldNamedSampler r hHome hU a i j κ d ∘ₘ ν.withDensity (fun e ↦ ENNReal.ofReal
    (deletionLabelWeight (warmTransportHitEndpointWeight κ (hit[r,home,U,a,i,j]) d) e))

set_option maxHeartbeats 3000000 in
/-- The conditional hit sampler on the held marginal returns the original
named deletions restricted to this actual retained stratum. -/
theorem warmTransportHeldNamedSamplerLaw_eq_stratum (r : ℝ) {home sites U : Set X}
    (hHome : MeasurableSet home) (hU : MeasurableSet U) (a : B) (i : J[a]) (j : I[a,i])
    (P : Measure (C[a,i])) (ν : Measure (H[a,i,j])) [IsFiniteMeasure ν]
    (κ : Kernel (H[a,i,j]) (Pos[j])) [IsMarkovKernel κ]
    (hSplit : (P.restrict S[r,sites,a,i,j.val]).map E[a,i,j] = ν ⊗ₘ κ) {d : ℝ} (hd : 0 < d) :
    warmTransportHeldNamedSamplerLaw r hHome hU a i j ν κ d =
      ∑ n : Moving[a,i], ENNReal.ofReal d⁻¹ •
        (((P.restrict S[r,sites,a,i,j.val]).restrict A[r,home,U,a,i,n.val]).map rawRead[a,i,n.val]) := by
  unfold warmTransportHeldNamedSamplerLaw warmTransportHeldNamedSampler
  rw [warmTransportHitEndpointSampler_bind κ _ ν _ _ _ hd, ← hSplit]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  let e := E[a,i,j]
  let f : C[a,i] → Rem := rawRead[a,i,n.val]
  let G := hit[r,home,U,a,i,j] n
  let C := A[r,home,U,a,i,n.val]
  let Q := P.restrict S[r,sites,a,i,j.val]
  have hf : Measurable f := measurable_warmTransportNamedRawRead (N ⟨a, i, n.val⟩)
  have hG : MeasurableSet G := measurableSet_warmTransportHeldNamedHit r hHome hU a i j n
  have hPre : e ⁻¹' G = C := by
    ext z
    change e.symm (e z) ∈ C ↔ z ∈ C
    rw [e.symm_apply_apply]
  change Kernel.deterministic (f ∘ e.symm) (hf.comp e.symm.measurable) ∘ₘ ((Q.map e).restrict G) = _
  rw [Measure.restrict_map e.measurable hG, hPre, Measure.deterministic_comp_eq_map,
    Measure.map_map (hf.comp e.symm.measurable) e.measurable]
  change ((Q.restrict C).map ((f ∘ e.symm) ∘ e)) = (Q.restrict C).map f
  congr 1
  funext z
  exact congrArg f (e.symm_apply_apply z)

private theorem warmTransportMovingNamed_mem_retained (r : ℝ) {home sites U : Set X}
    (hSubset : home ⊆ sites) (a : B) (i : J[a]) (n : Moving[a,i]) (z : C[a,i])
    (hz : z ∈ A[r,home,U,a,i,n.val]) : n.val.val.val ∈ (st[a]).warmTransportRetainedMovingSet
      (t[a,i]) r sites z.1.1 := by
  have hRoot : n.val.val.val ≠ (t[a,i]).root := by
    intro he
    exact n.property (Subtype.ext (Subtype.ext he))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, n.val.val.property, hRoot, n.val.property, hSubset hz.2.1, hz.2.2⟩

set_option maxHeartbeats 3200000 in
private theorem warmTransportMovingNamedDeletion_eq_sum_strata (q : ℝ) {home sites U : Set X}
    (hHome : MeasurableSet home) (hSites : MeasurableSet sites) (hU : MeasurableSet U)
    (hSubset : home ⊆ sites) (a : B) (i : J[a]) (n : Moving[a,i]) :
    warmTransportReservedNamedDeletion v r reg clearance cap visitors q home U a i n.val =
      ∑ j : I[a,i], (((P[q,a,i]).restrict S[r,sites,a,i,j.val]).restrict A[r,home,U,a,i,n.val]).map rawRead[a,i,n.val] := by
  let s := st[a]
  let t := t[a,i]
  let P := P[q,a,i]
  let A := A[r,home,U,a,i,n.val]
  let f : C[a,i] → Rem := rawRead[a,i,n.val]
  let cell (j : Option I[a,i]) := {z : C[a,i] | s.warmTransportHeldRefinementCell t r sites z = j}
  have hA : MeasurableSet A := s.measurableSet_warmTransportClosedTerminalEvent t.frozen r home U hHome hU n.val.val
  have hC (j : Option I[a,i]) : MeasurableSet (cell j) := s.measurableSet_warmTransportHeldRefinementCell t r hSites j
  have hDisjoint : Pairwise (fun j j' ↦ Disjoint (cell j) (cell j')) := fun _ _ h ↦
    Set.disjoint_left.mpr fun _ hz hz' ↦ h (hz.symm.trans hz')
  have hCover : (⋃ j, cell j) = univ := by
    ext z
    exact iff_of_true (mem_iUnion.mpr ⟨_, rfl⟩) (mem_univ z)
  have hEmpty : cell none ∩ A = ∅ := by
    rw [show cell none = S[r,sites,a,i,∅] from s.warmTransportHeldRefinementCell_eq_none t r sites]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hCell, hHit⟩
    have hMem := warmTransportMovingNamed_mem_retained r hSubset a i n z hHit
    change s.warmTransportRetainedMovingSet t r sites z.1.1 = ∅ at hCell
    rw [hCell] at hMem
    exact Finset.notMem_empty _ hMem
  have hSum : P.restrict A = ∑ j : Option I[a,i], (P.restrict A).restrict (cell j) := by
    rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hDisjoint hC, hCover, Measure.restrict_univ]
  have hf : Measurable f := measurable_warmTransportNamedRawRead (N ⟨a, i, n.val⟩)
  change (P.restrict A).map f = ∑ j : I[a,i], ((P.restrict S[r,sites,a,i,j.val]).restrict A).map f
  rw [hSum, ← Measure.sum_fintype, Measure.map_sum hf.aemeasurable, Measure.sum_fintype, Fintype.sum_option]
  rw [Measure.restrict_restrict (hC none), hEmpty, Measure.restrict_empty, Measure.map_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Measure.restrict_restrict (hC (some j)), Measure.restrict_restrict hA,
    show cell (some j) = S[r,sites,a,i,j.val] from s.warmTransportHeldRefinementCell_eq_some t r sites j,
    inter_comm]

/-- The weighted sum of the Gibbs endpoint samplers uses the actual raw
held marginals and the scalar from the original terminal law. -/
def warmTransportGlobalHeldNamedDeletion (α ρ : ℝ) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites) (hU : MeasurableSet U) :
    Measure Rem :=
  ((ENNReal.ofReal ρ)⁻¹ * ((volume : Measure X) U)⁻¹ * wholePeriodCanonicalNormalization b v T) •
    ∑ a : B, wholePeriodCanonicalMarkWeight b α a.2.2 • ∑ i : J[a], ∑ j : I[a,i],
      warmTransportHeldNamedSamplerLaw r hHome hU a i j (ν[q,sites,a,i,j]) (κ[hq,hq₁,hSites,a,i,j]) 1

set_option maxHeartbeats 3200000 in
/-- The moving part of the original law is exactly the Gibbs sampler law
on all the nonempty retained strata of the actual reserved sections. -/
theorem warmTransportGlobalMovingNamedDeletion_eq_heldNamedDeletion (α ρ : ℝ) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites) (hU : MeasurableSet U)
    (hSubset : home ⊆ sites) :
    warmTransportGlobalMovingNamedDeletion (T := T) (k := k) v r reg clearance cap visitors α q ρ home U =
      warmTransportGlobalHeldNamedDeletion (T := T) (k := k) v r reg clearance cap visitors α ρ hq hq₁ hHome hSites hU := by
  unfold warmTransportGlobalMovingNamedDeletion warmTransportGlobalHeldNamedDeletion
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hStratum (j : I[a,i]) :
      warmTransportHeldNamedSamplerLaw r hHome hU a i j (ν[q,sites,a,i,j]) (κ[hq,hq₁,hSites,a,i,j]) 1 =
        ∑ n : Moving[a,i], (((P[q,a,i]).restrict S[r,sites,a,i,j.val]).restrict A[r,home,U,a,i,n.val]).map rawRead[a,i,n.val] := by
    let _ := isFiniteMeasure_warmTransportReservedPhysicalBranch b T k v r reg clearance cap visitors hq hq₁ a i
    let _ : IsFiniteMeasure (ν[q,sites,a,i,j]) := by
      unfold OpenArmWholePeriodStitch.warmTransportHeldFibreMeasure deletionRefinedFibreMeasure
      infer_instance
    simpa only [inv_one, ENNReal.ofReal_one, one_smul] using
      warmTransportHeldNamedSamplerLaw_eq_stratum r hHome hU a i j (P[q,a,i]) (ν[q,sites,a,i,j])
        (κ[hq,hq₁,hSites,a,i,j]) (map_warmTransportReservedPhysicalBranch_restrict_eq_heldGibbs
          v r reg clearance cap visitors hq hq₁ hSites a i j) (d := 1) zero_lt_one
  simp_rw [hStratum]
  rw [Finset.sum_comm, ← Finset.filter_ne', ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  exact Finset.sum_congr rfl fun n _ ↦
    warmTransportMovingNamedDeletion_eq_sum_strata v r reg clearance cap visitors q hHome hSites hU hSubset a i n

/-- The original terminal law at either measurable endpoint is the exact
held Gibbs sampler law plus its one-reserved-name contribution. -/
theorem warmTransportTerminalDeletionLaw_eq_heldNamed_add_reserved (α ρ : ℝ) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {home sites U : Set X} (hHome : MeasurableSet home) (hSites : MeasurableSet sites) (hU : MeasurableSet U)
    (hSubset : home ⊆ sites) :
    warmTransportTerminalDeletionLaw b T k v r reg clearance cap visitors α q home U ρ =
      warmTransportGlobalHeldNamedDeletion (T := T) (k := k) v r reg clearance cap visitors α ρ hq hq₁ hHome hSites hU +
      warmTransportGlobalReservedNamedDeletion v r reg clearance cap visitors α q ρ home U := by
  rw [warmTransportTerminalDeletionLaw_eq_moving_add_reserved v r reg clearance cap visitors α q ρ hHome hU,
    warmTransportGlobalMovingNamedDeletion_eq_heldNamedDeletion v r reg clearance cap visitors α ρ hq hq₁ hHome hSites hU hSubset]

end
end BoseEinstein
