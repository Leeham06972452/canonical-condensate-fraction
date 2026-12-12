import BoseEinstein.WarmTransportCrossedHeldSource
import BoseEinstein.WarmTransportHeldPhysicalRoute
import BoseEinstein.WarmTransportSigmaRouteVariation

/-! The normalized crossed held source, including the inactive rejection mass. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private warmTransportCrossedRetainedAnchors_eq_stratum warmTransportCrossedRetainedAnchors_no_reserve
  from BoseEinstein.WarmTransportCrossedHeldNamedAssembly

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000

namespace WholePeriodCanonicalRawBranch

variable {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k)
  (cross : CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1 ≃
    CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.2.1)
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "In" => CanonicalAvailableAnchors p.recorded p.1
local notation "Index" => WholePeriodCanonicalRawBranch.WarmTransportCrossedHeldIndex p
local notation "base" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative p cross
local notation "a" => (base).1
local notation "c" => (base).2
local notation "st" => WholePeriodCanonicalRawBranch.crossedStitch p a c
local notation "reserve" => WholePeriodCanonicalRawBranch.warmTransportCrossedReservedAnchor p
local notation "t" => WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag p a c reserve
local notation "active" => WholePeriodCanonicalRawBranch.warmTransportCrossedFreeMark p a c
local notation "C" => (st).PhysicalFreezeBranchRecord (t).frozen
local notation "ord[" j "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedHeldOrder p j
local notation "mark[" j "]" => (ord[j]).trans active
local notation "hRoot[" j "]" => p.warmTransportCrossedAuxiliaryTag_notMem a c ord[j] reserve
  (p.warmTransportCrossedHeldOrder_noReserve j)
local notation "E[" j "]" => (st).warmTransportOrderedClosedRoute t mark[j] hRoot[j]
local notation "P[" q "]" => wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p a c q
local notation "ν[" q "," sites "," j "]" =>
  WholePeriodCanonicalRawBranch.warmTransportCrossedHeldFibreMeasure p cross v r reg clearance cap visitors q sites j
local notation "ret[" sites "," z "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedRetainedAnchors p cross r sites z

/-- Crossed closed records whose physical moving support is empty. -/
def warmTransportCrossedHeldEmpty (sites : Set X) : Set C := {z | ret[sites,z] = ∅}

/-- The raw mass of the nonempty held fibres together with the empty
retained stratum is the full selected crossed source mass. -/
theorem warmTransportCrossedHeldFibreMeasure_sum_univ (q : ℝ) {sites : Set X} (hSites : MeasurableSet sites) :
    P[q] univ = P[q] (p.warmTransportCrossedHeldEmpty cross r sites) + ∑ j : Index, ν[q,sites,j] univ := by
  let P : Measure C := P[q]
  let J : Option Index → Finset In := fun j ↦ j.elim ∅ Subtype.val
  let cell (j : Option Index) : Set C := {z | ret[sites,z] = J j}
  have hJ : Function.Injective J := by
    intro u w h
    rcases u with _ | u <;> rcases w with _ | w
    · rfl
    · exact False.elim (w.property.1.ne_empty h.symm)
    · exact False.elim (u.property.1.ne_empty h)
    · exact congrArg some (Subtype.ext h)
  have hDisj : Pairwise (fun j j' ↦ Disjoint (cell j) (cell j')) := by
    intro j j' hne
    exact Set.disjoint_left.mpr fun _ hz hz' ↦ hne (hJ (hz.symm.trans hz'))
  have hC (j : Option Index) : MeasurableSet (cell j) := by
    change MeasurableSet {z : C | ret[sites,z] = J j}
    erw [warmTransportCrossedRetainedAnchors_eq_stratum p cross r sites (J j)]
    exact (st).measurableSet_warmTransportClosedRetainedStratum t r hSites _
  have hCover : (⋃ j, cell j) = univ := by
    ext z
    refine iff_of_true ?_ (mem_univ z)
    by_cases h : (ret[sites,z]).Nonempty
    · exact mem_iUnion.mpr ⟨some ⟨ret[sites,z], h, warmTransportCrossedRetainedAnchors_no_reserve p cross r sites z⟩, rfl⟩
    · exact mem_iUnion.mpr ⟨none, Finset.not_nonempty_iff_eq_empty.mp h⟩
  have hMeasure : P univ = P (cell none) + ∑ j : Index, P (cell (some j)) := by
    calc
      _ = P (⋃ j, cell j) := by rw [hCover]
      _ = _ := by rw [measure_iUnion hDisj hC, tsum_fintype, Fintype.sum_option]
  change P univ = P (cell none) + ∑ j : Index, ν[q,sites,j] univ
  rw [hMeasure]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change P (cell (some j)) = (((P.restrict
    ((st).warmTransportClosedRetainedStratum t r sites (j.val.map active))).map E[j]).map Prod.fst) univ
  erw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
    Measure.map_apply (E[j]).measurable MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  exact congrArg P (warmTransportCrossedRetainedAnchors_eq_stratum p cross r sites j.val)

end WholePeriodCanonicalRawBranch

section Global

variable {b : Box} {T : Temperature} {k : ℕ} (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "B" => WarmTransportClosedBranch b
local notation "Tag" => WholePeriodCanonicalRecordTag b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "In[" i "]" => CanonicalAvailableAnchors (rep i).recorded (rep i).1
local notation "Out[" i "]" => CanonicalAvailableAnchors (rep i).recorded (rep i).2.1
local notation "Cross[" i "]" => In[i] ≃ Out[i]
local notation "Names[" i "]" => {n : CanonicalFreeMarks (rep i).recorded ≃ In[i] //
  n (rep i).warmTransportOriginalFreeRoot = (rep i).warmTransportCrossedReservedAnchor}
local notation "base[" i "," c "]" => (rep i).warmTransportCrossedOrbitRepresentative c
local notation "st[" i "," c "]" => (rep i).crossedStitch (base[i,c]).1 (base[i,c]).2
local notation "active[" i "," c "]" => (rep i).warmTransportCrossedFreeMark (base[i,c]).1 (base[i,c]).2
local notation "reserve[" i "]" => (rep i).warmTransportCrossedReservedAnchor
local notation "t[" i "," c "]" => (rep i).warmTransportCrossedAuxiliaryTag (base[i,c]).1 (base[i,c]).2 reserve[i]
local notation "ord[" i "," j "]" => (rep i).warmTransportCrossedHeldOrder j
local notation "mark[" i "," c "," j "]" => (ord[i,j]).trans active[i,c]
local notation "hRoot[" i "," c "," j "]" => (rep i).warmTransportCrossedAuxiliaryTag_notMem (base[i,c]).1 (base[i,c]).2
  ord[i,j] reserve[i] ((rep i).warmTransportCrossedHeldOrder_noReserve j)
local notation "J[" a "]" => WarmTransportReservedSelection b T k a
local notation "R[" q "," a "," i "]" => warmTransportReservedPhysicalBranch b T k v r reg clearance cap visitors q a i
local notation "P[" q "," i "," c "]" =>
  wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors (rep i) (base[i,c]).1 (base[i,c]).2 q
local notation "ν[" q "," sites "," i "," c "," j "]" =>
  (rep i).warmTransportCrossedHeldFibreMeasure c v r reg clearance cap visitors q sites j
local notation "w[" α "," m "]" => wholePeriodCanonicalNormalization b v T *
  ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ α) m)

/-- The canonical probability weight of a rooted tag on its physical
crossing, including the number of original names compatible with reserve. -/
def warmTransportCrossedHeldWeight (α : ℝ) (i : Tag) : ℝ≥0∞ :=
  w[α,(rep i).2.2.1] * (rep i).warmTransportCrossedTerminalNameCount reserve[i]

local notation "W[" α "," i "]" => warmTransportCrossedHeldWeight v α i

/-- The weight summed over the full crossed closed sections is exactly
the canonical weight of the original reserved sections. -/
theorem warmTransportCrossedReservedSource_weighted_univ (α q : ℝ) :
    (∑ i : Tag, ∑ c : Cross[i], W[α,i] * P[q,i,c] univ) =
      ∑ a : B, w[α,a.2.2] * ∑ i : J[a], R[q,a,i] univ := by
  let f (z : WarmTransportOriginalReservedSourceIndex b T k) := w[α,z.1.2.2] * R[q,z.1,z.2] univ
  let e := warmTransportCrossedReservedSourceEquiv (b := b) (T := T) (k := k)
  have hEq (z : WarmTransportCrossedReservedSourceIndex b T k) :
      f (e z) = w[α,(rep z.1).2.2.1] * P[q,z.1,z.2.1] univ := by
    unfold f
    rw [← warmTransportCrossedReservedSource_univ v r reg clearance cap visitors q z]
    rw [warmTransportCrossedReservedSourceEquiv_mark z]
  calc
    _ = ∑ z : WarmTransportCrossedReservedSourceIndex b T k, f (e z) := by
      simp only [hEq, Fintype.sum_sigma, Fintype.sum_prod_type]
      refine Finset.sum_congr (by ext i; simp only [Finset.mem_univ]) fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      change _ = ∑ _ : Names[i], w[α,(rep i).2.2.1] * P[q,i,c] univ
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      unfold warmTransportCrossedHeldWeight WholePeriodCanonicalRawBranch.warmTransportCrossedTerminalNameCount
      rw [mul_assoc, mul_left_comm]
    _ = ∑ z : WarmTransportOriginalReservedSourceIndex b T k, f z := e.sum_comp f
    _ = _ := by rw [Fintype.sum_sigma]; unfold f; simp only [Finset.mul_sum]

/-- The active global strata are indexed by the rooted tag, physical
crossing and nonempty retained support. -/
abbrev WarmTransportCrossedHeldActiveIndex (b : Box) (T : Temperature) (k : ℕ) :=
  Σ i : WholePeriodCanonicalRecordTag b T k,
    let p := wholePeriodCanonicalRecordRepresentative b T k i
    Σ _c : (CanonicalAvailableAnchors p.recorded p.1 ≃ CanonicalAvailableAnchors p.recorded p.2.1),
      p.WarmTransportCrossedHeldIndex

local notation "Active" => WarmTransportCrossedHeldActiveIndex b T k

abbrev WarmTransportCrossedHeldActiveFibre (z : Active) :=
  (st[z.1,z.2.1]).WarmTransportOrderedHeld t[z.1,z.2.1] mark[z.1,z.2.1,z.2.2] hRoot[z.1,z.2.1,z.2.2]

local notation "H[" z "]" => WarmTransportCrossedHeldActiveFibre z

/-- The probability mass carried by all active crossed held strata. -/
def warmTransportCrossedHeldActiveMass (α q : ℝ) (sites : Set X) : ℝ≥0∞ :=
  ∑ z : Active, W[α,z.1] * ν[q,sites,z.1,z.2.1,z.2.2] univ

local notation "mass[" α "," q "," sites "]" =>
  warmTransportCrossedHeldActiveMass (T := T) (k := k) v r reg clearance cap visitors α q sites

private theorem warmTransportCrossedHeldActiveMass_eq_sum (α q : ℝ) (sites : Set X) :
    mass[α,q,sites] = ∑ i : Tag, ∑ c : Cross[i], ∑ j : (rep i).WarmTransportCrossedHeldIndex,
      W[α,i] * ν[q,sites,i,c,j] univ := by
  unfold warmTransportCrossedHeldActiveMass
  simp only [Fintype.sum_sigma]
  exact Finset.sum_congr (by ext i; simp only [Finset.mem_univ]) (fun _ _ ↦ rfl)

theorem warmTransportCrossedHeldActiveMass_le_one (α q : ℝ) {sites : Set X} (hSites : MeasurableSet sites)
    (hProb : IsProbabilityMeasure (warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q)) :
    mass[α,q,sites] ≤ 1 := by
  have hOriginal := sum_warmTransportReservedPhysicalBranch_lintegral_le b T k v r reg clearance cap visitors α q
    (g := fun _ ↦ 1) measurable_const
  have hProb' := (Measure.isProbabilityMeasure_map_iff (measurable_warmTransportReserveEnvironment b T k).aemeasurable).2 hProb
  rw [map_warmTransportReserveEnvironment] at hProb'
  simp only [lintegral_one, hProb'.measure_univ] at hOriginal
  refine le_trans ?_ ((warmTransportCrossedReservedSource_weighted_univ v r reg clearance cap visitors α q).trans_le hOriginal)
  rw [warmTransportCrossedHeldActiveMass_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
  rw [← Finset.mul_sum, (rep i).warmTransportCrossedHeldFibreMeasure_sum_univ c v r reg clearance cap visitors q hSites]
  let m := ∑ j : (rep i).WarmTransportCrossedHeldIndex, ν[q,sites,i,c,j] univ
  exact mul_le_mul' (le_rfl : W[α,i] ≤ W[α,i]) (le_add_left (le_rfl : m ≤ m))

/-- The source index keeps a single rejected coordinate for all records
with no active held stratum. -/
abbrev WarmTransportCrossedHeldSourceIndex (b : Box) (T : Temperature) (k : ℕ) :=
  Unit ⊕ WarmTransportCrossedHeldActiveIndex b T k

local notation "Index" => WarmTransportCrossedHeldSourceIndex b T k

abbrev WarmTransportCrossedHeldSourceFibre : Index → Type
  | .inl _ => Unit
  | .inr z => H[z]

local notation "Fibre" => WarmTransportCrossedHeldSourceFibre (b := b) (T := T) (k := k)

instance instMeasurableSpaceWarmTransportCrossedHeldSourceFibre (z : Index) : MeasurableSpace (Fibre z) :=
  match z with
  | .inl _ => ⊤
  | .inr z => inferInstanceAs (MeasurableSpace (H[z]))

abbrev WarmTransportCrossedHeldSource (b : Box) (T : Temperature) (k : ℕ) :=
  Σ z : WarmTransportCrossedHeldSourceIndex b T k, WarmTransportCrossedHeldSourceFibre z

def warmTransportCrossedHeldSourceWeight (α q : ℝ) (sites : Set X) : Index → ℝ≥0∞
  | .inl _ => 1 - mass[α,q,sites]
  | .inr z => W[α,z.1]

def warmTransportCrossedHeldSourceFibreMeasure (q : ℝ) (sites : Set X) : ∀ z : Index, Measure (Fibre z)
  | .inl _ => Measure.dirac ()
  | .inr z => ν[q,sites,z.1,z.2.1,z.2.2]

/-- The original crossed held sampling weights together with the mass
of the rejected complement. -/
def warmTransportCrossedHeldSourceMeasure (α q : ℝ) (sites : Set X) : Measure (WarmTransportCrossedHeldSource b T k) :=
  deletionSigmaEnvironment (warmTransportCrossedHeldSourceWeight v r reg clearance cap visitors α q sites)
    (warmTransportCrossedHeldSourceFibreMeasure v r reg clearance cap visitors q sites)

theorem isProbabilityMeasure_warmTransportCrossedHeldSourceMeasure (α q : ℝ) {sites : Set X}
    (hSites : MeasurableSet sites)
    (hProb : IsProbabilityMeasure (warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q)) :
    IsProbabilityMeasure (warmTransportCrossedHeldSourceMeasure (T := T) (k := k) v r reg clearance cap visitors α q sites) := by
  refine ⟨?_⟩
  rw [warmTransportCrossedHeldSourceMeasure, deletionSigmaEnvironment_univ, Fintype.sum_sum_type]
  change (∑ _u : Unit, (1 - mass[α,q,sites]) * (Measure.dirac () : Measure Unit) univ) + mass[α,q,sites] = 1
  simp only [Fintype.sum_unique, Measure.dirac_apply_of_mem (mem_univ _), mul_one]
  exact tsub_add_cancel_of_le (warmTransportCrossedHeldActiveMass_le_one v r reg clearance cap visitors α q hSites hProb)

local notation "Sec[" q "," a "," i "]" => warmTransportReservedSectionMeasure b T k v r reg clearance cap visitors q a i

set_option maxHeartbeats 3400000 in
/-- The rejected coordinate has precisely the original no-free-root mass
plus the empty retained part of the original reserved sections. -/
theorem warmTransportCrossedHeldSourceWeight_rejected_eq (α q : ℝ) {sites : Set X}
    (hSites : MeasurableSet sites)
    (hProb : IsProbabilityMeasure (warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q)) :
    warmTransportCrossedHeldSourceWeight (T := T) (k := k) v r reg clearance cap visitors α q sites (.inl ()) =
      (∑ a : B, w[α,a.2.2] * (Sec[q,a,.inl ()] univ +
        ∑ i : WarmTransportUnreservedSelection b T k a, Sec[q,a,.inr (.inl i)] univ)) +
      ∑ i : Tag, ∑ c : Cross[i], W[α,i] *
        P[q,i,c] ((rep i).warmTransportCrossedHeldEmpty c r sites) := by
  let inactive := ∑ a : B, w[α,a.2.2] * (Sec[q,a,.inl ()] univ +
    ∑ i : WarmTransportUnreservedSelection b T k a, Sec[q,a,.inr (.inl i)] univ)
  let empty := ∑ i : Tag, ∑ c : Cross[i], W[α,i] * P[q,i,c] ((rep i).warmTransportCrossedHeldEmpty c r sites)
  have hProb' := (Measure.isProbabilityMeasure_map_iff (measurable_warmTransportReserveEnvironment b T k).aemeasurable).2 hProb
  rw [map_warmTransportReserveEnvironment] at hProb'
  have hTotal : inactive + (∑ a : B, w[α,a.2.2] * ∑ i : J[a], R[q,a,i] univ) = 1 := by
    have h := hProb'.measure_univ
    rw [warmTransportReservedEnvironmentMeasure, deletionSigmaEnvironment_univ] at h
    simp only [warmTransportReservedBranchMeasure, deletionSigmaEnvironment_univ, one_mul, Fintype.sum_sum_type,
      Fintype.sum_unique] at h
    simpa only [inactive, ← Finset.sum_add_distrib, ← mul_add, ← add_assoc, warmTransportReservedSectionMeasure] using h
  rw [← warmTransportCrossedReservedSource_weighted_univ v r reg clearance cap visitors α q] at hTotal
  have hCrossed : (∑ i : Tag, ∑ c : Cross[i], W[α,i] * P[q,i,c] univ) = empty + mass[α,q,sites] := by
    rw [warmTransportCrossedHeldActiveMass_eq_sum]
    unfold empty
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [(rep i).warmTransportCrossedHeldFibreMeasure_sum_univ c v r reg clearance cap visitors q hSites,
      mul_add, Finset.mul_sum]
  rw [hCrossed, ← add_assoc] at hTotal
  change 1 - mass[α,q,sites] = inactive + empty
  rw [← hTotal, ENNReal.add_sub_cancel_right]
  exact ne_of_lt ((warmTransportCrossedHeldActiveMass_le_one v r reg clearance cap visitors α q hSites hProb).trans_lt ENNReal.one_lt_top)

variable {base depth : ℕ} (hb : 4 ≤ base) (x y : ℕ → Child base) (quota : ℕ)

/-- The active fibres use the original held physical route, and the inactive
coordinate always returns the original rejected outcome. -/
def warmTransportCrossedHeldSourceFibreRoute : ∀ z : Index, Kernel (Fibre z) (WarmRouteOutput base depth x y)
  | .inl _ => Kernel.const _ (Measure.dirac WarmRouteOutput.rejected)
  | .inr z => (st[z.1,z.2.1]).warmTransportHeldPhysicalKernel t[z.1,z.2.1] mark[z.1,z.2.1,z.2.2]
    hRoot[z.1,z.2.1,z.2.2] r quota (depth := depth) hb x y

instance isMarkovKernel_warmTransportCrossedHeldSourceFibreRoute (z : Index) :
    IsMarkovKernel (warmTransportCrossedHeldSourceFibreRoute (b := b) (T := T) (k := k) r (depth := depth) hb x y quota z) := by
  cases z <;> unfold warmTransportCrossedHeldSourceFibreRoute <;> infer_instance

/-- The physical route kernel on the full normalized crossed held source. -/
def warmTransportCrossedHeldSourceRoute : Kernel (WarmTransportCrossedHeldSource b T k) (WarmRouteOutput base depth x y) :=
  deletionSigmaKernel (warmTransportCrossedHeldSourceFibreRoute r (depth := depth) hb x y quota)

end Global
end
end BoseEinstein
