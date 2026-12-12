import BoseEinstein.WarmTransportCrossedHeldProbability

/-! Integrals on the actual crossed retained partition. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private warmTransportCrossedRetainedAnchors_eq_stratum warmTransportCrossedRetainedAnchors_no_reserve
  from BoseEinstein.WarmTransportCrossedHeldNamedAssembly

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000

variable {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k)
  (cross : CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1 ≃
    CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.2.1)

local notation "X" => Torus b.side
local notation "Index" => WholePeriodCanonicalRawBranch.WarmTransportCrossedHeldIndex p
local notation "rep" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative p cross
local notation "st" => WholePeriodCanonicalRawBranch.crossedStitch p (rep).1 (rep).2
local notation "F" => p.tag.frozen
local notation "t" => WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag p (rep).1 (rep).2
  (WholePeriodCanonicalRawBranch.warmTransportCrossedReservedAnchor p)
local notation "active" => WholePeriodCanonicalRawBranch.warmTransportCrossedFreeMark p (rep).1 (rep).2
local notation "C" => (st).PhysicalFreezeBranchRecord F

/-- The exact raw restriction used by a nonempty crossed held stratum. -/
abbrev warmTransportCrossedHeldStratum (r : ℝ) (sites : Set X) (j : Index) : Set C :=
  (st).warmTransportClosedRetainedStratum t r sites (j.val.map active)

local notation "S[" r "," sites "," j "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedHeldStratum p cross r sites j
local notation "E[" r "," sites "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedHeldEmpty p cross r sites
local notation "ret[" r "," sites "," z "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedRetainedAnchors p cross r sites z

/-- The nonempty crossed retained strata partition the raw source together
with its one empty retained stratum. This is an equality of measures. -/
theorem warmTransportCrossedHeldStratum_sum_restrict (P : Measure C) (r : ℝ)
    {sites : Set X} (hSites : MeasurableSet sites) :
    P = P.restrict E[r,sites] + ∑ j : Index, P.restrict S[r,sites,j] := by
  let J (j : Option Index) := j.elim ∅ (fun x ↦ x.val)
  let cell (j : Option Index) : Set C := {z | ret[r,sites,z] = J j}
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
    change MeasurableSet {z : C | ret[r,sites,z] = J j}
    erw [warmTransportCrossedRetainedAnchors_eq_stratum p cross r sites (J j)]
    exact (st).measurableSet_warmTransportClosedRetainedStratum t r hSites _
  have hCover : (⋃ j, cell j) = univ := by
    ext z
    refine iff_of_true ?_ (mem_univ z)
    by_cases h : (ret[r,sites,z]).Nonempty
    · exact mem_iUnion.mpr ⟨some ⟨ret[r,sites,z], h, warmTransportCrossedRetainedAnchors_no_reserve p cross r sites z⟩, rfl⟩
    · exact mem_iUnion.mpr ⟨none, Finset.not_nonempty_iff_eq_empty.mp h⟩
  have hCells : P = ∑ j : Option Index, P.restrict (cell j) := by
    rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hDisj hC, hCover, Measure.restrict_univ]
  rw [Fintype.sum_option] at hCells
  have hCell (j : Index) : cell (some j) = S[r,sites,j] := warmTransportCrossedRetainedAnchors_eq_stratum p cross r sites j.val
  have hNone : cell none = E[r,sites] := rfl
  simpa only [hCell, hNone] using hCells

theorem sum_lintegral_warmTransportCrossedHeldStratum_le (P : Measure C) (r : ℝ)
    {sites : Set X} (hSites : MeasurableSet sites) (g : C → ℝ≥0∞) :
    (∑ j : Index, ∫⁻ z in S[r,sites,j], g z ∂P) ≤ ∫⁻ z, g z ∂P := by
  conv_rhs => rw [p.warmTransportCrossedHeldStratum_sum_restrict cross P r hSites,
    lintegral_add_measure, lintegral_finsetSum_measure]
  exact le_add_left le_rfl

theorem sum_integral_warmTransportCrossedHeldStratum_le (P : Measure C) (r : ℝ)
    {sites : Set X} (hSites : MeasurableSet sites) {g : C → ℝ}
    (hInt : Integrable g P) (hNonneg : ∀ z, 0 ≤ g z) :
    (∑ j : Index, ∫ z in S[r,sites,j], g z ∂P) ≤ ∫ z, g z ∂P := by
  let μ₀ := P.restrict E[r,sites]
  let μ (j : Index) := P.restrict S[r,sites,j]
  have hP : P = μ₀ + ∑ j, μ j := p.warmTransportCrossedHeldStratum_sum_restrict cross P r hSites
  have hInt₀ : Integrable g μ₀ := hInt.integrableOn
  have hInt₁ : Integrable g (∑ j, μ j) := hInt.mono_measure (by rw [hP]; exact Measure.le_add_left le_rfl)
  conv_rhs => rw [hP, integral_add_measure hInt₀ hInt₁, integral_finsetSum_measure (fun j _ ↦ hInt.integrableOn)]
  exact le_add_of_nonneg_left (integral_nonneg hNonneg)

end
end BoseEinstein.WholePeriodCanonicalRawBranch
