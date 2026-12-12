import BoseEinstein.WarmTransportBathSegmentDeletion
import BoseEinstein.WarmTransportBathKernel

/-! Independent exposed positions of a single proper deleted segment. -/

namespace BoseEinstein.MarkedSegment.WholePeriodOpenSegment

open Set MeasureTheory
open scoped Classical ENNReal

noncomputable section

variable {N m : ℕ} (p : WholePeriodOpenSegment N m) (hm : 0 < m)

open private WholePeriodCollection.internal_even_leg WholePeriodCollection.bathLabel_not_removed
  from BoseEinstein.CanonicalWholePeriodRemovedSegmentFubini

/-- The one-string collection in the physical whole-period removal theorem. -/
def collection : WholePeriodCollection p.closing m where
  starts := {p.start}
  length_pos := hm
  leg_injective := by
    rintro ⟨x, i⟩ ⟨y, j⟩ h
    have hx : x.val = p.start := Finset.mem_singleton.mp x.property
    have hy : y.val = p.start := Finset.mem_singleton.mp y.property
    change (p.closing ^ i.val) x.val = (p.closing ^ j.val) y.val at h
    rw [hx, hy] at h
    exact Prod.ext (Subtype.ext (hx.trans hy.symm)) (Fin.castSucc_injective m (p.property h))

local notation "C" => p.collection hm

abbrev startLabel : (C).starts := ⟨p.start, Finset.mem_singleton_self p.start⟩

theorem collection_card : (C).starts.card = 1 := Finset.card_singleton _

theorem collection_removed (i : Fin N) : i ∈ (C).removedLegs ↔ i ∈ Set.range p.legs := by
  rw [WholePeriodCollection.mem_removedLegs]
  constructor
  · rintro ⟨j, k, h⟩
    have hj : j.val = p.start := Finset.mem_singleton.mp j.property
    exact ⟨k, (congrArg (fun x ↦ (p.closing ^ k.val) x) hj).symm.trans h⟩
  · rintro ⟨k, h⟩
    exact ⟨p.startLabel hm, k, h⟩

theorem bath_exposed (i : p.Bath) : Sum.inl i.val ∈ (C).Exposed := by
  intro h
  obtain ⟨j, k, _, hk⟩ := WholePeriodCollection.internal_even_leg C h
  exact i.property ((p.collection_removed hm i.val).mp ((C).mem_removedLegs.mpr ⟨j, k, hk⟩))

theorem bath_card : Fintype.card p.Bath = N - m := Fintype.card_congr (bathChart p.legs) |>.trans (Fintype.card_fin _)

private theorem exposed_card : Fintype.card (C).Exposed = (N - m) + 1 := by
  let _ : Fintype (↑(Set.range (C).internalVertex)ᶜ) := (C).instFintypeElemPositionIndexExposed
  have h₁ := Fintype.card_congr (Equiv.Set.sumCompl (Set.range (C).internalVertex))
  have h₂ := Fintype.card_congr (Equiv.ofInjective (C).internalVertex (C).internalVertex_injective)
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← h₂,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at h₁
  change (C).starts.card * (2 * m - 1) + Fintype.card (C).Exposed = N + (C).starts.card * m at h₁
  have hCard := p.collection_card hm
  have hFirst : (C).starts.card * (2 * m - 1) = 2 * m - 1 := hCard ▸ one_mul _
  have hSecond : (C).starts.card * m = m := hCard ▸ one_mul _
  have hN : m + 1 ≤ N := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ p.property
  omega

private def exposedMap : Unit ⊕ p.Bath → (C).Exposed
  | .inl _ => ⟨Sum.inl p.start, (C).start_exposed (p.startLabel hm)⟩
  | .inr i => ⟨Sum.inl i.val, p.bath_exposed hm i⟩

/-- The exposed volume has one new coordinate at the cut start and one
coordinate per bath label, including the segment's terminal cut. -/
def exposedEquiv : Unit ⊕ p.Bath ≃ (C).Exposed := by
  apply Equiv.ofBijective (p.exposedMap hm)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, ?_⟩
  · rintro (a | i) (b | j) h
    · cases a; cases b; rfl
    · exact (j.property (show j.val ∈ Set.range p.legs from
        (Sum.inl.inj (congrArg Subtype.val h)) ▸ p.start_mem_legs hm)).elim
    · exact (i.property (show i.val ∈ Set.range p.legs from
        (Sum.inl.inj (congrArg Subtype.val h)).symm ▸ p.start_mem_legs hm)).elim
    · exact congrArg Sum.inr (Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))
  · rw [Fintype.card_sum, Fintype.card_unit, p.bath_card, p.exposed_card hm, Nat.add_comm]

@[simp] theorem exposedEquiv_start : (p.exposedEquiv hm (.inl ())).val = Sum.inl p.start := rfl

@[simp] theorem exposedEquiv_bath (i : p.Bath) : (p.exposedEquiv hm (.inr i)).val = Sum.inl i.val := rfl

/-- The order of the original bath coordinates is a bijection with the
surviving leg labels. -/
def rawBathEquiv : Fin (N - (C).starts.card * m) ≃ p.Bath := by
  let e (j : Fin (N - (C).starts.card * m)) : p.Bath :=
    ⟨(C).labelSplit (.inl j), fun h ↦ WholePeriodCollection.bathLabel_not_removed C j
      ((p.collection_removed hm _).mpr h)⟩
  apply Equiv.ofBijective e
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, ?_⟩
  · intro i j he
    have hVal : (C).labelSplit (.inl i) = (C).labelSplit (.inl j) :=
      congrArg (fun a : p.Bath ↦ a.val) he
    exact Sum.inl.inj ((C).labelSplit.injective hVal)
  · rw [Fintype.card_fin, p.bath_card, p.collection_card hm, one_mul]

@[simp] theorem rawBathEquiv_apply_val (j : Fin (N - (C).starts.card * m)) :
    (p.rawBathEquiv hm j).val = (C).labelSplit (.inl j) := rfl

end
end BoseEinstein.MarkedSegment.WholePeriodOpenSegment
