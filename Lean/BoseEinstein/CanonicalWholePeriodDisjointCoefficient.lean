import BoseEinstein.CanonicalWholePeriodEligibleDiameter

/-! Inclusive-window version of the large-diameter coefficient, retaining disjoint anchors. -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- In the eligibility union bound we may keep every label in the
inclusive cut window, so in particular the outer anchors remain disjoint. -/
theorem markLaw_manyEligible_le_of_inclusive_windows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : Icc (0 : ℝ) 1) (σ : Equiv.Perm ι) (P offset : ℕ) (C : Finset ι) (n : ℕ) :
    markLaw α {m | n ≤ (eligibleCenters σ P C m).card} ≤
      ∑ S ∈ admissibleCollections σ (P + 1) offset C n,
        ∏ _x ∈ S, (unitInterval.toNNReal α : ℝ≥0∞) := by
  classical
  let A := admissibleCollections σ (P + 1) offset C n
  let E (S : Finset ι) : Set (ι → Bool) := {m | ∀ x ∈ S, m x = true}
  have hCover : {m | n ≤ (eligibleCenters σ P C m).card} ⊆ ⋃ S ∈ A, E S := by
    intro m hm
    obtain ⟨S, hS, hCard⟩ := Finset.exists_subset_card_eq (show n ≤ (eligibleCenters σ P C m).card from hm)
    have hSC : S ⊆ C := fun _ hx ↦ (mem_eligibleCenters.mp (hS hx)).1
    have hEligible (x : ι) (hx : x ∈ S) := (mem_eligibleCenters.mp (hS hx)).2
    have hA : S ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hSC, hCard⟩,
      fun x hx y hy hxy ↦ disjoint_orbitWindow_of_eligible (hEligible x hx) (hEligible y hy) hxy le_rfl⟩
    exact mem_iUnion₂.mpr ⟨S, hA, fun x hx ↦ (hEligible x hx).1⟩
  exact (measure_mono hCover).trans ((measure_biUnion_finset_le A E).trans_eq (by simp [A, E, markLaw_all_marked]))

/-- Every cut's label belongs to the inclusive orbit window. -/
theorem wholeCut_label_mem_inclusive_window {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι)
    (k : ℕ) (x : ι) {n : ℕ} (hn : n ≤ 2 * halfPieces k) :
    (wholeCut σ k x n).2 ∈ orbitWindow σ (k + 1) (halfPieces k + 1) x :=
  Finset.mem_image.mpr ⟨(n + 1) / 2, Finset.mem_range.mpr (by omega), rfl⟩

/-- All phase-zero and midpoint cut addresses of distinct admitted
segments are disjoint, including both anchors. -/
theorem wholeCut_ne_of_mem_inclusive_admissible {ι : Type*} [DecidableEq ι]
    {σ : Equiv.Perm ι} {k N : ℕ} {C S : Finset ι}
    (hA : S ∈ admissibleCollections σ (halfPieces k + 1) (k + 1) C N)
    {x y : ι} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    {n m : ℕ} (hn : n ≤ 2 * halfPieces k) (hm : m ≤ 2 * halfPieces k) :
    (wholeCut σ k x n).2 ≠ (wholeCut σ k y m).2 := by
  classical
  have h := (Finset.mem_filter.mp hA).2 hx hy hxy
  intro he
  exact Finset.disjoint_left.mp h (wholeCut_label_mem_inclusive_window σ k x hn)
    (he ▸ wholeCut_label_mem_inclusive_window σ k y hm)

/-- The inclusive coefficient retains injective cut addresses over the
entire tested family as soon as the marked cycles have no short return. -/
theorem injective_wholeCut_of_mem_inclusive_admissible {ι : Type*} [DecidableEq ι]
    {σ : Equiv.Perm ι} {k N : ℕ} {C S : Finset ι}
    (hA : S ∈ admissibleCollections σ (halfPieces k + 1) (k + 1) C N)
    (hLong : ∀ x ∈ S, ∀ j : ℕ, 0 < j → j ≤ halfPieces k → (σ ^ j) x ≠ x) :
    Function.Injective (fun p : S × Fin (2 * halfPieces k + 1) ↦ wholeCut σ k p.1.val p.2.val) := by
  have hOrder (x : S) {i j : ℕ} (hij : i < j) (hj : j ≤ halfPieces k)
      (h : (σ ^ i) x.val = (σ ^ j) x.val) : False := by
    have hReturn : (σ ^ (j - i)) x.val = x.val := by
      apply (σ ^ i).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hij.le]
      exact h.symm
    exact hLong x x.property _ (by omega) (by omega) hReturn
  rintro ⟨x, n⟩ ⟨y, m⟩ h
  have hn : n.val ≤ 2 * halfPieces k := Nat.le_of_lt_succ n.isLt
  have hm : m.val ≤ 2 * halfPieces k := Nat.le_of_lt_succ m.isLt
  have hxy : x.val = y.val := by
    by_contra hne
    exact wholeCut_ne_of_mem_inclusive_admissible hA x.property y.property hne hn hm (congrArg Prod.snd h)
  obtain rfl : x = y := Subtype.ext hxy
  have hPhase := congrArg Prod.fst h
  change n.val % 2 = m.val % 2 at hPhase
  have hPow := (σ⁻¹ ^ (k + 1)).injective (congrArg Prod.snd h)
  change (σ ^ ((n.val + 1) / 2)) x.val = (σ ^ ((m.val + 1) / 2)) x.val at hPow
  have hExp : (n.val + 1) / 2 = (m.val + 1) / 2 := by
    obtain hl | he | hg := lt_trichotomy ((n.val + 1) / 2) ((m.val + 1) / 2)
    · exact False.elim (hOrder x hl (by omega) hPow)
    · exact he
    · exact False.elim (hOrder x hg (by omega) hPow.symm)
  have hnm : n = m := Fin.ext (by omega)
  rw [hnm]

end
end BoseEinstein.MarkedSegment

namespace BoseEinstein

open Classical MeasureTheory Set MarkedSegment
open scoped ENNReal
open private measurableSet_canonicalTerminalLongLabel not_pow_apply_eq_of_lt_rootedCycleLength
  from BoseEinstein.CanonicalTerminalLongMarkMass

noncomputable section

/-- Every collection in the physical inclusive coefficient provides
injective original cut coordinates, including both endpoints of each segment. -/
theorem canonicalWholePeriodDiameterCoefficient_cut_injective (b : Box) (T : Temperature)
    (A : Set (Torus b.side)) {Q k n : ℕ} (hPQ : halfPieces k ≤ Q) (R : ℝ) (p : CanonicalLoopSample b)
    {S : Finset (Fin b.particles)} (hS : S ∈ admissibleCollections p.1 (halfPieces k + 1) (k + 1)
      (canonicalTerminalLargeDiameterLabels b T A Q k R p) n) :
    Function.Injective (fun q : S × Fin (2 * halfPieces k + 1) ↦ wholeCut p.1 k q.1.val q.2.val) := by
  apply injective_wholeCut_of_mem_inclusive_admissible hS
  have hSub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
  intro x hx j hj₀ hj
  have hLong := (Finset.mem_filter.mp (Finset.mem_filter.mp (hSub hx)).1).2.2
  exact not_pow_apply_eq_of_lt_rootedCycleLength p.1 x hj₀ ((hj.trans hPQ).trans_lt hLong)

/-- Measurability of the actual eligible-sector count for any measurable
filter of the unmarked long terminal labels. -/
theorem measurable_eligibleCenters_card_of_labelTests (b : Box)
    (C : CanonicalLoopSample b → Finset (Fin b.particles))
    (hC : ∀ i, MeasurableSet {p | i ∈ C p}) (P : ℕ) :
    Measurable (fun p : CanonicalMarkedLoopSample b ↦ (eligibleCenters p.1.1 P (C p.1) p.2).card) := by
  let E (i : Fin b.particles) : Set (CanonicalMarkedLoopSample b) :=
    {p | i ∈ C p.1 ∧ Eligible p.1.1 P p.2 i}
  have hE (i : Fin b.particles) : MeasurableSet (E i) :=
    (measurable_fst (hC i)).inter ((measurable_fst.fst.prodMk measurable_snd)
      (MeasurableSet.of_discrete (s := {q : Equiv.Perm (Fin b.particles) × (Fin b.particles → Bool) |
        Eligible q.1 P q.2 i})))
  have hCount (p : CanonicalMarkedLoopSample b) :
      (eligibleCenters p.1.1 P (C p.1) p.2).card = ∑ i, if p ∈ E i then 1 else 0 := by
    rw [show eligibleCenters p.1.1 P (C p.1) p.2 = Finset.univ.filter (fun i ↦ p ∈ E i) by ext i; simp [E],
      Finset.card_filter]
  simp_rw [hCount]
  exact Finset.measurable_fun_sum _ fun i _ ↦ measurable_const.ite (hE i) measurable_const

/-- The actual diameter upper tail is bounded by the coefficient built
from inclusive whole-period cut windows. -/
theorem canonicalMarkedLoop_measure_manyEligibleLargeDiameter_le_inclusive (b : Box) (v : Interaction)
    (T : Temperature) {A : Set (Torus b.side)} (hA : MeasurableSet A) (Q k : ℕ)
    (R : ℝ) (α : Icc (0 : ℝ) 1) (n : ℕ) :
    canonicalMarkedLoopMeasure b v T α {p | n ≤ (eligibleCenters p.1.1 (halfPieces k)
      (canonicalTerminalLargeDiameterLabels b T A Q k R p.1) p.2).card} ≤
      ∫⁻ p, ∑ S ∈ admissibleCollections p.1 (halfPieces k + 1) (k + 1)
        (canonicalTerminalLargeDiameterLabels b T A Q k R p) n,
        ∏ _i ∈ S, (unitInterval.toNNReal α : ℝ≥0∞) ∂canonicalLoopMeasure b v T := by
  let C := canonicalTerminalLargeDiameterLabels b T A Q k R
  let η := markLaw (ι := Fin b.particles) α
  let _ : IsProbabilityMeasure η := by unfold η markLaw; infer_instance
  have hC (i : Fin b.particles) : MeasurableSet {p | i ∈ C p} := by
    simp only [C, canonicalTerminalLargeDiameterLabels, Finset.mem_filter, ofPred_and]
    exact (measurableSet_canonicalTerminalLongLabel b hA Q i).inter
      (measurableSet_canonicalWholePeriodDiameterFail b T k R i)
  have hE : MeasurableSet {p : CanonicalMarkedLoopSample b |
      n ≤ (eligibleCenters p.1.1 (halfPieces k) (C p.1) p.2).card} :=
    measurableSet_le measurable_const (measurable_eligibleCenters_card_of_labelTests b C hC (halfPieces k))
  rw [canonicalMarkedLoopMeasure, Measure.prod_apply hE]
  exact lintegral_mono fun p ↦ markLaw_manyEligible_le_of_inclusive_windows α p.1 (halfPieces k) (k + 1) (C p) n

end
end BoseEinstein
