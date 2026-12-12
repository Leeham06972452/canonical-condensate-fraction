import BoseEinstein.OpenArmFreezeCanonicalFactors

/-! # Canonical endpoint interaction data of a sampled freezing branch -/

namespace BoseEinstein.OpenArmFreezeContext.PhysicalPieces.WholePathReadout

open Classical Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

variable {b : Box} {I B Ω : Type*} [MeasurableSpace Ω] {F : Finset I}
  {P : Fin b.particles → Type*} [∀ i, Fintype (P i)]
  {pieces : PhysicalPieces F (ConfigurationPath 1 b.side) Ω P}
  {z : Ω × (FrozenArm F → ConfigurationPath 1 b.side)}
  (D : WholePathReadout pieces z B)

/-- The canonical clock and path data obtained from the elementary cut
factors on an exposed branch. An unordered mutual edge uses any one
representative orientation, and the aggregation accounts for that choice. -/
def canonicalInteractionData (cut : (i : Fin b.particles) → P i → OpenArmCutInterval) (t : ℝ)
    (edges : Finset (Sym2 (RemainingArm F)))
    (good : RemainingArm F → Set (LabelledEndpoints ⟨1, b.side⟩ × ConfigurationPath 1 b.side))
    (hGood : ∀ j, MeasurableSet (good j)) :
    OpenArmCanonicalInteractionData b.side (RemainingArm F) (Sym2 (RemainingArm F)) B where
  frozen := D.frozen
  bathTimes j i := D.comparisonTimes cut t (.inl j) (.inr i)
  selfTimes j := D.comparisonTimes cut t (.inl j) (.inl j)
  good := good
  measurable_good := hGood
  ends := Sym2.toFinset
  edges := edges
  firstArm e := ⟨e.out.1, Sym2.mem_toFinset.mpr (Sym2.out_fst_mem e)⟩
  secondArm e := ⟨e.out.2, Sym2.mem_toFinset.mpr (Sym2.out_snd_mem e)⟩
  pairTimes e := D.comparisonTimes cut t (.inl e.out.1) (.inl e.out.2)

variable (cut : (i : Fin b.particles) → P i → OpenArmCutInterval) (t : ℝ)
  (edges : Finset (Sym2 (RemainingArm F)))
  (good : RemainingArm F → Set (LabelledEndpoints ⟨1, b.side⟩ × ConfigurationPath 1 b.side))
  (hGood : ∀ j, MeasurableSet (good j))

/-- The branch weight before the joint surviving-arm interaction uses
the same individually weighted path as the canonical endpoint kernel.
The indicator is the separate allowed-path test in the slice law. -/
theorem canonicalInteractionData_individualWeight_eq [Fintype B] (interaction : Interaction)
    (v : RemainingArm F) (p : LabelledEndpoints ⟨1, b.side⟩) (γ : ConfigurationPath 1 b.side) :
    (D.canonicalInteractionData cut t edges good hGood).individualWeight interaction v (p, γ) =
      (good v).indicator
        (fun q ↦ pieces.factor cut interaction t (.inr (.inl v)) z (fun _ ↦ q.2)) (p, γ) := by
  by_cases hp : (p, γ) ∈ good v
  · rw [indicator_of_mem hp]
    simpa only [canonicalInteractionData, OpenArmCanonicalInteractionData.individualWeight,
      openArmCanonicalBathWeight, indicator_of_mem hp] using
        (D.factor_individual_eq cut interaction t v (fun _ ↦ γ)).symm
  · rw [indicator_of_notMem hp]
    simp only [canonicalInteractionData, OpenArmCanonicalInteractionData.individualWeight,
      openArmCanonicalBathWeight, indicator_of_notMem hp, zero_mul]

/-- The chosen canonical mutual edges compare distinct trajectories. -/
theorem canonicalInteractionData_distinct (e : Sym2 (RemainingArm F)) (he : ¬ e.IsDiag) :
    ((D.canonicalInteractionData cut t edges good hGood).firstArm e : RemainingArm F) ≠
      ((D.canonicalInteractionData cut t edges good hGood).secondArm e : RemainingArm F) := by
  change e.out.1 ≠ e.out.2
  intro h
  have hDiag := Sym2.mk_isDiag_iff.mpr h
  rw [show s(e.out.1, e.out.2) = e from Quot.out_eq e] at hDiag
  exact he hDiag

variable [Fintype I]

set_option maxHeartbeats 1200000 in
/-- The branch's whole mutual product is the product of the canonical
edge weights. A sparse edge list may omit any pair whose branch factor
is one, for example by physical confinement and anchor separation. -/
theorem canonicalInteractionData_pairWeight_eq (interaction : Interaction)
    (y : RemainingArm F → ConfigurationPath 1 b.side)
    (hEdges : ∀ e ∈ edges, ¬ e.IsDiag)
    (hAbsent : ∀ e ∉ edges, pieces.factor cut interaction t (.inr (.inr e)) z y = 1) :
    let M := D.canonicalInteractionData cut t edges good hGood
    (∏ e : Sym2 (RemainingArm F), pieces.factor cut interaction t (.inr (.inr e)) z y) =
      ∏ e ∈ M.edges, ENNReal.ofReal (1 - M.edgeDeficit interaction e (fun j ↦ y j.val)) := by
  intro M
  calc
    _ = ∏ e ∈ edges, pieces.factor cut interaction t (.inr (.inr e)) z y :=
      (Finset.prod_subset (Finset.subset_univ edges) (fun e _ he ↦ hAbsent e he)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro e he
      have hOut : s(e.out.1, e.out.2) = e := Quot.out_eq e
      have hNe := D.canonicalInteractionData_distinct cut t edges good hGood e (hEdges e he)
      simp only [M, canonicalInteractionData, OpenArmCanonicalInteractionData.edgeDeficit,
        openArmCanonicalPairDeficit, sub_sub_cancel]
      exact (congrArg (fun e ↦ pieces.factor cut interaction t (.inr (.inr e)) z y) hOut.symm).trans
        (D.factor_mutual_eq cut interaction t e.out.1 e.out.2 hNe y)

/-- Taking all nondiagonal pairs yields the exact branch product without
any geometric sparsification premise. -/
theorem canonicalInteractionData_completePairWeight_eq (interaction : Interaction)
    (y : RemainingArm F → ConfigurationPath 1 b.side) :
    let edges := Finset.univ.filter fun e : Sym2 (RemainingArm F) ↦ ¬ e.IsDiag
    let M := D.canonicalInteractionData cut t edges good hGood
    (∏ e : Sym2 (RemainingArm F), pieces.factor cut interaction t (.inr (.inr e)) z y) =
      ∏ e ∈ M.edges, ENNReal.ofReal (1 - M.edgeDeficit interaction e (fun j ↦ y j.val)) := by
  intro es M
  apply D.canonicalInteractionData_pairWeight_eq cut t es good hGood interaction y
  · intro e he
    exact (Finset.mem_filter.mp he).2
  · intro e he
    apply D.factor_mutual_eq_one_of_isDiag cut interaction t e _ y
    by_contra hn
    exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)

set_option maxHeartbeats 1200000 in
/-- On a reconstructed accepted branch the original interaction weight
is the frozen record factor times the actual canonical individual and
mutual weights. The readout matches the reconstructed elementary paths,
and the canonical good test must agree with the imposed arm eligibility. -/
theorem interactionPathWeight_eq_canonicalFactors [Fintype B]
    (interaction : Interaction) (ht : 0 ≤ t)
    (hCover : ∀ i s, ∃! k, s ∈ (cut i k).owned) (ω : ConfigurationPath b.particles b.side)
    (y : RemainingArm F → ConfigurationPath 1 b.side) (fill : ConfigurationPath 1 b.side)
    (endpoint : RemainingArm F → LabelledEndpoints ⟨1, b.side⟩)
    (hRead : ∀ i k, (cut i k).piecePath b i ω = pieces.path i k z y)
    (hAllowed : ∀ j, (endpoint j, y j) ∈ good j)
    (hEdges : ∀ e ∈ edges, ¬ e.IsDiag)
    (hAbsent : ∀ e ∉ edges, pieces.factor cut interaction t (.inr (.inr e)) z y = 1) :
    let M := D.canonicalInteractionData cut t edges good hGood
    interactionPathWeight b interaction t ω =
      (∏ j, M.individualWeight interaction j (endpoint j, y j)) *
        (pieces.factor cut interaction t (.inl ()) z (fun _ ↦ fill) *
          ∏ e ∈ M.edges, ENNReal.ofReal (1 - M.edgeDeficit interaction e (fun j ↦ y j.val))) := by
  intro M
  rw [pieces.interactionPathWeight_eq_factors cut interaction ht hCover ω z y fill hRead]
  rw [D.canonicalInteractionData_pairWeight_eq cut t edges good hGood interaction y hEdges hAbsent]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [D.canonicalInteractionData_individualWeight_eq cut t edges good hGood interaction j (endpoint j) (y j),
    indicator_of_mem (hAllowed j)]

end
end BoseEinstein.OpenArmFreezeContext.PhysicalPieces.WholePathReadout
