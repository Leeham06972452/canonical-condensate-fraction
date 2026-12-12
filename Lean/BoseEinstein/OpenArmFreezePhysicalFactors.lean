import BoseEinstein.OpenArmCutWeightFactorization
import BoseEinstein.OpenArmFreezeAssembledLaw

/-! # Physical interaction factors for a sampled freezing branch -/
namespace BoseEinstein

open MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section
open Classical

namespace OpenArmFreezeContext

variable {b : Box} {P : Fin b.particles → Type*}
variable {I A X Q V Ω : Type*}
  [MeasurableSpace Ω] [MeasurableSpace A] {F : Finset I}

/-- A physical piece in a proposed terminal branch is determined by the
frozen record and, when present, its own surviving arm trajectory. -/
structure PhysicalPieces (F : Finset I) (A Ω : Type*) [MeasurableSpace A] [MeasurableSpace Ω]
    (P : Fin b.particles → Type*) where
  owner : (i : Fin b.particles) → P i → Option (RemainingArm F)
  read : (i : Fin b.particles) → P i →
    ((Ω × (FrozenArm F → A)) × (Unit ⊕ A)) → ConfigurationPath 1 b.side
  read_measurable : ∀ i k, Measurable (read i k)

namespace PhysicalPieces

variable (pieces : PhysicalPieces F A Ω P)

/-- Recover a piece from the frozen records and its assigned trajectory. -/
def path (i : Fin b.particles) (k : P i) (z : Ω × (FrozenArm F → A)) (y : RemainingArm F → A) :
    ConfigurationPath 1 b.side :=
  pieces.read i k (z, match pieces.owner i k with | none => .inl () | some j => .inr (y j))

theorem measurable_path (i : Fin b.particles) (k : P i) :
    Measurable (fun p : (Ω × (FrozenArm F → A)) × (RemainingArm F → A) ↦ pieces.path i k p.1 p.2) := by
  apply (pieces.read_measurable i k).comp
  apply measurable_fst.prodMk
  cases pieces.owner i k with
  | none => exact measurable_const
  | some j => exact measurable_inr.comp ((measurable_pi_apply j).comp measurable_snd)

theorem path_congr (i : Fin b.particles) (k : P i) (z : Ω × (FrozenArm F → A))
    {y y' : RemainingArm F → A} (h : ∀ j ∈ pieces.owner i k, y j = y' j) :
    pieces.path i k z y = pieces.path i k z y' := by
  unfold path
  cases hOwner : pieces.owner i k with
  | none => rfl
  | some j => simp only [h j (by simp [hOwner])]

variable (cut : (i : Fin b.particles) → P i → OpenArmCutInterval) (interaction : Interaction) (t : ℝ)

/-- One comparison in the original particle labels, read from the branch. -/
def comparison (e : OpenArmCutComparison P) (z : Ω × (FrozenArm F → A)) (y : RemainingArm F → A) : ℝ≥0∞ :=
  let c := cut e.1 e.2.2.1
  let d := cut e.2.1.val e.2.2.2
  ENNReal.ofReal (openArmCanonicalPairWeight b.side interaction (c.overlap d) (c.phase d t)
    (pieces.path e.1 e.2.2.1 z y, pieces.path e.2.1.val e.2.2.2 z y))

theorem measurable_comparison (e : OpenArmCutComparison P) :
    Measurable (fun p : (Ω × (FrozenArm F → A)) × (RemainingArm F → A) ↦
      pieces.comparison cut interaction t e p.1 p.2) :=
  ENNReal.measurable_ofReal.comp ((measurable_openArmCanonicalPairWeight b.side interaction
    ((cut e.1 e.2.2.1).isClosed_overlap (cut e.2.1.val e.2.2.2)) _).comp
      ((pieces.measurable_path e.1 e.2.2.1).prodMk (pieces.measurable_path e.2.1.val e.2.2.2)))

/-- The comparison class determines which coordinate can affect this factor. -/
def comparisonOwner (e : OpenArmCutComparison P) : Unit ⊕ (RemainingArm F ⊕ Sym2 (RemainingArm F)) :=
  openArmCutComparisonOwner (pieces.owner e.1 e.2.2.1) (pieces.owner e.2.1.val e.2.2.2)

theorem comparison_congr_of_frozen (e : OpenArmCutComparison P)
    (h : pieces.comparisonOwner e = .inl ()) (z : Ω × (FrozenArm F → A)) (y y' : RemainingArm F → A) :
    pieces.comparison cut interaction t e z y = pieces.comparison cut interaction t e z y' := by
  unfold comparisonOwner at h
  have hNone : ∀ u v : Option (RemainingArm F), openArmCutComparisonOwner u v = .inl () →
      u = none ∧ v = none := by
    rintro (_ | u) (_ | v) h
    · exact ⟨rfl, rfl⟩
    · cases h
    · cases h
    · by_cases he : u = v <;> simp [openArmCutComparisonOwner, he] at h
  obtain ⟨hl, hr⟩ := hNone _ _ h
  unfold comparison
  rw [pieces.path_congr e.1 e.2.2.1 z (by simp [hl]), pieces.path_congr e.2.1.val e.2.2.2 z (by simp [hr])]

theorem comparison_congr_of_individual (e : OpenArmCutComparison P) (j : RemainingArm F)
    (h : pieces.comparisonOwner e = .inr (.inl j)) (z : Ω × (FrozenArm F → A))
    {y y' : RemainingArm F → A} (hy : y j = y' j) :
    pieces.comparison cut interaction t e z y = pieces.comparison cut interaction t e z y' := by
  have hSingle : ∀ u v : Option (RemainingArm F), openArmCutComparisonOwner u v = .inr (.inl j) →
      (∀ i ∈ u, y i = y' i) ∧ (∀ i ∈ v, y i = y' i) := by
    rintro (_ | u) (_ | v) h
    · cases h
    · simp only [openArmCutComparisonOwner, Sum.inr.injEq, Sum.inl.injEq] at h
      subst v
      simpa using hy
    · simp only [openArmCutComparisonOwner, Sum.inr.injEq, Sum.inl.injEq] at h
      subst u
      simpa using hy
    · by_cases he : u = v
      · subst v
        simp only [openArmCutComparisonOwner, ↓reduceIte, Sum.inr.injEq, Sum.inl.injEq] at h
        subst u
        constructor <;> intro i hi <;> cases hi <;> exact hy
      · simp [openArmCutComparisonOwner, he] at h
  obtain ⟨hl, hr⟩ := hSingle _ _ h
  unfold comparison
  rw [pieces.path_congr e.1 e.2.2.1 z hl, pieces.path_congr e.2.1.val e.2.2.2 z hr]

variable [∀ i, Fintype (P i)] in
/-- Product of the elementary comparisons in a fixed class. -/
def factor (j : Unit ⊕ (RemainingArm F ⊕ Sym2 (RemainingArm F)))
    (z : Ω × (FrozenArm F → A)) (y : RemainingArm F → A) : ℝ≥0∞ :=
  ∏ e : OpenArmCutComparison P,
    if pieces.comparisonOwner e = j then pieces.comparison cut interaction t e z y else 1

variable [∀ i, Fintype (P i)]

theorem measurable_factor (j : Unit ⊕ (RemainingArm F ⊕ Sym2 (RemainingArm F))) :
    Measurable (fun p : (Ω × (FrozenArm F → A)) × (RemainingArm F → A) ↦
      pieces.factor cut interaction t j p.1 p.2) := by
  apply Finset.measurable_prod
  intro e _
  by_cases he : pieces.comparisonOwner e = j
  · simpa only [he, ite_true] using pieces.measurable_comparison cut interaction t e
  · simpa only [he, ite_false] using (measurable_const : Measurable (fun _ : (Ω × (FrozenArm F → A)) ×
      (RemainingArm F → A) ↦ (1 : ℝ≥0∞)))

variable [Fintype I]

/-- Coordinate representation of the physical interaction on this branch. -/
theorem interactionPathWeight_eq_factors {t : ℝ} (ht : 0 ≤ t)
    (hCover : ∀ i s, ∃! k, s ∈ (cut i k).owned) (ω : ConfigurationPath b.particles b.side)
    (z : Ω × (FrozenArm F → A)) (y : RemainingArm F → A) (fill : A)
    (hRead : ∀ i k, (cut i k).piecePath b i ω = pieces.path i k z y) :
    interactionPathWeight b interaction t ω =
      (∏ j, pieces.factor cut interaction t (.inr (.inl j)) z (fun _ ↦ y j)) *
      (pieces.factor cut interaction t (.inl ()) z (fun _ ↦ fill) *
        ∏ e, pieces.factor cut interaction t (.inr (.inr e)) z y) := by
  have hComparison (e : OpenArmCutComparison P) : openArmCutComparisonWeight interaction t ω cut e =
      pieces.comparison cut interaction t e z y := by
    simp only [openArmCutComparisonWeight, OpenArmCutInterval.pairFactor, comparison, hRead]
  have hAll : interactionPathWeight b interaction t ω =
      pieces.factor cut interaction t (.inl ()) z y *
        ((∏ j, pieces.factor cut interaction t (.inr (.inl j)) z y) *
          ∏ e, pieces.factor cut interaction t (.inr (.inr e)) z y) := by
    have hPhysical := interactionPathWeight_eq_frozen_individual_mutual interaction ht ω cut hCover pieces.owner
    simp only [hComparison] at hPhysical
    unfold factor comparisonOwner
    convert hPhysical using 1
  have hFrozen : pieces.factor cut interaction t (.inl ()) z y =
      pieces.factor cut interaction t (.inl ()) z (fun _ ↦ fill) := by
    unfold factor
    apply Finset.prod_congr rfl
    intro e _
    split_ifs with he
    · exact pieces.comparison_congr_of_frozen cut interaction t e he z y _
    · rfl
  have hArm (j : RemainingArm F) : pieces.factor cut interaction t (.inr (.inl j)) z y =
      pieces.factor cut interaction t (.inr (.inl j)) z (fun _ ↦ y j) := by
    unfold factor
    apply Finset.prod_congr rfl
    intro e _
    split_ifs with he
    · exact pieces.comparison_congr_of_individual cut interaction t e j he z rfl
    · rfl
  rw [hAll, hFrozen]
  simp only [hArm, mul_left_comm]

omit [Fintype I] in
theorem factor_le_one (j : Unit ⊕ (RemainingArm F ⊕ Sym2 (RemainingArm F)))
    (z : Ω × (FrozenArm F → A)) (y : RemainingArm F → A) : pieces.factor cut interaction t j z y ≤ 1 := by
  unfold factor
  apply Finset.prod_le_one
  intro e _
  split_ifs
  · unfold comparison
    exact ENNReal.ofReal_le_one.mpr (openArmCanonicalPairWeight_mem_Icc _ _ _ _ _).2
  · exact le_rfl

variable [DecidableEq I] [DecidableEq Q] [DecidableEq V]

set_option maxHeartbeats 800000 in
/-- Build the exact slice law for a terminal set from the physical cut
partition and its representation in frozen and surviving coordinates. -/
def toFreezeSliceWeights (C : Ω → OpenArmFreezeContext I A X Q V) (S : Finset I)
    (ends : Ω → I → Fin 2 → X) (fill : A) (ht : 0 ≤ t)
    (hCover : ∀ i s, ∃! k, s ∈ (cut i k).owned)
    (rebuild : (Ω × ((I × Fin 2) → A)) → ConfigurationPath b.particles b.side)
    (hRead : ∀ p, terminalArmSet C S ends p = F → ∀ i k,
      let q := exposeFrozenArmArray F p
      (cut i k).piecePath b i (rebuild p) = pieces.path i k q.1 q.2)
    (hValid : MeasurableSet {z : Ω × (FrozenArm F → A) |
      z.2 ∈ (C z.1).recordedSectionValid S F (ends z.1) fill})
    (hAllowed : ∀ j, MeasurableSet {p : (Ω × (FrozenArm F → A)) × A |
      p.2 ∈ (C p.1.1).recordedSectionArmAllowed S F (ends p.1.1) fill p.1.2 j}) :
    FreezeSliceWeights C S F ends fill (fun p ↦ interactionPathWeight b interaction t (rebuild p)) where
  record z := pieces.factor cut interaction t (.inl ()) z (fun _ ↦ fill)
  arm j p := pieces.factor cut interaction t (.inr (.inl j)) p.1 (fun _ ↦ p.2)
  pairWeight p := ∏ e, pieces.factor cut interaction t (.inr (.inr e)) p.1 p.2
  record_measurable := (pieces.measurable_factor cut interaction t _).comp
    (measurable_id.prodMk measurable_const)
  arm_measurable j := by
    have hm : Measurable (fun p : (Ω × (FrozenArm F → A)) × A ↦ (p.1, fun _ : RemainingArm F ↦ p.2)) :=
      measurable_fst.prodMk (Measurable.of_eval fun _ ↦ measurable_snd)
    exact (pieces.measurable_factor cut interaction t (.inr (.inl j))).comp hm
  arm_le_one j p := pieces.factor_le_one cut interaction t (.inr (.inl j)) p.1 (fun _ ↦ p.2)
  pair_measurable := Finset.measurable_prod _ (fun e _ ↦ pieces.measurable_factor cut interaction t (.inr (.inr e)))
  valid_measurable := hValid
  allowed_measurable := hAllowed
  factorization p h := by
    dsimp only
    convert! pieces.interactionPathWeight_eq_factors cut interaction ht hCover (rebuild p)
      (exposeFrozenArmArray F p).1 (exposeFrozenArmArray F p).2 fill (hRead p h) using 1
    congr!

end PhysicalPieces
end OpenArmFreezeContext
end
end BoseEinstein
