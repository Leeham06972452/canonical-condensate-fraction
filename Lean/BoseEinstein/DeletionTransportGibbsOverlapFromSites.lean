import BoseEinstein.DeletionTransportGibbsPartitionPositivity
import BoseEinstein.DeletionTransportGibbsSingleton
import BoseEinstein.DeletionTransportGibbsOverlapIntegrable

/-! # The finite Gibbs overlap from bounds on individual densities -/

namespace BoseEinstein

open Filter MeasureTheory

noncomputable section

variable {J X : Type*} {V : J → Type*} [MeasurableSpace X]

/-- The unary densities before enforcing edges in the sampled graph. -/
structure DeletionGibbsUnaryBounds (μ : Measure X) (M : ℝ) (f : (j : J) → V j → X → ℝ) : Prop where
  measurable : ∀ j a, Measurable (f j a)
  normalized : ∀ j a, (∫ x, f j a x ∂μ) = 1
  nonneg : ∀ j a x, 0 ≤ f j a x
  upper : ∀ j a, ∀ᵐ x ∂μ, f j a x ≤ M

theorem DeletionGibbsUnaryBounds.integrable {μ : Measure X} {M : ℝ} {f : (j : J) → V j → X → ℝ}
    (h : DeletionGibbsUnaryBounds μ M f) (j : J) (a : V j) : Integrable (f j a) μ := by
  by_contra hj
  exact one_ne_zero ((h.normalized j a).symm.trans (integral_undef hj))

variable [∀ j, Fintype (V j)]

omit [MeasurableSpace X] in
private theorem deletionGibbsBlockWeight_nonneg (E : Finset ((Σ j, V j) × (Σ j, V j)))
    {f : (j : J) → V j → X → ℝ} (H : X → X → ℝ) (hf : ∀ j a x, 0 ≤ f j a x)
    (hH : ∀ x y, 0 ≤ H x y) (j : J) (u : V j → X) : 0 ≤ deletionGibbsBlockWeight E f H j u :=
  mul_nonneg (Finset.prod_nonneg fun a _ ↦ hf j a _) (Finset.prod_nonneg fun _ _ ↦ hH _ _)

variable [Fintype J] [DecidableEq J] [DecidableEq (Σ j, V j)]

omit [DecidableEq J] in
private theorem deletionGibbsBlockWeight_partition_pos (μ : Measure X) [IsFiniteMeasure μ]
    (u : (j : J) → V j → X) (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ)
    (bad : X → X → Prop) [DecidableRel bad] (hNoLoop : ∀ t ∈ E, t.1 ≠ t.2)
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2}) (hSym : ∀ x y, bad x y ↔ bad y x)
    {M v ε : ℝ} {d : ℕ} (hf : DeletionGibbsUnaryBounds μ M f) (hM₀ : 0 ≤ M)
    (hv : 0 ≤ v) (hVol : ∀ y, μ.real {x | bad x y} ≤ v)
    (hD : ∀ a : Σ j, V j, (deletionIncidentEdges E a).card ≤ d)
    (hSmall : 0 < 1 - M * ((d : ℝ) * v)) (hε : M * v / (1 - M * ((d : ℝ) * v)) ≤ ε) (hε₁ : ε < 1)
    (j : J) :
    0 < ∫ u, deletionGibbsBlockWeight E f (fun x y ↦ if bad x y then 0 else 1) j u
      ∂(Measure.pi fun _ : V j ↦ μ) := by
  let H : X → X → ℝ := fun x y ↦ if bad x y then 0 else 1
  let μB := fun k ↦ Measure.pi (fun _ : V k ↦ μ)
  let T := deletionSeparatedEdges E
  have hR : T ⊆ E := by
    let _ : DecidableEq ((Σ j, V j) × (Σ j, V j)) := Classical.decEq _
    have h : deletionSeparatedEdges E ⊆ deletionSeparatedEdges E ∪ deletionCrossBlockEdges E :=
      Finset.subset_union_left
    rwa [deletionSeparatedEdges_union_crossBlockEdges] at h
  have hDT (a : Σ j, V j) : (deletionIncidentEdges T a).card ≤ d := by
    have hSub : deletionIncidentEdges T a ⊆ deletionIncidentEdges E a :=
      Finset.filter_subset_filter _ hR
    exact (Finset.card_le_card hSub).trans (hD a)
  have hZ : 0 < ∫ u, deletionSeparatedGibbsWeight E f H u ∂Measure.pi μB := by
    change 0 < ∫ u, deletionGibbsWeight T f H u ∂Measure.pi μB
    rw [integral_deletionGibbsWeight_eq_position, ← deletionSectionPartition_univ μ (fun a ↦ u a.1 a.2)]
    apply deletionPositionGibbsSectionPartition_pos μ Finset.univ (fun a ↦ u a.1 a.2)
      T (fun a ↦ f a.1 a.2) bad (fun e he ↦ hNoLoop e (hR he)) hBad hSym
      (fun a ↦ hf.integrable a.1 a.2) (fun a ↦ hf.normalized a.1 a.2) (fun a ↦ hf.nonneg a.1 a.2)
      hM₀ (fun a ↦ hf.upper a.1 a.2) hv hVol
      (fun a _ ↦ hDT a)
      hSmall hε hε₁ (fun _ _ h _ ↦ (h (Finset.mem_univ _)).elim)
      (fun _ h ↦ (h (Finset.mem_univ _)).elim)
  rw [deletionSeparatedGibbs_partition_eq_prod] at hZ
  have hNZ := Finset.prod_ne_zero_iff.mp hZ.ne' j (Finset.mem_univ j)
  have hH : ∀ x y, 0 ≤ H x y := fun _ _ ↦ by dsimp [H]; split <;> norm_num
  exact lt_of_le_of_ne (integral_nonneg (deletionGibbsBlockWeight_nonneg E H hf.nonneg hH j)) hNZ.symm

/-- The conditional overlap estimate from unary density bounds and a cap
on the exclusion degree of the original graph. -/
theorem integral_deletionGibbsOverlapIntegrand_le_of_sites
    (μ : Measure X) [IsFiniteMeasure μ] (u₀ : (j : J) → V j → X)
    (A B C : Finset J) (E : Finset ((Σ j, V j) × (Σ j, V j))) (f g₁ g₂ : (j : J) → V j → X → ℝ)
    (bad : X → X → Prop) [DecidableRel bad] (hNoLoop : ∀ t ∈ E, t.1 ≠ t.2)
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2}) (hSym : ∀ x y, bad x y ↔ bad y x)
    {M v ε G : ℝ} {d I : ℕ} (hf : DeletionGibbsUnaryBounds μ M f)
    (hg₁ : DeletionGibbsUnaryBounds μ M g₁) (hg₂ : DeletionGibbsUnaryBounds μ M g₂)
    (hM₀ : 0 ≤ M) (hv : 0 ≤ v) (hVol : ∀ y, μ.real {x | bad x y} ≤ v)
    (hD : ∀ a : Σ j, V j, (deletionIncidentEdges E a).card ≤ d)
    (hSmall : 0 < 1 - M * ((d : ℝ) * v)) (hε : M * v / (1 - M * ((d : ℝ) * v)) ≤ ε)
    (hε₁ : ε ≤ 1 / 2) (hG : 1 ≤ G) (hEdgeCount : (deletionCrossBlockEdges E).card ≤ 2 * I)
    (hCommonCount : C.card ≤ I) (hCommon : ∀ j ∈ C, Subsingleton (V j))
    (h₁ : ∀ j ∉ A, g₁ j = f j) (h₂ : ∀ j ∉ B, g₂ j = f j)
    (hC : ∀ j ∈ A ∩ B, j ∉ C → g₁ j = f j ∨ g₂ j = f j)
    (hDom₁ : ∀ j a x, g₁ j a x ≤ G * f j a x) (hDom₂ : ∀ j a x, g₂ j a x ≤ G * f j a x) :
    let H : X → X → ℝ := fun x y ↦ if bad x y then 0 else 1
    let μB := fun j ↦ Measure.pi (fun _ : V j ↦ μ)
    let F := deletionGibbsWeight E f H
    let G₁ := deletionGibbsWeight E g₁ H
    let G₂ := deletionGibbsWeight E g₂ H
    (∫ u, deletionGibbsOverlapIntegrand μB A B F G₁ G₂ u ∂Measure.pi μB) ≤
      Real.exp (14 * ε * (I : ℝ)) * G ^ C.card := by
  intro H μB F G₁ G₂
  have hε₀ : 0 ≤ ε := (div_nonneg (mul_nonneg hM₀ hv) hSmall.le).trans hε
  have hεlt : ε < 1 := by linarith
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hH (x y : X) : 0 ≤ H x y ∧ H x y ≤ 1 := by dsimp [H]; split <;> norm_num
  have hZ (w : (j : J) → V j → X → ℝ) (hw : DeletionGibbsUnaryBounds μ M w) (j : J) :
      0 < ∫ u, deletionGibbsBlockWeight E w H j u ∂μB j :=
    deletionGibbsBlockWeight_partition_pos μ u₀ E w bad hNoLoop hBad hSym hw hM₀ hv hVol hD hSmall hε hεlt j
  have hJ := deletionGibbsPartition_ge_of_crossBlockRemoval μ u₀ E f bad hNoLoop hBad hSym
    hf.integrable hf.normalized hf.nonneg hM₀ hf.upper hv hVol hD hSmall hε hεlt.le
  have hInt (T : Finset ((Σ j, V j) × (Σ j, V j))) (hT : T ⊆ E) :
      Integrable (deletionGibbsOverlapIntegrand μB A B
        (deletionGibbsWeight T f H) (deletionGibbsWeight T g₁ H) (deletionGibbsWeight T g₂ H))
        (Measure.pi μB) := by
    have hDT (a : Σ j, V j) : (deletionIncidentEdges T a).card ≤ d := by
      have hSub : deletionIncidentEdges T a ⊆ deletionIncidentEdges E a :=
        Finset.filter_subset_filter _ hT
      exact (Finset.card_le_card hSub).trans (hD a)
    exact integrable_deletionGibbsOverlapIntegrand μ A B T f g₁ g₂ bad
      (fun e he ↦ hNoLoop e (hT he)) hBad hSym hf.integrable hg₁.integrable hg₂.integrable
      hf.measurable hg₁.measurable hg₂.measurable hf.normalized hg₁.normalized hg₂.normalized
      hf.nonneg hg₁.nonneg hg₂.nonneg hM₀ hg₁.upper hg₂.upper hv hVol hDT hSmall hε hεlt
      (fun j hj a ↦ congrFun (h₁ j hj) a) (fun j hj a ↦ congrFun (h₂ j hj) a) hDom₁ hDom₂
  have hR : deletionSeparatedEdges E ⊆ E := by
    let _ : DecidableEq ((Σ j, V j) × (Σ j, V j)) := Classical.decEq _
    have h : deletionSeparatedEdges E ⊆ deletionSeparatedEdges E ∪ deletionCrossBlockEdges E :=
      Finset.subset_union_left
    rwa [deletionSeparatedEdges_union_crossBlockEdges] at h
  apply integral_deletionGibbsOverlapIntegrand_le μB A B C E f g₁ g₂ H hε₀ hε₁ hG₀ hEdgeCount
    hCommonCount hf.nonneg hg₁.nonneg hg₂.nonneg hH h₁ h₂ hC hJ ?_
    (hInt E (Finset.Subset.refl _)) (hInt (deletionSeparatedEdges E) hR)
    (hZ f hf) (hZ g₁ hg₁) (hZ g₂ hg₂) ?_ ?_
  · filter_upwards with u hu
    have hSec (S : Finset J) (g : (j : J) → V j → X → ℝ)
        (hg : DeletionGibbsUnaryBounds μ M g) (hOut : ∀ j ∉ S, g j = f j) :
        0 < deletionSectionPartition μB S (deletionSeparatedGibbsWeight E g H) u ∧
          (1 - ε) ^ (deletionCrossBlockEdges E).card *
            deletionSectionPartition μB S (deletionSeparatedGibbsWeight E g H) u ≤
          deletionSectionPartition μB S (deletionGibbsWeight E g H) u := by
      refine ⟨(deletionGibbsTiltSectionPartitions_pos μ S u E f g bad hNoLoop hBad hSym
        hg.integrable hg.normalized hf.nonneg hg.nonneg hM₀ hg.upper hv hVol hD hSmall hε hεlt
        (fun j hj a ↦ congrFun (hOut j hj) a) hu).2, ?_⟩
      exact deletionGibbsSectionPartition_ge_of_crossBlockRemoval μ S u E g bad hNoLoop
        hBad hSym hg.integrable hg.normalized hg.nonneg hM₀ hg.upper hv hVol hD hSmall hε hεlt.le
        (fun e he _ _ ↦ deletionGibbsWeight_not_bad_of_ne_zero E f bad u hu e he)
    refine ⟨?_, hSec A g₁ hg₁ h₁, hSec B g₂ hg₂ h₂⟩
    intro S _
    exact ⟨integrable_deletionGibbsSectionWeight μ S u E f bad (fun j _ ↦ hf.integrable j) hBad,
      integrable_deletionGibbsSectionWeight μ S u (deletionSeparatedEdges E) f bad
        (fun j _ ↦ hf.integrable j) hBad⟩
  · intro j
    filter_upwards with u hu
    have hDom (g : (j : J) → V j → X → ℝ) (hg : DeletionGibbsUnaryBounds μ M g)
        (hgt : ∀ j a x, g j a x ≤ G * f j a x) : deletionGibbsBlockWeight E g H j u = 0 := by
      have hBound := deletionGibbsBlockWeight_le_of_dom E f g H (fun x y ↦ (hH x y).1)
        j u (hg.nonneg j) (hgt j)
      rw [hu, mul_zero] at hBound
      exact le_antisymm hBound (deletionGibbsBlockWeight_nonneg E H hg.nonneg (fun x y ↦ (hH x y).1) j u)
    exact ⟨hDom g₁ hg₁ hDom₁, hDom g₂ hg₂ hDom₂⟩
  · intro j hj
    let _ := hCommon j hj
    have hUnary (w : (j : J) → V j → X → ℝ) (hw : DeletionGibbsUnaryBounds μ M w)
        (hW : ∀ a x, w j a x ≤ G * f j a x) :=
      deletionGibbsBlockWeight_singleton μ E f w H hNoLoop j (hw.integrable j) (hw.normalized j)
        (hf.nonneg j) (hw.nonneg j) hG hW
    obtain ⟨hi, hn, _⟩ := hUnary f hf (fun a x ↦ le_mul_of_one_le_left (hf.nonneg j a x) hG)
    obtain ⟨hi₁, hn₁, hpt₁⟩ := hUnary g₁ hg₁ (hDom₁ j)
    obtain ⟨_, hn₂, hpt₂⟩ := hUnary g₂ hg₂ (hDom₂ j)
    have hm (w : (j : J) → V j → X → ℝ) (hw : DeletionGibbsUnaryBounds μ M w) :
        Measurable (deletionGibbsBlockWeight E w H j) := by
      rw [funext (deletionGibbsBlockWeight_eq_unaryProd_of_subsingleton E w H hNoLoop j)]
      exact Finset.measurable_prod _ (fun a _ ↦ (hw.measurable j a).comp (measurable_pi_apply a))
    have h₀ (w : (j : J) → V j → X → ℝ) (hw : DeletionGibbsUnaryBounds μ M w) :=
      deletionGibbsBlockWeight_nonneg E H hw.nonneg (fun x y ↦ (hH x y).1) j
    exact ⟨hi₁, integrable_deletionBlockOverlapIntegrand_unit (μB j) hi (hm f hf) (hm g₁ hg₁)
      (hm g₂ hg₂) (h₀ f hf) (h₀ g₁ hg₁) (h₀ g₂ hg₂) hG₀ hn hn₁ hn₂ hpt₁ hpt₂,
      by rw [hn, hn₂, mul_one]; linarith, Eventually.of_forall hpt₂⟩

end
end BoseEinstein
