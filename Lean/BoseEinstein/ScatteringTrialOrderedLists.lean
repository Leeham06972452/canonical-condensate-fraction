import BoseEinstein.ScatteringTrialParticleMarks

/-!
# Coordinate lists in the Poisson deletion estimate

The countable length partition makes the marked sums measurable from
measurability of the pair factor and of the marked-position observable.
-/

namespace BoseEinstein

open MeasureTheory Set ScatteringTrialMarkShape
open scoped BigOperators ENNReal NNReal

noncomputable section

variable {E I : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [Fintype I] [LinearOrder I]

/-- A finite list with its coordinates recorded in slot order. -/
abbrev ScatteringTrialOrderedList (E : Type*) := Σ n : ℕ, Fin n → E

omit [NormedAddCommGroup E] in
private theorem measurable_scatteringTrialOrderedList_of_sigma {F : Type*} [MeasurableSpace F]
    {g : ScatteringTrialOrderedList E → F}
    (hg : ∀ n, Measurable (fun x : Fin n → E ↦ g ⟨n, x⟩)) : Measurable g := by
  rw [measurable_iff_comap_le]
  apply le_iInf
  intro n
  apply (MeasurableSpace.comap_le_iff_le_map).mp
  rw [MeasurableSpace.comap_comp]
  exact (hg n).comap_le

private def scatteringTrialListCoordinates (n : ℕ) (x : ScatteringTrialOrderedList E) : Fin n → E :=
  if h : x.1 = n then h ▸ x.2 else 0

private theorem measurable_scatteringTrialListCoordinates (n : ℕ) :
    Measurable (scatteringTrialListCoordinates (E := E) n) := by
  apply measurable_scatteringTrialOrderedList_of_sigma
  intro m
  by_cases h : m = n
  · subst m
    have hEq : (fun x : Fin n → E ↦ scatteringTrialListCoordinates n ⟨n, x⟩) = id := by
      funext x
      simp [scatteringTrialListCoordinates]
    rw [hEq]
    exact measurable_id
  · have hEq : (fun x : Fin m → E ↦ scatteringTrialListCoordinates n ⟨m, x⟩) = fun _ ↦ 0 := by
      funext x
      exact dite_eq_right h
    rw [hEq]
    exact measurable_const

omit [NormedAddCommGroup E] in
private theorem measurable_scatteringTrialListLength :
    Measurable (Sigma.fst : ScatteringTrialOrderedList E → ℕ) :=
  measurable_scatteringTrialOrderedList_of_sigma (fun _ ↦ measurable_const)

private theorem measurable_scatteringTrialListFamily_of_lengths {F : Type*} [MeasurableSpace F]
    {n : ℕ} {g : (Fin n → ScatteringTrialOrderedList E) → F}
    (hg : ∀ k : Fin n → ℕ, Measurable (fun x : ∀ i, Fin (k i) → E ↦ g (fun i ↦ ⟨k i, x i⟩))) :
    Measurable g := by
  let Len (x : Fin n → ScatteringTrialOrderedList E) (i : Fin n) := (x i).1
  have hLen : Measurable Len := Measurable.of_eval fun i ↦
    measurable_scatteringTrialListLength.comp (measurable_pi_apply i)
  let Coords (k : Fin n → ℕ) (x : Fin n → ScatteringTrialOrderedList E) (i : Fin n) :=
    scatteringTrialListCoordinates (k i) (x i)
  have hCoords (k : Fin n → ℕ) : Measurable (Coords k) := Measurable.of_eval fun i ↦
    (measurable_scatteringTrialListCoordinates (k i)).comp (measurable_pi_apply i)
  have hEq (x : Fin n → ScatteringTrialOrderedList E) : (fun i ↦ ⟨Len x i, Coords (Len x) x i⟩) = x := by
    funext i
    dsimp only [Len, Coords, scatteringTrialListCoordinates]
    rw [dite_eq_left rfl]
  intro S hS
  have hPre : g ⁻¹' S = ⋃ k : Fin n → ℕ,
      (Len ⁻¹' {k}) ∩ (fun x ↦ g (fun i ↦ ⟨k i, Coords k x i⟩)) ⁻¹' S := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨Len x, rfl, by rwa [hEq]⟩
    · rintro ⟨k, rfl, hx⟩
      rwa [hEq] at hx
  rw [hPre]
  exact MeasurableSet.iUnion (fun k ↦ (hLen (measurableSet_singleton k)).inter
    (((hg k).comp (hCoords k)) hS))

private theorem measurable_scatteringTrialCoordinates_deletedFactor [MeasurableSub₂ E]
    {κ : Type*} [Fintype κ] [LinearOrder κ] {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → κ → E} (hX : ∀ i, Measurable (fun x ↦ X x i)) {f : E → ℝ}
    (hf : Measurable f) (S : Finset κ) :
    Measurable (fun x ↦ scatteringTrialDeletedFactor f (X x) S) := by
  unfold scatteringTrialDeletedFactor
  exact Finset.measurable_prod _ (fun i _ ↦ hf.comp ((hX i.1).sub (hX i.2)))

/-- On coordinate lists, the Poisson deletion estimate for ordered
distinct particles needs only the ordinary measurable pair and tuple functions. -/
theorem scatteringTrialPoissonOrderedList_jastrow_le [MeasurableSub₂ E]
    (μ : Measure (ScatteringTrialOrderedList E)) [IsProbabilityMeasure μ] (r : ℝ≥0)
    {cost : (I → E) → ℝ≥0∞} (hCost : Measurable cost)
    {f : E → ℝ} (hf : Measurable f) (hRange : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hEven : ∀ x, f (-x) = f x) :
    scatteringTrialPoissonListExpectation μ r (fun _ x ↦
      ∑ q : I ↪ ScatteringTrialParticleLabel Sigma.fst x,
        cost (scatteringTrialParticlePosition Sigma.fst Sigma.snd x ∘ q) * ENNReal.ofReal
          (scatteringTrialDeletedFactor f (scatteringTrialParticlePosition Sigma.fst Sigma.snd x)
            (Finset.univ.image q) ^ 2)) ≤
      scatteringTrialPoissonListExpectation μ r (fun _ x ↦ ENNReal.ofReal
        (scatteringTrialFactor f (scatteringTrialParticlePosition Sigma.fst Sigma.snd x) ^ 2)) *
      scatteringTrialPoissonListExpectation μ r (fun _ x ↦
        ∑ q : I ↪ ScatteringTrialParticleLabel Sigma.fst x,
          cost (scatteringTrialParticlePosition Sigma.fst Sigma.snd x ∘ q)) := by
  classical
  apply scatteringTrialPoissonParticleExpectation_jastrow_le Sigma.fst Sigma.snd μ r cost hRange hEven
  · intro n
    apply measurable_scatteringTrialListFamily_of_lengths
    intro k
    let X (x : ∀ j : Fin n, Fin (k j) → E) (i : Σ j : Fin n, Fin (k j)) := x i.1 i.2
    have hX (i : Σ j : Fin n, Fin (k j)) : Measurable (fun x ↦ X x i) :=
      (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)
    have h := measurable_scatteringTrialCoordinates_deletedFactor hX hf ∅
    exact (h.pow_const 2).ennreal_ofReal
  · intro s
    apply measurable_scatteringTrialListFamily_of_lengths
    intro k
    let P (u : LocalSlots s (fun j ↦ Fin (k j))) (x : ∀ j : Fin s.listCount, Fin (k j) → E) (i : I) :=
      x (s.listIndex i) (u.val i)
    have hP (u : LocalSlots s (fun j ↦ Fin (k j))) : Measurable (P u) := Measurable.of_eval fun i ↦
      (measurable_pi_apply (u.val i)).comp (measurable_pi_apply (s.listIndex i))
    change Measurable (fun x ↦ ∑ u, cost (P u x))
    exact Finset.measurable_sum _ (fun u _ ↦ hCost.comp (hP u))
  · intro n s e
    apply measurable_scatteringTrialListFamily_of_lengths
    intro k
    let U := LocalSlots s (fun j ↦ Fin (k (e j)))
    let P (u : U) (x : ∀ j : Fin n, Fin (k j) → E) (i : I) := x (e (s.listIndex i)) (u.val i)
    have hP (u : U) : Measurable (P u) := Measurable.of_eval fun i ↦
      (measurable_pi_apply (u.val i)).comp (measurable_pi_apply (e (s.listIndex i)))
    let X (x : ∀ j : Fin n, Fin (k j) → E) (i : Σ j : Fin n, Fin (k j)) := x i.1 i.2
    have hX (i : Σ j : Fin n, Fin (k j)) : Measurable (fun x ↦ X x i) :=
      (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)
    let R (u : U) := Finset.univ.image (markedTupleLocalEquiv (fun j ↦ Fin (k j)) ⟨⟨s, e⟩, u⟩)
    change Measurable (fun x ↦ ∑ u : U, cost (P u x) *
      ENNReal.ofReal (scatteringTrialDeletedFactor f (X x) (R u) ^ 2))
    refine Finset.measurable_sum _ fun u _ ↦ ?_
    have h := measurable_scatteringTrialCoordinates_deletedFactor hX hf (R u)
    exact (hCost.comp (hP u)).mul ((h.pow_const 2).ennreal_ofReal)

end
end BoseEinstein
