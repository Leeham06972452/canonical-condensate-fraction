import BoseEinstein.CanonicalColdAdjointComponentCoordinates
import BoseEinstein.CanonicalColdGramProductFubini
import BoseEinstein.CanonicalColdGramComponents

/-! # Exact product coordinates for a physical Gram embedding -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace PartialMatching

variable {ι : Type*} (M : PartialMatching ι)

/-- The finite component quotient of the directed graph. -/
def componentSetoid : Setoid ι := ⟨M.SameComponent, M.sameComponent_equivalence⟩

abbrev Components := Quotient M.componentSetoid

def componentOf (i : ι) : M.Components := Quotient.mk M.componentSetoid i

abbrev ComponentVertices (c : M.Components) := {i : ι // M.componentOf i = c}

theorem componentOf_eq_of_next {i j : ι} (h : M.next i = some j) : M.componentOf i = M.componentOf j :=
  Quotient.sound (Or.inl ⟨1, h⟩)

/-- The outgoing edge of a specified component vertex remains inside
that same component. -/
def componentNext (c : M.Components) (i : M.ComponentVertices c) : Option (M.ComponentVertices c) :=
  match h : M.next i.val with
  | none => none
  | some j => some ⟨j, (M.componentOf_eq_of_next h).symm.trans i.property⟩

theorem componentNext_none {c : M.Components} (i : M.ComponentVertices c) (h : M.next i.val = none) :
    M.componentNext c i = none := by
  unfold componentNext
  split <;> simp_all

theorem componentNext_some {c : M.Components} (i : M.ComponentVertices c) {j : ι}
    (h : M.next i.val = some j) :
    M.componentNext c i = some ⟨j, (M.componentOf_eq_of_next h).symm.trans i.property⟩ := by
  unfold componentNext
  split <;> simp_all
  rename_i j' hj'
  exact Option.some.inj (hj'.symm.trans h)

variable {X : Type*}

def gramEdge (U : X × X → ℝ≥0∞) (z : ι → X) (i : ι) : ℝ≥0∞ :=
  match M.next i with
  | none => 1
  | some j => U (z i, z j)

def componentGramEdge (c : M.Components) (U : X × X → ℝ≥0∞)
    (z : M.ComponentVertices c → X) (i : M.ComponentVertices c) : ℝ≥0∞ :=
  match M.componentNext c i with
  | none => 1
  | some j => U (z i, z j)

def componentGramWeight [Fintype ι] (c : M.Components) (U : X × X → ℝ≥0∞)
    (z : M.ComponentVertices c → X) : ℝ≥0∞ := by
  classical
  exact ∏ i, M.componentGramEdge c U z i

theorem measurable_componentGramWeight [Fintype ι] [MeasurableSpace X] (c : M.Components)
    {U : X × X → ℝ≥0∞} (hU : Measurable U) : Measurable (M.componentGramWeight c U) := by
  classical
  unfold componentGramWeight
  apply Finset.measurable_fun_prod
  intro i _
  unfold componentGramEdge
  cases M.componentNext c i with
  | none => exact measurable_const
  | some j => exact hU.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

/-- The vertex blocks are indexed by the component quotient, retaining
all original vertex names. -/
def componentFlatten : (Σ c, M.ComponentVertices c) ≃ ι := Equiv.sigmaFiberEquiv M.componentOf

def componentAssemble [MeasurableSpace X] :
    (∀ c, M.ComponentVertices c → X) ≃ᵐ (ι → X) :=
  (MeasurableEquiv.piCurry (fun (c : M.Components) (_ : M.ComponentVertices c) ↦ X)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ X) M.componentFlatten)

theorem componentAssemble_apply [MeasurableSpace X] (z : ∀ c, M.ComponentVertices c → X)
    (c : M.Components) (i : M.ComponentVertices c) : M.componentAssemble z i.val = z c i := by
  change Equiv.piCongrLeft (fun _ : ι ↦ X) M.componentFlatten (Sigma.uncurry z)
    (M.componentFlatten ⟨c, i⟩) = _
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

theorem measurePreserving_componentAssemble [Fintype ι] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving M.componentAssemble
      (by
        classical
        letI := Fintype.ofFinite M.Components
        exact Measure.pi fun c : M.Components ↦ Measure.pi (fun _ : M.ComponentVertices c ↦ μ))
      (Measure.pi fun _ : ι ↦ μ) := by
  classical
  let := Fintype.ofFinite M.Components
  exact (measurePreserving_piCongrLeft (fun _ : ι ↦ μ) M.componentFlatten).comp
    (measurePreserving_piCurry_symm μ)

theorem gramEdge_componentAssemble [MeasurableSpace X] (U : X × X → ℝ≥0∞)
    (z : ∀ c, M.ComponentVertices c → X) (c : M.Components) (i : M.ComponentVertices c) :
    M.gramEdge U (M.componentAssemble z) i.val = M.componentGramEdge c U (z c) i := by
  cases h : M.next i.val with
  | none => simp only [gramEdge, h, componentGramEdge, M.componentNext_none i h]
  | some j =>
    simp only [gramEdge, h, componentGramEdge, M.componentNext_some i h]
    rw [M.componentAssemble_apply z c i]
    exact congrArg (fun x ↦ U (z c i, x)) (M.componentAssemble_apply z c
      ⟨j, (M.componentOf_eq_of_next h).symm.trans i.property⟩)

theorem prod_gramEdge_componentAssemble [Fintype ι] [MeasurableSpace X] (U : X × X → ℝ≥0∞)
    (z : ∀ c, M.ComponentVertices c → X) :
    (∏ i, M.gramEdge U (M.componentAssemble z) i) =
      (by
        classical
        letI := Fintype.ofFinite M.Components
        exact ∏ c, M.componentGramWeight c U (z c)) := by
  classical
  let := Fintype.ofFinite M.Components
  rw [← M.componentFlatten.prod_comp (M.gramEdge U (M.componentAssemble z)), Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro c _
  unfold componentGramWeight
  exact Finset.prod_congr rfl (fun i _ ↦ M.gramEdge_componentAssemble U z c i)

/-- Reindex a joint Gram integral into its exact disjoint component
blocks, retaining any exterior weight on the original labels. -/
theorem lintegral_gramEdge_eq_componentBlocks [Fintype ι] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (U : X × X → ℝ≥0∞) (W : (ι → X) → ℝ≥0∞) :
    (∫⁻ x : ι → X, W x * (∏ i, M.gramEdge U x i) ∂Measure.pi (fun _ : ι ↦ μ)) =
      (by
        classical
        letI := Fintype.ofFinite M.Components
        exact ∫⁻ z : (∀ c, M.ComponentVertices c → X),
          W (M.componentAssemble z) * (∏ c, M.componentGramWeight c U (z c))
          ∂Measure.pi (fun c : M.Components ↦ Measure.pi (fun _ : M.ComponentVertices c ↦ μ))) := by
  classical
  let := Fintype.ofFinite M.Components
  calc
    _ = ∫⁻ z : (∀ c, M.ComponentVertices c → X),
        W (M.componentAssemble z) * (∏ i, M.gramEdge U (M.componentAssemble z) i)
        ∂Measure.pi (fun c : M.Components ↦ Measure.pi (fun _ : M.ComponentVertices c ↦ μ)) :=
      ((M.measurePreserving_componentAssemble μ).lintegral_comp_emb M.componentAssemble.measurableEmbedding _).symm
    _ = _ := lintegral_congr fun z ↦ congrArg (W (M.componentAssemble z) * ·)
      (M.prod_gramEdge_componentAssemble U z)

def rootComponentVerticesEquiv (root : ι) :
    {x // M.SameComponent root x} ≃ M.ComponentVertices (M.componentOf root) where
  toFun x := ⟨x.val, (Quotient.sound x.property).symm⟩
  invFun x := ⟨x.val, Quotient.exact x.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- In the natural cyclic coordinates of a ring component, every edge
contributes precisely the corresponding cyclic kernel factor. -/
theorem componentGramWeight_ring [Fintype ι] (U : X × X → ℝ≥0∞) {root : ι} {n : ℕ}
    (hpath : M.orbit (n + 1) root = some root)
    (hmin : ∀ d, 0 < d → M.orbit d root = some root → n + 1 ≤ d)
    (z : M.ComponentVertices (M.componentOf root) → X) :
    let E := (M.ringComponentEquiv (Nat.zero_lt_succ _) hpath hmin).trans (M.rootComponentVerticesEquiv root)
    M.componentGramWeight (M.componentOf root) U z = gramRingWeight U n (z ∘ E) := by
  classical
  intro E
  unfold componentGramWeight gramRingWeight
  rw [← E.prod_comp (M.componentGramEdge (M.componentOf root) U z)]
  apply Finset.prod_congr rfl
  intro i _
  have hN : M.next (E i).val = some (E (finRotate (n + 1) i)).val := M.ringComponentEquiv_edge hpath hmin i
  simp only [componentGramEdge, M.componentNext_some (E i) hN, Function.comp_apply]

/-- In the natural string coordinates the terminal bath vertex has
weight one. All other edges retain consecutive coordinates. -/
theorem componentGramWeight_string [Fintype ι] (U : X × X → ℝ≥0∞) {first last : ι} {n : ℕ}
    (hfirst : ∀ a, M.next a ≠ some first) (hlast : M.next last = none)
    (hpath : M.orbit n first = some last)
    (z : M.ComponentVertices (M.componentOf first) → X) :
    let E := (M.stringComponentEquiv hfirst hlast hpath).trans (M.rootComponentVerticesEquiv first)
    M.componentGramWeight (M.componentOf first) U z =
      ∏ i : Fin n, U (z (E i.castSucc), z (E i.succ)) := by
  classical
  intro E
  unfold componentGramWeight
  rw [← E.prod_comp (M.componentGramEdge (M.componentOf first) U z), Fin.prod_univ_castSucc]
  have hE : (E (Fin.last n)).val = last := by
    change M.orbitVertex first n = last
    simp only [orbitVertex, hpath, Option.getD_some]
  have hEnd : M.componentGramEdge (M.componentOf first) U z (E (Fin.last n)) = 1 := by
    have hN : M.next (E (Fin.last n)).val = none := hE.symm ▸ hlast
    simp only [componentGramEdge, M.componentNext_none (E (Fin.last n)) hN]
  rw [hEnd, mul_one]
  apply Finset.prod_congr rfl
  intro i _
  have hN : M.next (E i.castSucc).val = some (E i.succ).val := M.stringComponentEquiv_edge hfirst hlast hpath i
  simp only [componentGramEdge, M.componentNext_some (E i.castSucc) hN]

end PartialMatching

theorem coldAdjointEmbedding_prod_gramEdge {X : Type*} (m k : ℕ) (e : Fin k ↪ Fin (m + k))
    (U : X × X → ℝ≥0∞) (z : Fin (m + k) → X) :
    (∏ i, (coldAdjointEmbeddingMatching m k e).gramEdge U z i) =
      ∏ i : Fin k, U (z (Fin.natAdd m i), z (e i)) := by
  let E : Fin m ⊕ Fin k ≃ Fin (m + k) := finSumFinEquiv
  rw [← E.prod_comp, Fintype.prod_sum_type]
  change (∏ j : Fin m, (coldAdjointEmbeddingMatching m k e).gramEdge U z (Fin.castAdd k j)) *
    (∏ i : Fin k, (coldAdjointEmbeddingMatching m k e).gramEdge U z (Fin.natAdd m i)) = _
  simp only [PartialMatching.gramEdge, coldAdjointEmbeddingMatching_bath, coldAdjointEmbeddingMatching_mark,
    Finset.prod_const_one, one_mul]

end
end BoseEinstein.MarkedSegment
