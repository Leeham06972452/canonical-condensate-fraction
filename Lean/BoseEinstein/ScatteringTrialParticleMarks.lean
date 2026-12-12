import BoseEinstein.ScatteringTrialPoissonJastrow
import BoseEinstein.ScatteringTrialMarkShape

/-!
# Ordered particle tuples in a Poisson family of lists

Decompose each marked particle tuple into its occupied lists and slots.
Summing over all mark shapes recovers the particle factorial expectation.
-/

namespace BoseEinstein

open MeasureTheory Set ScatteringTrialMarkShape
open scoped BigOperators ENNReal NNReal

noncomputable section

variable {A E I : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [Fintype I] [LinearOrder I]

/-- Particle labels record the list first and then the slot within it. -/
abbrev ScatteringTrialParticleLabel (size : A → ℕ) {n : ℕ} (x : Fin n → A) :=
  Σ l : Fin n, Fin (size (x l))

instance (size : A → ℕ) {n : ℕ} (x : Fin n → A) : LinearOrder (ScatteringTrialParticleLabel size x) :=
  LinearOrder.lift' (Fintype.equivFin (ScatteringTrialParticleLabel size x)) (Equiv.injective _)

/-- Marked lists are removed together with all their particle slots. -/
def scatteringTrialResidualParticles (size : A → ℕ) {k n : ℕ} (e : Fin k ↪ Fin (k + n))
    (x : Fin (k + n) → A) :
    ScatteringTrialParticleLabel size (scatteringTrialDeleteLists e x) ↪ ScatteringTrialParticleLabel size x := by
  refine ⟨fun j ↦ ⟨scatteringTrialResidualListEmbedding e j.1, j.2⟩, ?_⟩
  rintro ⟨i, u⟩ ⟨j, v⟩ h
  have hij : i = j := (scatteringTrialResidualListEmbedding e).injective (congrArg Sigma.fst h)
  subst j
  exact congrArg (Sigma.mk i) ((Sigma.mk.inj_iff.mp h).2.eq)

omit [MeasurableSpace A] in
theorem range_scatteringTrialResidualParticles (size : A → ℕ) {k n : ℕ} (e : Fin k ↪ Fin (k + n))
    (x : Fin (k + n) → A) :
    range (scatteringTrialResidualParticles size e x) = {j | j.1 ∉ range e} := by
  ext j
  constructor
  · rintro ⟨i, rfl⟩
    change scatteringTrialResidualListEmbedding e i.1 ∈ (range e)ᶜ
    exact (range_scatteringTrialResidualListEmbedding e ▸ mem_range_self i.1)
  · intro hj
    obtain ⟨i, hi⟩ : j.1 ∈ range (scatteringTrialResidualListEmbedding e) :=
      (range_scatteringTrialResidualListEmbedding e).symm ▸ hj
    refine ⟨⟨i, ?_⟩, ?_⟩
    · change Fin (size (x (scatteringTrialResidualListEmbedding e i)))
      exact hi.symm ▸ j.2
    · rcases j with ⟨j, v⟩
      change scatteringTrialResidualListEmbedding e i = j at hi
      subst j
      rfl

variable (size : A → ℕ) (entry : (a : A) → Fin (size a) → E)

/-- Position of a labelled particle in the full list family. -/
def scatteringTrialParticlePosition {n : ℕ} (x : Fin n → A) (j : ScatteringTrialParticleLabel size x) : E :=
  entry (x j.1) j.2

private def selectedParticlePositions (s : ScatteringTrialMarkShape I) (x : Fin s.listCount → A)
    (u : LocalSlots s (fun j ↦ Fin (size (x j)))) (i : I) : E :=
  entry (x (s.listIndex i)) (u.val i)

/-- The slot cost for a fixed shape, evaluated only on its selected lists. -/
def scatteringTrialSelectedCost (s : ScatteringTrialMarkShape I) (cost : (I → E) → ℝ≥0∞)
    (x : Fin s.listCount → A) : ℝ≥0∞ :=
  ∑ u : LocalSlots s (fun j ↦ Fin (size (x j))), cost (selectedParticlePositions size entry s x u)

/-- The cost for a fixed shape including the multiplier after deleting
all marked particles. -/
def scatteringTrialShapeMarkedCost (s : ScatteringTrialMarkShape I)
    (cost : (I → E) → ℝ≥0∞) (f : E → ℝ) {n : ℕ} (e : Fin s.listCount ↪ Fin n) (x : Fin n → A) : ℝ≥0∞ := by
  classical
  exact ∑ u : LocalSlots s (fun j ↦ Fin (size ((x ∘ e) j))),
    cost (selectedParticlePositions size entry s (x ∘ e) u) * ENNReal.ofReal
      (scatteringTrialDeletedFactor f (scatteringTrialParticlePosition size entry x)
        (Finset.univ.image (markedTupleLocalEquiv (fun j ↦ Fin (size (x j))) ⟨⟨s, e⟩, u⟩)) ^ 2)

omit [MeasurableSpace A] in
private theorem scatteringTrialShapeMarkedCost_le (s : ScatteringTrialMarkShape I) (cost : (I → E) → ℝ≥0∞)
    {f : E → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (heven : ∀ x, f (-x) = f x)
    {n : ℕ} (e : Fin s.listCount ↪ Fin (s.listCount + n)) (x : Fin (s.listCount + n) → A) :
    scatteringTrialShapeMarkedCost size entry s cost f e x ≤ scatteringTrialSelectedCost size entry s cost (x ∘ e) *
      ENNReal.ofReal (scatteringTrialFactor f
        (scatteringTrialParticlePosition size entry (scatteringTrialDeleteLists e x)) ^ 2) := by
  classical
  rw [scatteringTrialShapeMarkedCost, scatteringTrialSelectedCost, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (scatteringTrialDeletedFactor_mem_Icc hf _ _).1 _ 2
  let q := markedTupleLocalEquiv (fun j ↦ Fin (size (x j))) ⟨⟨s, e⟩, u⟩
  exact scatteringTrialDeletedFactor_le_of_drop_markedLists hf heven
    (scatteringTrialParticlePosition size entry x) (Sigma.fst : ScatteringTrialParticleLabel size x → Fin (s.listCount + n))
    (range e) (Finset.univ.image q) (scatteringTrialResidualParticles size e x)
    (range_scatteringTrialResidualParticles size e x) (by
      intro i hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
      exact assignment_mem_range ⟨s, e⟩ j)

private theorem scatteringTrialListExpectation_shapeSum (μ : Measure A) (r : ℝ≥0)
    (F : ∀ n (s : ScatteringTrialMarkShape I), (Fin s.listCount ↪ Fin n) → (Fin n → A) → ℝ≥0∞)
    (hF : ∀ n s, Measurable (fun x : Fin n → A ↦ scatteringTrialMarkSum s.listCount (fun m ↦ F m s) ⟨n, x⟩)) :
    scatteringTrialPoissonListExpectation μ r (fun n x ↦
      ∑ s : ScatteringTrialMarkShape I, scatteringTrialMarkSum s.listCount (fun m ↦ F m s) ⟨n, x⟩) =
      ∑ s : ScatteringTrialMarkShape I, scatteringTrialPoissonMarkedExpectation μ r s.listCount
        (fun n ↦ F (s.listCount + n) s) := by
  have hMark (s : ScatteringTrialMarkShape I) :=
    scatteringTrialPoissonMarkedExpectation_eq_listExpectation μ r s.listCount (fun (n : ℕ) ↦ F n s)
  simp_rw [hMark, scatteringTrialPoissonListExpectation]
  have hInt (n : ℕ) :
      (∫⁻ x, ∑ s : ScatteringTrialMarkShape I, scatteringTrialMarkSum s.listCount (fun m ↦ F m s) ⟨n, x⟩
        ∂Measure.pi (fun _ ↦ μ)) =
      ∑ s : ScatteringTrialMarkShape I, ∫⁻ x, scatteringTrialMarkSum s.listCount (fun m ↦ F m s) ⟨n, x⟩
        ∂Measure.pi (fun _ ↦ μ) :=
    lintegral_finsetSum _ (fun s _ ↦ hF n s)
  simp_rw [hInt, Finset.mul_sum]
  exact Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)

set_option maxHeartbeats 800000 in
/-- Poisson list deletion applied to all ordered tuples of distinct
particle slots, including tuples with several slots in one list. -/
theorem scatteringTrialPoissonParticleExpectation_jastrow_le
    (μ : Measure A) [IsProbabilityMeasure μ] (r : ℝ≥0) (cost : (I → E) → ℝ≥0∞)
    {f : E → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (heven : ∀ x, f (-x) = f x)
    (hZ : ∀ n, Measurable (fun x : Fin n → A ↦ ENNReal.ofReal
      (scatteringTrialFactor f (scatteringTrialParticlePosition size entry x) ^ 2)))
    (hCost : ∀ (s : ScatteringTrialMarkShape I), Measurable (scatteringTrialSelectedCost size entry s cost))
    (hMarked : ∀ n (s : ScatteringTrialMarkShape I) (e : Fin s.listCount ↪ Fin n),
      Measurable (scatteringTrialShapeMarkedCost size entry s cost f e)) :
    scatteringTrialPoissonListExpectation μ r (fun _ x ↦
      ∑ q : I ↪ ScatteringTrialParticleLabel size x, cost (scatteringTrialParticlePosition size entry x ∘ q) *
        ENNReal.ofReal (scatteringTrialDeletedFactor f (scatteringTrialParticlePosition size entry x)
          (Finset.univ.image q) ^ 2)) ≤
      scatteringTrialPoissonListExpectation μ r (fun _ x ↦ ENNReal.ofReal
        (scatteringTrialFactor f (scatteringTrialParticlePosition size entry x) ^ 2)) *
      scatteringTrialPoissonListExpectation μ r (fun _ x ↦
        ∑ q : I ↪ ScatteringTrialParticleLabel size x, cost (scatteringTrialParticlePosition size entry x ∘ q)) := by
  classical
  let Z := scatteringTrialPoissonListExpectation μ r (fun _ x ↦ ENNReal.ofReal
    (scatteringTrialFactor f (scatteringTrialParticlePosition size entry x) ^ 2))
  let W (n : ℕ) (s : ScatteringTrialMarkShape I) (e : Fin s.listCount ↪ Fin n) (x : Fin n → A) :=
    scatteringTrialShapeMarkedCost size entry s cost f e x
  let U (n : ℕ) (s : ScatteringTrialMarkShape I) (e : Fin s.listCount ↪ Fin n) (x : Fin n → A) :=
    scatteringTrialSelectedCost size entry s cost (x ∘ e)
  have hFin (n : ℕ) (x : Fin n → A) (B : (I ↪ ScatteringTrialParticleLabel size x) → ℝ≥0∞) :
      (∑ q, B q) = ∑ s : ScatteringTrialMarkShape I, ∑ e : Fin s.listCount ↪ Fin n,
        ∑ u : LocalSlots s (fun j ↦ Fin (size ((x ∘ e) j))),
          B (markedTupleLocalEquiv (fun j ↦ Fin (size (x j))) ⟨⟨s, e⟩, u⟩) := by
    rw [sum_markedTuples_eq (fun j ↦ Fin (size (x j))), Fintype.sum_sigma]
    rfl
  simp_rw [hFin]
  change scatteringTrialPoissonListExpectation μ r (fun n x ↦ ∑ s : ScatteringTrialMarkShape I,
      scatteringTrialMarkSum s.listCount (fun m ↦ W m s) ⟨n, x⟩) ≤
    Z * scatteringTrialPoissonListExpectation μ r (fun n x ↦ ∑ s : ScatteringTrialMarkShape I,
      scatteringTrialMarkSum s.listCount (fun m ↦ U m s) ⟨n, x⟩)
  have hU (n : ℕ) (s : ScatteringTrialMarkShape I) :
      Measurable (fun x : Fin n → A ↦ scatteringTrialMarkSum s.listCount (fun m ↦ U m s) ⟨n, x⟩) := by
    change Measurable (fun x : Fin n → A ↦ ∑ e : Fin s.listCount ↪ Fin n, U n s e x)
    refine Finset.measurable_sum _ fun (e : Fin s.listCount ↪ Fin n) _ ↦ ?_
    have he : Measurable (fun x : Fin n → A ↦ x ∘ e) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (e i)
    exact (hCost s).comp he
  have hW (n : ℕ) (s : ScatteringTrialMarkShape I) :
      Measurable (fun x : Fin n → A ↦ scatteringTrialMarkSum s.listCount (fun m ↦ W m s) ⟨n, x⟩) := by
    change Measurable (fun x : Fin n → A ↦ ∑ e : Fin s.listCount ↪ Fin n, W n s e x)
    exact Finset.measurable_sum _ (fun (e : Fin s.listCount ↪ Fin n) _ ↦ hMarked n s e)
  rw [scatteringTrialListExpectation_shapeSum μ r W hW, scatteringTrialListExpectation_shapeSum μ r U hU,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ ↦ scatteringTrialPoissonMarkedExpectation_le μ r s.listCount
    (hCost s) hZ (fun _ e x ↦ scatteringTrialShapeMarkedCost_le size entry s cost hf heven e x)

end
end BoseEinstein
