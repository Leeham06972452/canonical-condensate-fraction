import BoseEinstein.DeletionTransportCommonAcceptedLaw

/-! # Joining measured deletion environments over a finite partition -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {J Y : Type*} {E : J → Type*}
  [∀ j, MeasurableSpace (E j)] [MeasurableSpace Y]

theorem measurable_deletionSigmaFamily {A : Type*} [MeasurableSpace A]
    {f : (Σ j, E j) → A} (hf : ∀ j, Measurable (fun z : E j ↦ f ⟨j, z⟩)) :
    Measurable f := by
  rw [measurable_iff_comap_le]
  apply le_iInf
  intro j
  apply (MeasurableSpace.comap_le_iff_le_map).mp
  rw [MeasurableSpace.comap_comp]
  exact (hf j).comap_le

theorem measurableEmbedding_deletionSigmaMk (j : J) :
    MeasurableEmbedding (Sigma.mk j : E j → Σ k, E k) := by
  classical
  refine ⟨fun x y h ↦ ?_, Measurable.of_le_map (iInf_le _ j), ?_⟩
  · exact (Sigma.mk.inj_iff.mp h).2.eq
  · intro s hs
    change MeasurableSet[⨅ k, (inferInstance : MeasurableSpace (E k)).map (Sigma.mk k)]
      ((Sigma.mk j) '' s)
    rw [MeasurableSpace.measurableSet_iInf]
    intro k
    change MeasurableSet ((Sigma.mk k) ⁻¹' ((Sigma.mk j) '' s))
    by_cases hk : k = j
    · subst k
      rwa [preimage_image_eq _ (fun x y h ↦ (Sigma.mk.inj_iff.mp h).2.eq)]
    · have he : (Sigma.mk k) ⁻¹' ((Sigma.mk j) '' s) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨y, _, hy⟩
        exact hk (congrArg Sigma.fst hy).symm
      rw [he]
      exact MeasurableSet.empty

/-- Use the conditional kernel corresponding to the measured stratum. -/
def deletionSigmaKernel (K : ∀ j, Kernel (E j) Y) : Kernel (Σ j, E j) Y where
  toFun x := K x.1 x.2
  measurable' := measurable_deletionSigmaFamily fun j ↦ (K j).measurable

@[simp] theorem deletionSigmaKernel_apply (K : ∀ j, Kernel (E j) Y) (j : J) (x : E j) :
    deletionSigmaKernel K ⟨j, x⟩ = K j x := rfl

instance isMarkovKernel_deletionSigmaKernel (K : ∀ j, Kernel (E j) Y)
    [∀ j, IsMarkovKernel (K j)] : IsMarkovKernel (deletionSigmaKernel K) :=
  ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (K x.1 x.2))⟩

variable [Fintype J]

/-- Restrict a source measure to a stratum and then retain its recorded coordinates. -/
def deletionRefinedFibreMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (cell : X → J) (read : ∀ j, X → E j) (j : J) : Measure (E j) :=
  (μ.restrict {x | cell x = j}).map (read j)

/-- Dropping the unrecorded coordinates preserves the mass of each stratum. -/
theorem sum_deletionRefinedFibreMeasure_univ {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (cell : X → J) (read : ∀ j, X → E j)
    (hCell : ∀ j, MeasurableSet {x | cell x = j}) (hRead : ∀ j, Measurable (read j)) :
    (∑ j, deletionRefinedFibreMeasure μ cell read j univ) = μ univ := by
  let S (j : J) : Set X := {x | cell x = j}
  have hDisjoint : Pairwise (fun j k ↦ Disjoint (S j) (S k)) := by
    intro j k hne
    exact disjoint_left.mpr fun _ hj hk ↦ hne (hj.symm.trans hk)
  have hCover : (⋃ j, S j) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨cell x, rfl⟩
  calc
    (∑ j, deletionRefinedFibreMeasure μ cell read j univ) = ∑ j, μ (S j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [deletionRefinedFibreMeasure, Measure.map_apply (hRead j) MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    _ = μ (⋃ j, S j) := by rw [measure_iUnion hDisjoint hCell, tsum_fintype]
    _ = μ univ := congrArg μ hCover

/-- The measure that first selects a stratum and then samples its environment. -/
def deletionSigmaEnvironment (w : J → ℝ≥0∞) (ν : ∀ j, Measure (E j)) :
    Measure (Σ j, E j) :=
  ∑ j, w j • (ν j).map (Sigma.mk j)

theorem deletionSigmaEnvironment_univ (w : J → ℝ≥0∞) (ν : ∀ j, Measure (E j)) :
    deletionSigmaEnvironment w ν univ = ∑ j, w j * ν j univ := by
  rw [deletionSigmaEnvironment, Measure.finsetSum_apply]
  simp_rw [Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurableEmbedding_deletionSigmaMk _).measurable MeasurableSet.univ,
    preimage_univ]

theorem isFiniteMeasure_deletionSigmaEnvironment (w : J → ℝ≥0∞)
    (ν : ∀ j, Measure (E j)) [∀ j, IsFiniteMeasure (ν j)] (hw : ∀ j, w j ≠ ∞) :
    IsFiniteMeasure (deletionSigmaEnvironment w ν) := by
  refine ⟨?_⟩
  rw [deletionSigmaEnvironment_univ]
  exact ENNReal.sum_lt_top.mpr fun j _ ↦ ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (hw j))
    (measure_lt_top _ _)

theorem isProbabilityMeasure_deletionSigmaEnvironment (w : J → ℝ≥0∞)
    (ν : ∀ j, Measure (E j)) (h : (∑ j, w j * ν j univ) = 1) :
    IsProbabilityMeasure (deletionSigmaEnvironment w ν) :=
  ⟨(deletionSigmaEnvironment_univ w ν).trans h⟩

/-- Fibrewise almost-everywhere statements lift without measurability of the predicate. -/
theorem deletionSigmaEnvironment_ae {w : J → ℝ≥0∞} {ν : ∀ j, Measure (E j)}
    {P : (Σ j, E j) → Prop} (h : ∀ j, ∀ᵐ x ∂ν j, P ⟨j, x⟩) :
    ∀ᵐ x ∂deletionSigmaEnvironment w ν, P x := by
  rw [deletionSigmaEnvironment, ae_finsetSum_measure_iff]
  intro j _
  exact Measure.ae_smul_measure ((measurableEmbedding_deletionSigmaMk j).ae_map_iff.mpr (h j)) _

theorem lintegral_deletionSigmaEnvironment (w : J → ℝ≥0∞) (ν : ∀ j, Measure (E j))
    {f : (Σ j, E j) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂deletionSigmaEnvironment w ν) = ∑ j, w j * ∫⁻ x, f ⟨j, x⟩ ∂ν j := by
  rw [deletionSigmaEnvironment, lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [lintegral_smul_measure, lintegral_map hf (measurableEmbedding_deletionSigmaMk j).measurable]
    rfl

theorem integrable_deletionSigmaEnvironment (w : J → ℝ≥0∞) (ν : ∀ j, Measure (E j))
    {f : (Σ j, E j) → ℝ} (hf : Measurable f) (hw : ∀ j, w j ≠ ∞)
    (h : ∀ j, Integrable (fun x ↦ f ⟨j, x⟩) (ν j)) :
    Integrable f (deletionSigmaEnvironment w ν) := by
  rw [deletionSigmaEnvironment, integrable_finsetSum_measure]
  intro j _
  have hj : Integrable f ((ν j).map (Sigma.mk j)) :=
    (integrable_map_measure hf.aestronglyMeasurable
      (measurableEmbedding_deletionSigmaMk j).measurable.aemeasurable).mpr (h j)
  exact hj.smul_measure (hw j)

theorem integral_deletionSigmaEnvironment (w : J → ℝ≥0∞) (ν : ∀ j, Measure (E j))
    {f : (Σ j, E j) → ℝ} (hf : Measurable f) (hw : ∀ j, w j ≠ ∞)
    (h : ∀ j, Integrable (fun x ↦ f ⟨j, x⟩) (ν j)) :
    (∫ x, f x ∂deletionSigmaEnvironment w ν) = ∑ j, (w j).toReal * ∫ x, f ⟨j, x⟩ ∂ν j := by
  have hsum := integrable_finsetSum_measure.mp (integrable_deletionSigmaEnvironment w ν hf hw h)
  rw [deletionSigmaEnvironment, integral_finsetSum_measure hsum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_smul_measure, smul_eq_mul,
      integral_map (measurableEmbedding_deletionSigmaMk j).measurable.aemeasurable
        hf.aestronglyMeasurable]

/-- Recombining the conditional deletion laws recovers the sum of their weighted laws. -/
theorem deletionSigmaKernel_comp_withDensity (w : J → ℝ≥0∞) (ν : ∀ j, Measure (E j))
    (K : ∀ j, Kernel (E j) Y) (a : ∀ j, E j → ℝ≥0∞) (ha : ∀ j, Measurable (a j)) :
    deletionSigmaKernel K ∘ₘ (deletionSigmaEnvironment w ν).withDensity (fun x ↦ a x.1 x.2) =
      ∑ j, w j • (K j ∘ₘ (ν j).withDensity (a j)) := by
  ext A hA
  have hMeas : Measurable (fun x : Σ j, E j ↦ a x.1 x.2) :=
    measurable_deletionSigmaFamily ha
  have hKernel := (deletionSigmaKernel K).measurable_coe hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _),
    lintegral_withDensity_eq_lintegral_mul _ hMeas hKernel,
    lintegral_deletionSigmaEnvironment w ν (hMeas.mul hKernel), Measure.finsetSum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Measure.smul_apply, smul_eq_mul, Measure.bind_apply hA (Kernel.aemeasurable _),
      lintegral_withDensity_eq_lintegral_mul _ (ha j) ((K j).measurable_coe hA)]
    rfl

/-- The accepted mixtures have the weighted sum of the stratumwise transport error bounds. -/
theorem deletionSigmaAcceptedLaw_totalVariation_le (w : J → ℝ≥0∞)
    (ν : ∀ j, Measure (E j)) [∀ j, IsFiniteMeasure (ν j)] (hw : ∀ j, w j ≠ ∞)
    (K₁ K₂ : ∀ j, Kernel (E j) Y) [∀ j, IsMarkovKernel (K₁ j)] [∀ j, IsMarkovKernel (K₂ j)]
    {e δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e) {a b accept : ∀ j, E j → ℝ}
    (ha : ∀ j, Measurable (a j)) (hb : ∀ j, Measurable (b j))
    (hAccept : ∀ j, Measurable (accept j)) (ha₀ : ∀ j, ∀ᵐ y ∂ν j, 0 ≤ a j y)
    (hb₀ : ∀ j, ∀ᵐ y ∂ν j, 0 ≤ b j y) (hProb : ∀ j, ∀ᵐ y ∂ν j, accept j y ∈ Icc (0 : ℝ) 1)
    (ε : ∀ j, E j → ℝ≥0∞) (hε : ∀ j, Measurable (ε j))
    (hTV : ∀ j, ∀ᵐ y ∂ν j, 0 < commonDeletionWeight e δ (a j y) (b j y) * accept j y →
      ((K₁ j y).toSignedMeasure - (K₂ j y).toSignedMeasure).totalVariation univ ≤ ε j y) :
    let μ := deletionSigmaEnvironment w ν
    let _ := isFiniteMeasure_deletionSigmaEnvironment w ν hw
    let μacc := deletionCommonAcceptedEnvironment μ e δ
      (fun y ↦ a y.1 y.2) (fun y ↦ b y.1 y.2) (fun y ↦ accept y.1 y.2)
    let _ := isFiniteMeasure_deletionCommonAcceptedEnvironment μ hδ₀ hδ
      (a := fun y ↦ a y.1 y.2) (b := fun y ↦ b y.1 y.2) (accept := fun y ↦ accept y.1 y.2)
      (deletionSigmaEnvironment_ae ha₀) (deletionSigmaEnvironment_ae hb₀) (deletionSigmaEnvironment_ae hProb)
    ((deletionSigmaKernel K₁ ∘ₘ μacc).toSignedMeasure -
      (deletionSigmaKernel K₂ ∘ₘ μacc).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal e * ∑ j, w j * ∫⁻ y, ε j y ∂ν j := by
  intro μ hFinite μacc hFiniteAcc
  rw [← lintegral_deletionSigmaEnvironment w ν (f := fun y ↦ ε y.1 y.2)
    (measurable_deletionSigmaFamily hε)]
  exact deletionCommonAcceptedLaw_totalVariation_le μ (deletionSigmaKernel K₁) (deletionSigmaKernel K₂)
    hδ₀ hδ (measurable_deletionSigmaFamily ha) (measurable_deletionSigmaFamily hb)
    (measurable_deletionSigmaFamily hAccept) (deletionSigmaEnvironment_ae ha₀)
    (deletionSigmaEnvironment_ae hb₀) (deletionSigmaEnvironment_ae hProb)
    (fun y ↦ ε y.1 y.2) (deletionSigmaEnvironment_ae hTV)

end
end BoseEinstein
