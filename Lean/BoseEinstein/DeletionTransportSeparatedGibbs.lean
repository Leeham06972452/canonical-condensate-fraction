import BoseEinstein.DeletionTransportLikelihood

/-!
# Factoring the exclusion graph after deleting cross-block edges

The labels are indexed by a finite disjoint union of blocks. In deletion
transport those blocks are the two exclusive sets and one singleton for
each common label. Exclusions against fixed exterior positions enter the
individual weights. The remaining exclusions lie within a single block.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {J : Type*} {V : J → Type*} {X : Type*}

/-- The two endpoints of an internal edge belong to the same block. -/
def deletionInternalEdgeEmbedding : (Σ j, V j × V j) ↪ ((Σ j, V j) × (Σ j, V j)) where
  toFun e := (⟨e.1, e.2.1⟩, ⟨e.1, e.2.2⟩)
  inj' := by
    rintro ⟨i, a, b⟩ ⟨j, c, d⟩ h
    have hij : i = j := congrArg (fun q : (Σ j, V j) × (Σ j, V j) ↦ q.1.1) h
    subst j
    simp only [Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

variable [Fintype J] [∀ j, Fintype (V j)]

/-- Restrict the exclusion graph to the pair edges in a single block. -/
def deletionBlockEdges (E : Finset ((Σ j, V j) × (Σ j, V j))) (j : J) :
    Finset (V j × V j) := by
  classical
  exact Finset.univ.filter fun e ↦ (⟨j, e.1⟩, ⟨j, e.2⟩) ∈ E

/-- Keep exactly the exclusion edges that are internal to a block. -/
def deletionSeparatedEdges (E : Finset ((Σ j, V j) × (Σ j, V j))) :
    Finset ((Σ j, V j) × (Σ j, V j)) := by
  classical
  exact E.filter fun e ↦ e.1.1 = e.2.1

theorem deletionBlockEdges_map_eq
    (E : Finset ((Σ j, V j) × (Σ j, V j))) :
    (Finset.univ.sigma (deletionBlockEdges E)).map deletionInternalEdgeEmbedding =
      deletionSeparatedEdges E := by
  classical
  unfold deletionSeparatedEdges
  ext e
  constructor
  · intro he
    obtain ⟨⟨j, a, b⟩, hj, rfl⟩ := Finset.mem_map.mp he
    have hj' : (a, b) ∈ deletionBlockEdges E j := (Finset.mem_sigma.mp hj).2
    unfold deletionBlockEdges at hj'
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj').2, rfl⟩
  · intro he
    rcases e with ⟨⟨j, a⟩, ⟨k, b⟩⟩
    obtain ⟨he, hjk⟩ := Finset.mem_filter.mp he
    change j = k at hjk
    subst k
    refine Finset.mem_map.mpr ⟨⟨j, a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    unfold deletionBlockEdges
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩

/-- The unnormalized Gibbs weight within a block. The individual weights
already include all exclusions against the fixed exterior configuration. -/
def deletionGibbsBlockWeight (E : Finset ((Σ j, V j) × (Σ j, V j)))
    (f : (j : J) → V j → X → ℝ) (H : X → X → ℝ) (j : J) (u : V j → X) : ℝ :=
  (∏ a : V j, f j a (u a)) * ∏ e ∈ deletionBlockEdges E j, H (u e.1) (u e.2)

/-- The enlarged joint Gibbs weight after all exclusions across distinct
blocks have been dropped. -/
def deletionSeparatedGibbsWeight
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) (u : (j : J) → V j → X) : ℝ :=
  (∏ a : Σ j, V j, f a.1 a.2 (u a.1 a.2)) *
    ∏ e ∈ deletionSeparatedEdges E,
      H (u e.1.1 e.1.2) (u e.2.1 e.2.2)

/-- The individual weights and the retained edges each split over the
blocks of labels. -/
theorem deletionSeparatedGibbsWeight_eq_prod
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) (u : (j : J) → V j → X) :
    deletionSeparatedGibbsWeight E f H u =
      ∏ j, deletionGibbsBlockWeight E f H j (u j) := by
  classical
  unfold deletionSeparatedGibbsWeight deletionGibbsBlockWeight
  rw [← deletionBlockEdges_map_eq, Finset.prod_map, Finset.prod_sigma, Fintype.prod_sigma,
    Finset.prod_mul_distrib]
  rfl

variable [MeasurableSpace X]

/-- Grouping the reference coordinates into disjoint blocks preserves
the original label-indexed product measure. -/
theorem measurePreserving_deletionBlockFlatten
    (μ : (Σ j, V j) → Measure X) [∀ a, SigmaFinite (μ a)] :
    MeasurePreserving (fun (u : (j : J) → V j → X) (a : Σ j, V j) ↦ u a.1 a.2)
      (Measure.pi (fun j ↦ Measure.pi (fun a : V j ↦ μ ⟨j, a⟩))) (Measure.pi μ) := by
  have hMeas : Measurable (fun (u : (j : J) → V j → X) (a : Σ j, V j) ↦ u a.1 a.2) :=
    measurable_pi_iff.mpr (fun a ↦ (measurable_pi_apply a.2).comp (measurable_pi_apply a.1))
  refine ⟨hMeas, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hMeas (MeasurableSet.univ_pi hs)]
  have hPre :
      (fun (u : (j : J) → V j → X) (a : Σ j, V j) ↦ u a.1 a.2) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun j ↦ Set.univ.pi (fun a : V j ↦ s ⟨j, a⟩)) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h j a ↦ h ⟨j, a⟩, fun h a ↦ h a.1 a.2⟩
  rw [hPre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_sigma]

/-- The partition integral of the enlarged law is exactly the product of
the block partition integrals. -/
theorem deletionSeparatedGibbs_partition_eq_prod
    (μ : (j : J) → Measure (V j → X)) [∀ j, SigmaFinite (μ j)]
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) :
    (∫ u, deletionSeparatedGibbsWeight E f H u ∂(Measure.pi μ)) =
      ∏ j, ∫ u, deletionGibbsBlockWeight E f H j u ∂(μ j) := by
  simp_rw [deletionSeparatedGibbsWeight_eq_prod]
  exact integral_fintype_prod_eq_prod (deletionGibbsBlockWeight E f H)

/-- The normalized joint Gibbs density on the enlarged graph is exactly
the product of the block densities. -/
theorem deletionSeparatedGibbs_normalized_eq_prod
    (μ : (j : J) → Measure (V j → X)) [∀ j, SigmaFinite (μ j)]
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) (u : (j : J) → V j → X) :
    deletionNormalizedDensity (Measure.pi μ) (deletionSeparatedGibbsWeight E f H) u =
      ∏ j, deletionNormalizedDensity (μ j) (deletionGibbsBlockWeight E f H j) (u j) := by
  simp only [deletionNormalizedDensity, Finset.prod_div_distrib]
  rw [deletionSeparatedGibbs_partition_eq_prod, deletionSeparatedGibbsWeight_eq_prod]

/-- On the enlarged graph the conditional likelihood itself factors over
the surviving blocks. This applies to each of the two drawn tilts. -/
theorem deletionSeparatedGibbs_likelihood_eq_prod
    (μ : (j : J) → Measure (V j → X)) [∀ j, SigmaFinite (μ j)]
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f g : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) (u : (j : J) → V j → X) :
    deletionConditionalLikelihood (Measure.pi μ) (deletionSeparatedGibbsWeight E f H)
        (deletionSeparatedGibbsWeight E g H) u =
      ∏ j, deletionConditionalLikelihood (μ j) (deletionGibbsBlockWeight E f H j)
        (deletionGibbsBlockWeight E g H j) (u j) := by
  unfold deletionConditionalLikelihood
  rw [deletionSeparatedGibbs_partition_eq_prod, deletionSeparatedGibbs_partition_eq_prod,
    deletionSeparatedGibbsWeight_eq_prod, deletionSeparatedGibbsWeight_eq_prod,
    Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_div_distrib]

private theorem isFiniteMeasure_withRealDensity {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {g : Y → ℝ} (hg : Integrable g ν) (hg₀ : 0 ≤ᵐ[ν] g) :
    IsFiniteMeasure (ν.withDensity (fun z ↦ ENNReal.ofReal (g z))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg hg₀]
  exact ENNReal.ofReal_lt_top

private theorem pi_withRealDensity_eq {Z : J → Type*} [∀ j, MeasurableSpace (Z j)]
    (μ : (j : J) → Measure (Z j)) [∀ j, SigmaFinite (μ j)]
    (g : (j : J) → Z j → ℝ)
    (hg : ∀ j, Integrable (g j) (μ j)) (hg₀ : ∀ j z, 0 ≤ g j z) :
    Measure.pi (fun j ↦ (μ j).withDensity (fun z ↦ ENNReal.ofReal (g j z))) =
      (Measure.pi μ).withDensity (fun z ↦ ENNReal.ofReal (∏ j, g j (z j))) := by
  let _ : ∀ j, IsFiniteMeasure ((μ j).withDensity (fun z ↦ ENNReal.ofReal (g j z))) :=
    fun j ↦ isFiniteMeasure_withRealDensity (hg j) (Filter.Eventually.of_forall (hg₀ j))
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  simp_rw [withDensity_apply _ (hs _)]
  have hLoc (j : J) :
      (∫⁻ x, ENNReal.ofReal (g j x) ∂((μ j).restrict (s j))) =
        ENNReal.ofReal (∫ x, g j x ∂((μ j).restrict (s j))) :=
    (ofReal_integral_eq_lintegral_ofReal (hg j).restrict (Filter.Eventually.of_forall (hg₀ j))).symm
  have hProd : Integrable (fun z ↦ ∏ j, g j (z j))
      (Measure.pi (fun j ↦ (μ j).restrict (s j))) :=
    Integrable.fintype_prod_dep (fun j ↦ (hg j).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hProd
    (Filter.Eventually.of_forall (fun z ↦ Finset.prod_nonneg (fun j _ ↦ hg₀ j (z j)))),
    integral_fintype_prod_eq_prod g]
  simp_rw [hLoc]
  exact ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ integral_nonneg (hg₀ j))

/-- The separately normalized Gibbs measure on one block. -/
def deletionGibbsBlockMeasure
    (μ : (j : J) → Measure (V j → X))
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) (j : J) : Measure (V j → X) :=
  (μ j).withDensity (fun u ↦ ENNReal.ofReal
    (deletionNormalizedDensity (μ j) (deletionGibbsBlockWeight E f H j) u))

/-- The normalized Gibbs measure on the enlarged graph, in block
coordinates. -/
def deletionSeparatedGibbsMeasure
    (μ : (j : J) → Measure (V j → X))
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) : Measure ((j : J) → V j → X) :=
  (Measure.pi μ).withDensity (fun u ↦ ENNReal.ofReal
    (deletionNormalizedDensity (Measure.pi μ) (deletionSeparatedGibbsWeight E f H) u))

/-- The conditional Gibbs measure on the enlarged graph is the product of
the separately normalized block measures. -/
theorem deletionSeparatedGibbs_measure_eq_pi
    (μ : (j : J) → Measure (V j → X)) [∀ j, SigmaFinite (μ j)]
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ)
    (hInt : ∀ j, Integrable (deletionGibbsBlockWeight E f H j) (μ j))
    (hNonneg : ∀ j u, 0 ≤ deletionGibbsBlockWeight E f H j u) :
    deletionSeparatedGibbsMeasure μ E f H = Measure.pi (deletionGibbsBlockMeasure μ E f H) := by
  let g (j : J) := deletionNormalizedDensity (μ j) (deletionGibbsBlockWeight E f H j)
  have hg (j : J) : Integrable (g j) (μ j) := (hInt j).div_const _
  have hg₀ (j : J) (u : V j → X) : 0 ≤ g j u :=
    div_nonneg (hNonneg j u) (integral_nonneg (hNonneg j))
  unfold deletionSeparatedGibbsMeasure
  change _ = Measure.pi (fun j ↦ (μ j).withDensity (fun u ↦ ENNReal.ofReal (g j u)))
  rw [pi_withRealDensity_eq μ g hg hg₀]
  simp_rw [deletionSeparatedGibbs_normalized_eq_prod]
  rfl

/-- The two likelihoods under the enlarged conditional law have exactly
the product of the overlaps of the normalized block laws. -/
theorem deletionSeparatedGibbs_overlap_eq_prod
    (μ : (j : J) → Measure (V j → X)) [∀ j, SigmaFinite (μ j)]
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f g₁ g₂ : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ)
    (hInt : ∀ j, Integrable (deletionGibbsBlockWeight E f H j) (μ j))
    (hNonneg : ∀ j u, 0 ≤ deletionGibbsBlockWeight E f H j u) :
    (∫ u, deletionConditionalLikelihood (Measure.pi μ) (deletionSeparatedGibbsWeight E f H)
        (deletionSeparatedGibbsWeight E g₁ H) u *
      deletionConditionalLikelihood (Measure.pi μ) (deletionSeparatedGibbsWeight E f H)
        (deletionSeparatedGibbsWeight E g₂ H) u ∂(deletionSeparatedGibbsMeasure μ E f H)) =
      ∏ j, ∫ u, deletionConditionalLikelihood (μ j) (deletionGibbsBlockWeight E f H j)
          (deletionGibbsBlockWeight E g₁ H j) u *
        deletionConditionalLikelihood (μ j) (deletionGibbsBlockWeight E f H j)
          (deletionGibbsBlockWeight E g₂ H j) u ∂(deletionGibbsBlockMeasure μ E f H j) := by
  let _ : ∀ j, IsFiniteMeasure (deletionGibbsBlockMeasure μ E f H j) := fun j ↦
    isFiniteMeasure_withRealDensity ((hInt j).div_const _)
      (Filter.Eventually.of_forall (fun u ↦ div_nonneg (hNonneg j u) (integral_nonneg (hNonneg j))))
  rw [deletionSeparatedGibbs_measure_eq_pi μ E f H hInt hNonneg]
  simp_rw [deletionSeparatedGibbs_likelihood_eq_prod, ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod (μ := deletionGibbsBlockMeasure μ E f H)
    (fun j u ↦ deletionConditionalLikelihood (μ j) (deletionGibbsBlockWeight E f H j)
        (deletionGibbsBlockWeight E g₁ H j) u *
      deletionConditionalLikelihood (μ j) (deletionGibbsBlockWeight E f H j)
        (deletionGibbsBlockWeight E g₂ H j) u)

end
end BoseEinstein
