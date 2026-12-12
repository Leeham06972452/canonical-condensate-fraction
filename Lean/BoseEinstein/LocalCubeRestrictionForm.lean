import BoseEinstein.LocalTorusPositionChart
import BoseEinstein.IdealAnnulusPhysicalCellTrace

/-!
# Restriction of a torus configuration to a spatial cut

The cut records the labels in a measurable cube. The selected positions are
expressed in Cartesian coordinates, and the exterior positions stay on the
torus. On each branch the restricted configuration measure becomes the product
of the interior and exterior measures.
-/

namespace BoseEinstein

open Function MeasureTheory Set

noncomputable section

variable (b : Box) (S : Finset (Fin b.particles))

/-- Cartesian coordinates for the selected labels. -/
abbrev LocalCubeInside := S → Fin 3 → ℝ

/-- Torus coordinates for the remaining labels. -/
abbrev LocalCubeOutside := {i : Fin b.particles // i ∉ S} → Torus b.side

private def localCubeLabelSplit : Configuration b ≃ᵐ
    (S → Torus b.side) × LocalCubeOutside b S :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ Torus b.side) (· ∈ S)

/-- Extract the local Cartesian and exterior torus positions. -/
def localCubeCutChart (X : Configuration b) : LocalCubeInside b S × LocalCubeOutside b S :=
  ((fun i ↦ localTorusPositionLift b.side ((localCubeLabelSplit b S X).1 i)),
    (localCubeLabelSplit b S X).2)

/-- Assemble the original torus configuration from the two groups. -/
def localCubeCutJoin (X : LocalCubeInside b S × LocalCubeOutside b S) : Configuration b :=
  (localCubeLabelSplit b S).symm (fun i ↦ localTorusPositionProject b.side (X.1 i), X.2)

theorem localCubeCutJoin_apply (X : LocalCubeInside b S × LocalCubeOutside b S) (i : Fin b.particles) :
    localCubeCutJoin b S X i =
      if h : i ∈ S then localTorusPositionProject b.side (X.1 ⟨i, h⟩) else X.2 ⟨i, h⟩ := rfl

@[simp] theorem localCubeCutJoin_chart (X : Configuration b) :
    localCubeCutJoin b S (localCubeCutChart b S X) = X := by
  apply (localCubeLabelSplit b S).injective
  simp [localCubeCutJoin, localCubeCutChart]

theorem measurable_localCubeCutJoin : Measurable (localCubeCutJoin b S) := by
  apply (localCubeLabelSplit b S).symm.measurable.comp
  exact (Measurable.of_eval fun i ↦ (continuous_localTorusPositionProject b.side).measurable.comp
    ((measurable_pi_apply i).comp measurable_fst)).prodMk measurable_snd

/-- The local positions all lie in the specified Cartesian set. -/
def localCubeInsideSet (Q : Set (Fin 3 → ℝ)) : Set (LocalCubeInside b S) :=
  univ.pi fun _ ↦ Q

/-- The exterior positions avoid the chosen Cartesian set. -/
def localCubeOutsideSet (Q : Set (Fin 3 → ℝ)) : Set (LocalCubeOutside b S) :=
  univ.pi fun _ ↦ (localTorusPositionLift b.side ⁻¹' Q)ᶜ

/-- The labelled event that exactly `S` occupies the cube. -/
def localCubeTorusCut (Q : Set (Fin 3 → ℝ)) : Set (Configuration b) :=
  localCubeCutChart b S ⁻¹' (localCubeInsideSet b S Q ×ˢ localCubeOutsideSet b S Q)

theorem mem_localCubeTorusCut {Q : Set (Fin 3 → ℝ)} {X : Configuration b} :
    X ∈ localCubeTorusCut b S Q ↔ ∀ i, localTorusPositionLift b.side (X i) ∈ Q ↔ i ∈ S := by
  simp only [localCubeTorusCut, mem_preimage, prodMk_mem_set_prod_eq, localCubeInsideSet,
    localCubeOutsideSet, localCubeCutChart, mem_univ_pi, mem_compl_iff]
  change ((∀ i : S, localTorusPositionLift b.side (X i) ∈ Q) ∧
    ∀ i : {i : Fin b.particles // i ∉ S}, localTorusPositionLift b.side (X i) ∉ Q) ↔ _
  constructor
  · rintro ⟨h₁, h₂⟩ i
    by_cases hi : i ∈ S
    · exact iff_of_true (h₁ ⟨i, hi⟩) hi
    · exact iff_of_false (h₂ ⟨i, hi⟩) hi
  · exact fun h ↦ ⟨fun i ↦ (h i).2 i.property, fun i hQ ↦ i.property ((h i).1 hQ)⟩

/-- The product measure of a labelled cut branch. -/
def localCubeCutMeasure (Q : Set (Fin 3 → ℝ)) :
    Measure (LocalCubeInside b S × LocalCubeOutside b S) :=
  ((volume : Measure (LocalCubeInside b S)).restrict (localCubeInsideSet b S Q)).prod
    ((volume : Measure (LocalCubeOutside b S)).restrict (localCubeOutsideSet b S Q))

private def localCubeFundamentalMeasure : Measure (LocalCubeInside b S) :=
  (volume : Measure (LocalCubeInside b S)).restrict
    (localCubeInsideSet b S (localHalfOpenCube 0 b.side.val))

private theorem measurePreserving_localCubeCutChart_full :
    MeasurePreserving (localCubeCutChart b S) (volume : Measure (Configuration b))
      ((localCubeFundamentalMeasure b S).prod (volume : Measure (LocalCubeOutside b S))) := by
  have hSplit : MeasurePreserving (localCubeLabelSplit b S) (volume : Measure (Configuration b))
      ((volume : Measure (S → Torus b.side)).prod (volume : Measure (LocalCubeOutside b S))) := by
    change MeasurePreserving (localCubeLabelSplit b S) (Measure.pi fun _ ↦ volume)
      ((Measure.pi fun _ : S ↦ volume).prod (Measure.pi fun _ : {i // i ∉ S} ↦ volume))
    unfold localCubeLabelSplit
    have hI : Finset.Subtype.fintype S = Subtype.fintype (· ∈ S) := Subsingleton.elim _ _
    rw [hI]
    exact measurePreserving_piEquivPiSubtypeProd (fun _ : Fin b.particles ↦
      (volume : Measure (Torus b.side))) (· ∈ S)
  have hLift : MeasurePreserving (fun X : S → Torus b.side ↦ fun i ↦ localTorusPositionLift b.side (X i))
      volume (localCubeFundamentalMeasure b S) := by
    change MeasurePreserving _ (Measure.pi fun _ : S ↦ volume)
      ((Measure.pi fun _ : S ↦ (volume : Measure (Fin 3 → ℝ))).restrict _)
    rw [localCubeInsideSet, Measure.restrict_pi_pi]
    exact measurePreserving_pi _ _ (fun _ ↦ measurePreserving_localTorusPositionLift b.side)
  exact (hLift.prod (MeasurePreserving.id _)).comp hSplit

theorem measurableSet_localCubeTorusCut {Q : Set (Fin 3 → ℝ)} (hQ : MeasurableSet Q) :
    MeasurableSet (localCubeTorusCut b S Q) := by
  exact ((MeasurableSet.univ_pi (fun _ ↦ hQ)).prod
    (MeasurableSet.univ_pi (fun _ ↦ (hQ.preimage
      (measurePreserving_localTorusPositionLift b.side).measurable).compl))).preimage
    (measurePreserving_localCubeCutChart_full b S).measurable

/-- The spatial branch has the product of its local and exterior measures. -/
theorem measurePreserving_localCubeCutChart {Q : Set (Fin 3 → ℝ)} (hQ : MeasurableSet Q)
    (hSub : Q ⊆ localHalfOpenCube 0 b.side.val) :
    MeasurePreserving (localCubeCutChart b S)
      ((volume : Measure (Configuration b)).restrict (localCubeTorusCut b S Q))
      (localCubeCutMeasure b S Q) := by
  have hI : MeasurableSet (localCubeInsideSet b S Q) := MeasurableSet.univ_pi fun _ ↦ hQ
  have hO : MeasurableSet (localCubeOutsideSet b S Q) :=
    MeasurableSet.univ_pi fun _ ↦ (hQ.preimage
      (measurePreserving_localTorusPositionLift b.side).measurable).compl
  have h := (measurePreserving_localCubeCutChart_full b S).restrict_preimage (hI.prod hO)
  have hSubset : localCubeInsideSet b S Q ⊆ localCubeInsideSet b S (localHalfOpenCube 0 b.side.val) :=
    fun _ hx ↦ mem_univ_pi.2 (fun i ↦ hSub (mem_univ_pi.1 hx i))
  let : SFinite (localCubeFundamentalMeasure b S) := by
    unfold localCubeFundamentalMeasure
    infer_instance
  rw [← Measure.prod_restrict, localCubeFundamentalMeasure, Measure.restrict_restrict_of_subset hSubset] at h
  exact h

theorem measurePreserving_localCubeCutJoin {Q : Set (Fin 3 → ℝ)} (hQ : MeasurableSet Q)
    (hSub : Q ⊆ localHalfOpenCube 0 b.side.val) :
    MeasurePreserving (localCubeCutJoin b S) (localCubeCutMeasure b S Q)
      ((volume : Measure (Configuration b)).restrict (localCubeTorusCut b S Q)) := by
  have hC := measurePreserving_localCubeCutChart b S hQ hSub
  refine ⟨measurable_localCubeCutJoin b S, ?_⟩
  rw [← hC.map_eq, Measure.map_map (measurable_localCubeCutJoin b S) hC.measurable,
    show localCubeCutJoin b S ∘ localCubeCutChart b S = id from funext (localCubeCutJoin_chart b S),
    Measure.map_id]

/-- Square-integrable waves on the product branch. -/
abbrev LocalCubeCutL2 (Q : Set (Fin 3 → ℝ)) := Lp ℂ 2 (localCubeCutMeasure b S Q)

variable {Q : Set (Fin 3 → ℝ)} (hQ : MeasurableSet Q)
  (hSub : Q ⊆ localHalfOpenCube 0 b.side.val)

include hQ hSub in
private theorem memLp_localCubeCutPullback (u : ConfigurationL2 b) :
    MemLp ((u : Configuration b → ℂ) ∘ localCubeCutJoin b S) 2 (localCubeCutMeasure b S Q) :=
  ((Lp.memLp u).mono_measure Measure.restrict_le_self).comp_measurePreserving
    (measurePreserving_localCubeCutJoin b S hQ hSub)

private def localCubeCutPullback (u : ConfigurationL2 b) : LocalCubeCutL2 b S Q :=
  (memLp_localCubeCutPullback b S hQ hSub u).toLp _

private theorem ae_localCubeCutPullback (u : ConfigurationL2 b) :
    localCubeCutPullback b S hQ hSub u =ᵐ[localCubeCutMeasure b S Q]
      (u : Configuration b → ℂ) ∘ localCubeCutJoin b S :=
  (memLp_localCubeCutPullback b S hQ hSub u).coeFn_toLp

private theorem norm_localCubeCutPullback_sq (u : ConfigurationL2 b) :
    ‖localCubeCutPullback b S hQ hSub u‖ ^ 2 = ∫ X in localCubeTorusCut b S Q, ‖u X‖ ^ 2 := by
  rw [localCubeCutPullback, norm_toLp_complex_sq]
  let h := measurePreserving_localCubeCutJoin b S hQ hSub
  have hLp : MemLp (u : Configuration b → ℂ) 2 (volume.restrict (localCubeTorusCut b S Q)) :=
    (Lp.memLp u).mono_measure Measure.restrict_le_self
  have hMeas := (hLp.integrable_norm_pow (by norm_num)).aestronglyMeasurable
  have hMap : AEStronglyMeasurable (fun X ↦ ‖u X‖ ^ 2) (Measure.map (localCubeCutJoin b S)
      (localCubeCutMeasure b S Q)) := h.map_eq.symm ▸ hMeas
  rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable hMap).symm

/-- Restrict a wave to its product branch. This contracts the global `L²` norm. -/
def localCubeCutRestrict : ConfigurationL2 b →L[ℂ] LocalCubeCutL2 b S Q :=
  ({ toFun := localCubeCutPullback b S hQ hSub
     map_add' := by
       intro u v
       let h := measurePreserving_localCubeCutJoin b S hQ hSub
       apply Lp.ext
       filter_upwards [ae_localCubeCutPullback b S hQ hSub (u + v),
         ae_localCubeCutPullback b S hQ hSub u, ae_localCubeCutPullback b S hQ hSub v,
         h.quasiMeasurePreserving.tendsto_ae.eventually (ae_restrict_of_ae (Lp.coeFn_add u v)),
         Lp.coeFn_add (localCubeCutPullback b S hQ hSub u) (localCubeCutPullback b S hQ hSub v)]
         with z h₁ h₂ h₃ h₄ h₅
       exact h₁.trans (h₄.trans ((congrArg₂ (· + ·) h₂ h₃).symm.trans h₅.symm))
     map_smul' := by
       intro c u
       let h := measurePreserving_localCubeCutJoin b S hQ hSub
       apply Lp.ext
       filter_upwards [ae_localCubeCutPullback b S hQ hSub (c • u), ae_localCubeCutPullback b S hQ hSub u,
         h.quasiMeasurePreserving.tendsto_ae.eventually (ae_restrict_of_ae (Lp.coeFn_smul c u)),
         Lp.coeFn_smul c (localCubeCutPullback b S hQ hSub u)] with z h₁ h₂ h₃ h₄
       exact h₁.trans (h₃.trans ((congrArg (c • ·) h₂).symm.trans h₄.symm)) } :
      ConfigurationL2 b →ₗ[ℂ] LocalCubeCutL2 b S Q).mkContinuous 1 (by
    intro u
    change ‖localCubeCutPullback b S hQ hSub u‖ ≤ 1 * ‖u‖
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_localCubeCutPullback_sq]
    have h := Lp.memLp u
    have hI : Integrable (fun X ↦ ‖u X‖ ^ 2) := h.integrable_norm_pow (by norm_num)
    have hn : ‖u‖ ^ 2 = ∫ X, ‖u X‖ ^ 2 :=
      (congrArg (fun f ↦ ‖f‖ ^ 2) (Lp.toLp_coeFn u h).symm).trans (norm_toLp_complex_sq h)
    rw [hn]
    exact setIntegral_le_integral hI (Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _)))

theorem ae_localCubeCutRestrict (u : ConfigurationL2 b) :
    localCubeCutRestrict b S hQ hSub u =ᵐ[localCubeCutMeasure b S Q]
      (u : Configuration b → ℂ) ∘ localCubeCutJoin b S :=
  ae_localCubeCutPullback b S hQ hSub u

/-- The branch squared norm is exactly the mass of the labelled cut event. -/
theorem norm_localCubeCutRestrict_sq (u : ConfigurationL2 b) :
    ‖localCubeCutRestrict b S hQ hSub u‖ ^ 2 = ∫ X in localCubeTorusCut b S Q, ‖u X‖ ^ 2 :=
  norm_localCubeCutPullback_sq b S hQ hSub u

/-- The labels lying in the Cartesian set of a spatial cut. -/
def localCubeCutLabels (X : Configuration b) : Finset (Fin b.particles) :=
  open Classical in Finset.univ.filter (fun i ↦ localTorusPositionLift b.side (X i) ∈ Q)

private theorem mem_localCubeTorusCut_iff_labels (X : Configuration b) :
    X ∈ localCubeTorusCut b S Q ↔ S = localCubeCutLabels b (Q := Q) X := by
  rw [mem_localCubeTorusCut, Finset.ext_iff]
  simp only [localCubeCutLabels, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h i ↦ (h i).symm, fun h i ↦ (h i).symm⟩

include hQ in
/-- A function of the selected labels can be integrated by summing over the cut branches. -/
theorem sum_setIntegral_localCubeTorusCut (A : Finset (Fin b.particles) → ℝ)
    {f : Configuration b → ℝ} (hf : Integrable f) :
    (∑ S : Finset (Fin b.particles), A S * ∫ X in localCubeTorusCut b S Q, f X) =
      ∫ X, A (localCubeCutLabels b (Q := Q) X) * f X := by
  classical
  simp_rw [← integral_indicator (measurableSet_localCubeTorusCut b _ hQ), ← integral_const_mul]
  rw [← integral_finsetSum _ (fun S _ ↦ (hf.indicator
    (measurableSet_localCubeTorusCut b S hQ)).const_mul _)]
  congr 1
  funext X
  rw [Finset.sum_eq_single (localCubeCutLabels b (Q := Q) X)]
  · rw [indicator_of_mem ((mem_localCubeTorusCut_iff_labels b _ X).2 rfl)]
  · intro S _ hne
    rw [indicator_of_notMem (fun hm ↦ hne ((mem_localCubeTorusCut_iff_labels b S X).1 hm)), mul_zero]
  · simp

/-- The spatial branches partition the total squared norm. -/
theorem sum_norm_localCubeCutRestrict_sq (u : ConfigurationL2 b) :
    (∑ S : Finset (Fin b.particles), ‖localCubeCutRestrict b S hQ hSub u‖ ^ 2) = ‖u‖ ^ 2 := by
  simp_rw [norm_localCubeCutRestrict_sq]
  have h := Lp.memLp u
  have hI : Integrable (fun X ↦ ‖u X‖ ^ 2) := h.integrable_norm_pow (by norm_num)
  calc
    _ = ∫ X, ‖u X‖ ^ 2 := by
      simpa only [one_mul] using sum_setIntegral_localCubeTorusCut b hQ (fun _ ↦ 1) hI
    _ = ‖u‖ ^ 2 := (norm_toLp_complex_sq h).symm.trans (congrArg (fun f ↦ ‖f‖ ^ 2) (Lp.toLp_coeFn u h))

/-- Summing branches that retain a given label computes its mass in the cube. -/
theorem sum_norm_localCubeCutRestrict_sq_of_label (u : ConfigurationL2 b) (i : Fin b.particles) :
    (∑ S : Finset (Fin b.particles), if i ∈ S then ‖localCubeCutRestrict b S hQ hSub u‖ ^ 2 else 0) =
      ∫ X in {X | localTorusPositionLift b.side (X i) ∈ Q}, ‖u X‖ ^ 2 := by
  classical
  let R : Set (Configuration b) := {X | localTorusPositionLift b.side (X i) ∈ Q}
  have hR : MeasurableSet R := hQ.preimage
    ((measurePreserving_localTorusPositionLift b.side).measurable.comp (measurable_pi_apply i))
  have hI : Integrable (fun X ↦ ‖u X‖ ^ 2) := (Lp.memLp u).integrable_norm_pow (by norm_num)
  simp_rw [norm_localCubeCutRestrict_sq]
  rw [← integral_indicator hR]
  have h := sum_setIntegral_localCubeTorusCut b hQ (fun S ↦ if i ∈ S then 1 else 0) hI
  convert h using 1
  · refine Finset.sum_congr rfl (fun S _ ↦ ?_)
    by_cases hi : i ∈ S <;> simp [hi]
  · congr 1
    funext X
    by_cases hX : X ∈ R
    · rw [indicator_of_mem hX]
      have hi : i ∈ localCubeCutLabels b (Q := Q) X := Finset.mem_filter.2 ⟨Finset.mem_univ _, hX⟩
      simp [hi]
    · rw [indicator_of_notMem hX]
      have hi : i ∉ localCubeCutLabels b (Q := Q) X := fun h ↦ hX ((Finset.mem_filter.1 h).2)
      simp [hi]

end

end BoseEinstein
