import BoseEinstein.LocalScatteringObservableSectors

/-!
# Relabelling isolated shell sector operators
-/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped Classical ENNReal NNReal InnerProductSpace ComplexConjugate

noncomputable section

variable {X I J : Type*} [MeasurableSpace X]

private def shellBathLabelEquiv (e : I ≃ J) (i : I) : {k : I // k ≠ i} ≃ {k : J // k ≠ e i} :=
  e.subtypeEquiv (fun _ ↦ not_congr e.injective.eq_iff.symm)

private theorem piCongrLeft_shell_apply (e : I ≃ J) (Y : I → X) (i : I) :
    MeasurableEquiv.piCongrLeft (fun _ ↦ X) e Y (e i) = Y i := Equiv.piCongrLeft_apply_apply _ _ _ _

/-- Relabelling the product configuration preserves its wave norm. -/
def shellConfigurationReindex [Fintype I] [Fintype J] (μ : Measure X) [IsFiniteMeasure μ] (e : I ≃ J) :
    Lp ℂ 2 (shellConfigurationMeasure μ J) →ₗᵢ[ℂ] Lp ℂ 2 (shellConfigurationMeasure μ I) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_piCongrLeft (fun _ : J ↦ μ) e)

private theorem mergeShellConfiguration_piCongrLeft (e : I ≃ J) (i : I) (x : X)
    (Y : {k : I // k ≠ i} → X) :
    MeasurableEquiv.piCongrLeft (fun _ ↦ X) e ((splitShellConfiguration i).symm (x, Y)) =
      (splitShellConfiguration (e i)).symm
        (x, MeasurableEquiv.piCongrLeft (fun _ ↦ X) (shellBathLabelEquiv e i) Y) := by
  funext q
  obtain ⟨k, rfl⟩ := e.surjective q
  rw [piCongrLeft_shell_apply]
  by_cases hk : k = i
  · subst k
    rw [mergeShellConfiguration_root, mergeShellConfiguration_root]
  · change (splitShellConfiguration i).symm (x, Y) (⟨k, hk⟩ : {r : I // r ≠ i}).val =
      (splitShellConfiguration (e i)).symm (x, _) (shellBathLabelEquiv e i ⟨k, hk⟩).val
    rw [mergeShellConfiguration_bath, mergeShellConfiguration_bath, piCongrLeft_shell_apply]

private theorem isolatedShellRow_piCongrLeft (e : I ≃ J) (i : I) (j : {k : I // k ≠ i})
    (K : X × X → ℂ) (Q : Set X) (D : Set (X × X)) (x : X) (Y : {k : I // k ≠ i} → X) :
    isolatedShellRow K Q D (shellBathLabelEquiv e i j)
      (x, MeasurableEquiv.piCongrLeft (fun _ ↦ X) (shellBathLabelEquiv e i) Y) =
      isolatedShellRow K Q D j (x, Y) := by
  let b := shellBathLabelEquiv e i
  let Z := MeasurableEquiv.piCongrLeft (fun _ ↦ X) b Y
  have hZ (k : {k : I // k ≠ i}) : Z (b k) = Y k := piCongrLeft_shell_apply b Y k
  have hIso : Z ∈ isolatedShellConfigurations Q D (b j) ↔ Y ∈ isolatedShellConfigurations Q D j := by
    refine ⟨fun h ↦ ⟨by simpa only [hZ] using h.1, fun k ↦ ?_⟩,
      fun h ↦ ⟨by simpa only [hZ] using h.1, fun k ↦ ?_⟩⟩
    · have hne : b k.val ≠ b j := fun he ↦ k.property (b.injective he)
      simpa only [hZ] using h.2 ⟨b k.val, hne⟩
    · obtain ⟨a, ha⟩ := b.surjective k.val
      have hne : a ≠ j := fun he ↦ k.property (ha.symm.trans (congrArg b he))
      simpa only [← ha, hZ] using h.2 ⟨a, hne⟩
  change (if Z ∈ isolatedShellConfigurations Q D (b j) then K (x, Z (b j)) else 0) =
    if Y ∈ isolatedShellConfigurations Q D j then K (x, Y j) else 0
  rw [hIso, hZ]

variable [Fintype I] [Fintype J] (μ : Measure X) [IsFiniteMeasure μ]
  (K : X × X → ℂ) (Q : Set X) (D : Set (X × X))
  (hK : Measurable K) (hQ : MeasurableSet Q) (hD : MeasurableSet D)
  (C : ℝ≥0) (hC : ∀ y, (∫⁻ x, ‖K (x, y)‖ₑ ^ 2 ∂μ) ≤ (C : ℝ≥0∞) ^ 2)

set_option maxHeartbeats 850000 in
/-- The shell-pair operator commutes with finite label reindexing. -/
theorem isolatedShellPairOperator_reindex (e : I ≃ J) (i : I) (j : {k : I // k ≠ i})
    (f : Lp ℂ 2 (shellConfigurationMeasure μ J)) :
    isolatedShellPairOperator μ K Q D hK hQ hD C hC i j (shellConfigurationReindex μ e f) =
      shellConfigurationReindex μ (shellBathLabelEquiv e i)
        (isolatedShellPairOperator μ K Q D hK hQ hD C hC (e i) (shellBathLabelEquiv e i j) f) := by
  let b := shellBathLabelEquiv e i
  let hp := measurePreserving_piCongrLeft (fun _ : J ↦ μ) e
  let hb := measurePreserving_piCongrLeft (fun _ : {k : J // k ≠ e i} ↦ μ) b
  let g := shellConfigurationReindex μ e f
  let t := isolatedShellPairOperator μ K Q D hK hQ hD C hC (e i) (b j) f
  have hG := Lp.coeFn_compMeasurePreserving f hp
  have hT := Lp.coeFn_compMeasurePreserving t hb
  have hF := ae_shellFibre
    (((measurePreserving_splitShellConfiguration μ i).symm (splitShellConfiguration i)).quasiMeasurePreserving.ae hG)
  have hR := hb.quasiMeasurePreserving.ae (isolatedShellPairOperator_ae μ K Q D hK hQ hD C hC (b j) f)
  apply Lp.ext
  filter_upwards [isolatedShellPairOperator_ae μ K Q D hK hQ hD C hC j g, hT, hR, hF] with Y hL hT hR hF
  change isolatedShellPairOperator μ K Q D hK hQ hD C hC i j g Y = shellConfigurationReindex μ b t Y
  rw [hL]
  have hT' : shellConfigurationReindex μ b t Y = t (MeasurableEquiv.piCongrLeft (fun _ ↦ X) b Y) := hT
  rw [hT', show t (MeasurableEquiv.piCongrLeft (fun _ ↦ X) b Y) = _ from hR]
  unfold shellFibreAmplitude
  apply integral_congr_ae
  filter_upwards [hF] with x hx
  change g ((splitShellConfiguration i).symm (x, Y)) =
    f (MeasurableEquiv.piCongrLeft (fun _ ↦ X) e ((splitShellConfiguration i).symm (x, Y))) at hx
  rw [hx, mergeShellConfiguration_piCongrLeft, isolatedShellRow_piCongrLeft]

/-- The ordered-pair quadratic form is unchanged by relabelling. -/
theorem isolatedShellSectorOperator_quadratic_reindex (e : I ≃ J)
    (f : Lp ℂ 2 (shellConfigurationMeasure μ J)) :
    (⟪shellConfigurationReindex μ e f,
      isolatedShellSectorOperator μ K Q D hK hQ hD C hC (shellConfigurationReindex μ e f)⟫_ℂ).re =
      (⟪f, isolatedShellSectorOperator μ K Q D hK hQ hD C hC f⟫_ℂ).re := by
  rw [isolatedShellSectorOperator_quadratic, isolatedShellSectorOperator_quadratic]
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  refine Fintype.sum_equiv (shellBathLabelEquiv e i) _ _ fun j ↦ ?_
  rw [isolatedShellPairOperator_reindex, LinearIsometry.norm_map]

end
end BoseEinstein
