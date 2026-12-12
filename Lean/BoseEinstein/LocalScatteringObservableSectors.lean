import BoseEinstein.LocalScatteringObservable

/-!
# Isolated shell tests on position sectors

The exclusion set gives the forbidden positions around the selected partner.
The first coordinate of the shell kernel is the distinguished position.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal NNReal InnerProductSpace ComplexConjugate Topology

noncomputable section

variable {X ι : Type*} [MeasurableSpace X]

abbrev shellConfigurationMeasure (μ : Measure X) (ι : Type*) [Fintype ι] :
    Measure (ι → X) := Measure.pi (fun _ ↦ μ)

/-- The position of one label and the rest of a finite configuration. -/
def splitShellConfiguration (i : ι) : (ι → X) ≃ᵐ X × ({k : ι // k ≠ i} → X) where
  toEquiv := Equiv.funSplitAt i X
  measurable_toFun := (measurable_pi_apply i).prodMk
    (measurable_pi_iff.mpr (fun j ↦ measurable_pi_apply j.val))
  measurable_invFun := measurable_pi_iff.mpr (fun j ↦ by
    by_cases hj : j = i
    · subst j
      simpa only [Equiv.funSplitAt_symm_apply, dite_true] using
        (measurable_fst : Measurable (Prod.fst : X × ({k : ι // k ≠ i} → X) → X))
    · simpa only [Equiv.funSplitAt_symm_apply, dite_eq_right hj, Function.comp_def] using
        ((measurable_pi_apply (⟨j, hj⟩ : {k : ι // k ≠ i})).comp measurable_snd :
          Measurable (fun p : X × ({k : ι // k ≠ i} → X) ↦ p.2 ⟨j, hj⟩)))

@[simp] theorem mergeShellConfiguration_root (i : ι) (x : X) (Y : {k : ι // k ≠ i} → X) :
    (splitShellConfiguration i).symm (x, Y) i = x := by
  change ((splitShellConfiguration i) ((splitShellConfiguration i).symm (x, Y))).1 = x
  rw [MeasurableEquiv.apply_symm_apply]

@[simp] theorem mergeShellConfiguration_bath (i : ι) (x : X) (Y : {k : ι // k ≠ i} → X)
    (j : {k : ι // k ≠ i}) : (splitShellConfiguration i).symm (x, Y) j = Y j := by
  change ((splitShellConfiguration i) ((splitShellConfiguration i).symm (x, Y))).2 j = Y j
  rw [MeasurableEquiv.apply_symm_apply]

theorem measurePreserving_splitShellConfiguration [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (i : ι) :
    MeasurePreserving (splitShellConfiguration (X := X) i) (shellConfigurationMeasure μ ι)
      (μ.prod (shellConfigurationMeasure μ {k : ι // k ≠ i})) := by
  let _ : Unique {k : ι // k = i} :=
    ⟨⟨⟨i, rfl⟩⟩, fun j ↦ Subtype.ext j.property⟩
  let _ : Fintype {k : ι // k = i} := Subtype.fintype (· = i)
  let ν := shellConfigurationMeasure μ {k : ι // k ≠ i}
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ X) (· = i)
  have hE : MeasurePreserving e (shellConfigurationMeasure μ ι)
      ((Measure.pi (fun _ : {k : ι // k = i} ↦ μ)).prod ν) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ μ) (· = i)
  have h := (measurePreserving_funUnique μ {k : ι // k = i}).prod (MeasurePreserving.id ν)
  have hP : (Measure.pi (fun _ : {k : ι // k = i} ↦ μ)) =
      @Measure.pi {k : ι // k = i} (fun _ ↦ X) Unique.fintype _ (fun _ ↦ μ) :=
    congrArg (fun F ↦ @Measure.pi {k : ι // k = i} (fun _ ↦ X) F _ (fun _ ↦ μ))
      (Subsingleton.elim _ _)
  rw [hP] at hE
  exact h.comp hE

/-- The selected label belongs to the center window and has no forbidden neighbor. -/
def isolatedShellConfigurations (Q : Set X) (D : Set (X × X)) (j : ι) : Set (ι → X) :=
  {Y | Y j ∈ Q ∧ ∀ k : {k : ι // k ≠ j}, (Y j, Y k) ∉ D}

theorem measurableSet_isolatedShellConfigurations [Fintype ι] {Q : Set X} {D : Set (X × X)}
    (hQ : MeasurableSet Q) (hD : MeasurableSet D) (j : ι) :
    MeasurableSet (isolatedShellConfigurations Q D j) := by
  have hEq : isolatedShellConfigurations Q D j = ((fun Y : ι → X ↦ Y j) ⁻¹' Q ∩
      ⋂ k : {k : ι // k ≠ j}, (fun Y : ι → X ↦ (Y j, Y k)) ⁻¹' Dᶜ) := by
    ext Y
    simp [isolatedShellConfigurations]
  rw [hEq]
  exact (hQ.preimage (measurable_pi_apply j)).inter (MeasurableSet.iInter fun k ↦
    hD.compl.preimage ((measurable_pi_apply j).prodMk (measurable_pi_apply k.val)))

/-- The shell row for a selected partner, zero when the isolation test fails. -/
def isolatedShellRow (K : X × X → ℂ) (Q : Set X) (D : Set (X × X)) (j : ι)
    (p : X × (ι → X)) : ℂ :=
  if p.2 ∈ isolatedShellConfigurations Q D j then K (p.1, p.2 j) else 0

theorem measurable_isolatedShellRow [Fintype ι] {K : X × X → ℂ}
    {Q : Set X} {D : Set (X × X)} (hK : Measurable K)
    (hQ : MeasurableSet Q) (hD : MeasurableSet D) (j : ι) :
    Measurable (isolatedShellRow K Q D j) :=
  Measurable.ite ((measurableSet_isolatedShellConfigurations hQ hD j).preimage measurable_snd)
    (hK.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))) measurable_const

theorem isolatedShellRow_bound {μ : Measure X} {K : X × X → ℂ} {C : ℝ≥0}
    (hC : ∀ y, (∫⁻ x, ‖K (x, y)‖ₑ ^ 2 ∂μ) ≤ (C : ℝ≥0∞) ^ 2)
    (Q : Set X) (D : Set (X × X)) (j : ι) (Y : ι → X) :
    (∫⁻ x, ‖isolatedShellRow K Q D j (x, Y)‖ₑ ^ 2 ∂μ) ≤ (C : ℝ≥0∞) ^ 2 := by
  by_cases hY : Y ∈ isolatedShellConfigurations Q D j
  · simpa only [isolatedShellRow, ite_eq_left hY] using hC (Y j)
  · simp [isolatedShellRow, hY]

omit [MeasurableSpace X] in
/-- Exterior labels cannot decide isolation when the forbidden neighbors of
every center in the window lie in the local region. -/
theorem isolatedShellConfigurations_iff_local {Q R : Set X} {D : Set (X × X)}
    (hD : ∀ y ∈ Q, ∀ z, (y, z) ∈ D → z ∈ R) (j : ι) (Y : ι → X) :
    Y ∈ isolatedShellConfigurations Q D j ↔
      Y j ∈ Q ∧ ∀ k : {k : ι // k ≠ j}, Y k ∈ R → (Y j, Y k) ∉ D := by
  constructor
  · rintro ⟨hQ, hY⟩
    exact ⟨hQ, fun k _ ↦ hY k⟩
  · rintro ⟨hQ, hY⟩
    exact ⟨hQ, fun k hNear ↦ hY k (hD (Y j) hQ (Y k) hNear) hNear⟩

/-- A shell supported in the local region only integrates the distinguished
coordinate over that region. -/
theorem shellFibreAmplitude_isolatedShellRow_eq_setIntegral {μ : Measure X}
    {K : X × X → ℂ} {Q R : Set X} {D : Set (X × X)}
    (hR : MeasurableSet R) (hK : ∀ y ∈ Q, ∀ x ∉ R, K (x, y) = 0)
    (j : ι) (f : X × (ι → X) → ℂ) (Y : ι → X) :
    shellFibreAmplitude (μ := μ) (isolatedShellRow K Q D j) f Y =
      ∫ x in R, conj (isolatedShellRow K Q D j (x, Y)) * f (x, Y) ∂μ := by
  rw [shellFibreAmplitude, ← integral_indicator hR]
  apply congrArg (fun g : X → ℂ ↦ ∫ x, g x ∂μ)
  funext x
  by_cases hx : x ∈ R
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    by_cases hY : Y ∈ isolatedShellConfigurations Q D j
    · simp [isolatedShellRow, hY, hK (Y j) hY.1 x hx]
    · simp [isolatedShellRow, hY]

variable [Fintype ι] (μ : Measure X) [IsFiniteMeasure μ]
  (K : X × X → ℂ) (Q : Set X) (D : Set (X × X))
  (hK : Measurable K) (hQ : MeasurableSet Q) (hD : MeasurableSet D)
  (C : ℝ≥0) (hC : ∀ y, (∫⁻ x, ‖K (x, y)‖ₑ ^ 2 ∂μ) ≤ (C : ℝ≥0∞) ^ 2)

/-- The shell amplitude for an ordered distinguished label and partner. -/
def isolatedShellPairOperator (i : ι) (j : {k : ι // k ≠ i}) :
    Lp ℂ 2 (shellConfigurationMeasure μ ι) →L[ℂ]
      Lp ℂ 2 (shellConfigurationMeasure μ {k : ι // k ≠ i}) :=
  let e := splitShellConfiguration (X := X) i
  let U := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ e.symm
    ((measurePreserving_splitShellConfiguration μ i).symm e)
  (shellFibreOperator (isolatedShellRow K Q D j) (measurable_isolatedShellRow hK hQ hD j)
    C (isolatedShellRow_bound hC Q D j)).comp U.toContinuousLinearMap

theorem norm_isolatedShellPairOperator_le (i : ι) (j : {k : ι // k ≠ i}) :
    ‖isolatedShellPairOperator μ K Q D hK hQ hD C hC i j‖ ≤ (C : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg
  intro f
  let e := splitShellConfiguration (X := X) i
  let U := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ e.symm
    ((measurePreserving_splitShellConfiguration μ i).symm e)
  let T := shellFibreOperator (ν := shellConfigurationMeasure μ {k : ι // k ≠ i})
    (isolatedShellRow K Q D j) (measurable_isolatedShellRow hK hQ hD j)
    C (isolatedShellRow_bound hC Q D j)
  change ‖T (U f)‖ ≤ (C : ℝ) * ‖f‖
  rw [← U.norm_map f]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (norm_shellFibreOperator_le _ _ _ _) (norm_nonneg _))

theorem isolatedShellPairOperator_ae {i : ι} (j : {k : ι // k ≠ i})
    (f : Lp ℂ 2 (shellConfigurationMeasure μ ι)) :
    isolatedShellPairOperator μ K Q D hK hQ hD C hC i j f
      =ᵐ[shellConfigurationMeasure μ {k : ι // k ≠ i}]
        fun Y ↦ shellFibreAmplitude (μ := μ) (isolatedShellRow K Q D j)
          (fun p ↦ f ((splitShellConfiguration i).symm p)) Y := by
  let e := splitShellConfiguration (X := X) i
  let hPres := (measurePreserving_splitShellConfiguration μ i).symm e
  let U := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ e.symm hPres
  have hEq := Lp.coeFn_compMeasurePreserving f hPres
  filter_upwards [shellFibreOperator_ae (isolatedShellRow K Q D j)
    (measurable_isolatedShellRow hK hQ hD j) C (isolatedShellRow_bound hC Q D j) (U f),
    ae_shellFibre hEq] with Y hT hY
  change shellFibreOperator (isolatedShellRow K Q D j)
    (measurable_isolatedShellRow hK hQ hD j) C (isolatedShellRow_bound hC Q D j) (U f) Y = _
  rw [hT]
  exact integral_congr_ae (hY.mono fun _ hx ↦ congrArg (_ * ·) hx)

/-- The sector operator whose quadratic form is the ordered sum of squared amplitudes. -/
def isolatedShellSectorOperator :
    Lp ℂ 2 (shellConfigurationMeasure μ ι) →L[ℂ] Lp ℂ 2 (shellConfigurationMeasure μ ι) :=
  ∑ i : ι, ∑ j : {k : ι // k ≠ i},
    let T := isolatedShellPairOperator μ K Q D hK hQ hD C hC i j
    T.adjoint.comp T

theorem norm_isolatedShellSectorOperator_le :
    ‖isolatedShellSectorOperator (ι := ι) μ K Q D hK hQ hD C hC‖ ≤
      (Fintype.card ι : ℝ) * (Fintype.card ι - 1 : ℕ) * (C : ℝ) ^ 2 := by
  unfold isolatedShellSectorOperator
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : ι, ∑ _j : {k : ι // k ≠ i}, (C : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun j _ ↦ ?_
      let T := isolatedShellPairOperator μ K Q D hK hQ hD C hC i j
      have hT := norm_isolatedShellPairOperator_le μ K Q D hK hQ hD C hC i j
      rw [pow_two]
      exact (ContinuousLinearMap.opNorm_comp_le T.adjoint T).trans
        (by simpa only [ContinuousLinearMap.adjoint.norm_map] using
          mul_le_mul hT hT (norm_nonneg T) C.coe_nonneg)
    _ = _ := by
      have hcard (i : ι) : Fintype.card {k : ι // k ≠ i} = Fintype.card ι - 1 := by
        simp
      simp [hcard, mul_assoc]

theorem isolatedShellSectorOperator_quadratic (f : Lp ℂ 2 (shellConfigurationMeasure μ ι)) :
    (⟪f, isolatedShellSectorOperator μ K Q D hK hQ hD C hC f⟫_ℂ).re =
      ∑ i : ι, ∑ j : {k : ι // k ≠ i},
        ‖isolatedShellPairOperator μ K Q D hK hQ hD C hC i j f‖ ^ 2 := by
  simp only [isolatedShellSectorOperator, sum_apply, inner_sum,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  simp [Complex.re_sum, pow_two, Complex.mul_re]

end
end BoseEinstein
