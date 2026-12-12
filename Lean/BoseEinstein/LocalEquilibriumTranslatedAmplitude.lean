import BoseEinstein.HusimiWeylRadial
import BoseEinstein.LocalStateIdentificationMeasure
import BoseEinstein.LocalCellCubes
import BoseEinstein.LocalStateWeylProbeEmbedding
import BoseEinstein.SharpLocalScatteringLimit
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Projective

/-!
# Translated probes and the common condensate amplitude law

The local Weyl limit is invariant under translation of its spatial probe.
Its values on scalar multiples of any probe with nonzero spatial integral
also determine the law of the constant amplitude.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

noncomputable section

/-- Translate a probe by moving its support by `y`. -/
def translateLocalWeylProbe (y : Position) (f : Position → ℂ) : Position → ℂ :=
  fun x ↦ f (x - y)

/-- The translated probe has the physical momentum phase of the translation. -/
theorem thermalFourierAmplitude_translateLocalWeylProbe (y : Position) (f : Position → ℂ)
    (p : Fin 3 → ℝ) :
    thermalFourierAmplitude (translateLocalWeylProbe y f) p =
      Complex.exp ((↑(-⟪y, WithLp.toLp 2 p⟫_ℝ) : ℂ) * Complex.I) * thermalFourierAmplitude f p := by
  rw [thermalFourierAmplitude_eq, thermalFourierAmplitude_eq, ← integral_const_mul]
  let g (x : Position) := Complex.exp ((↑(-⟪x, WithLp.toLp 2 p⟫_ℝ) : ℂ) * Complex.I) •
    translateLocalWeylProbe y f x
  change (∫ x, g x) = _
  rw [← integral_add_right_eq_self g y]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  simp only [g, translateLocalWeylProbe, add_sub_cancel_right, inner_add_left, neg_add_rev,
    Complex.ofReal_add, add_mul, Complex.exp_add, smul_eq_mul]
  rw [mul_assoc]

/-- Translations preserve the Fourier power spectrum at every momentum. -/
theorem norm_thermalFourierAmplitude_translateLocalWeylProbe (y : Position) (f : Position → ℂ)
    (p : Fin 3 → ℝ) :
    ‖thermalFourierAmplitude (translateLocalWeylProbe y f) p‖ = ‖thermalFourierAmplitude f p‖ := by
  rw [thermalFourierAmplitude_translateLocalWeylProbe, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

open private planeWave_conj_project_center from BoseEinstein.LocalStateWeylProbeEmbedding

/-- At finite volume the translated probe acquires the torus momentum
character with the same physical normalization as the Husimi phase test. -/
theorem weylProbeCoefficient_translateLocalWeylProbe (L : SideLength) (y : Position)
    (f : Position → ℂ) (k : Mode) :
    weylProbeCoefficient L (translateLocalWeylProbe y f) k =
      UnitAddTorus.mFourier (-k) (fun j ↦ circleToUnit L (torusProjectLocalPosition L 0 y j)) *
        weylProbeCoefficient L f k := by
  let c : ℂ := ((Real.sqrt (L.val ^ 3))⁻¹ : ℝ)
  let p := momentumGridPoint (thermalMomentumMesh L) k
  let x := torusProjectLocalPosition L 0 y
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr
    (inv_ne_zero (Real.sqrt_pos.2 (pow_pos L.property _)).ne')
  have hPhase : Complex.exp ((↑(-⟪y, WithLp.toLp 2 p⟫_ℝ) : ℂ) * Complex.I) =
      UnitAddTorus.mFourier (-k) (fun j ↦ circleToUnit L (x j)) := by
    apply mul_left_cancel₀ hc
    rw [← planeWave_conj_project_center L k y]
    change conj ((((Real.sqrt (L.val ^ 3) : ℝ) : ℂ)⁻¹) * physicalMomentumCharacter L k x) = _
    rw [map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv,
      physicalMomentumCharacter_eq_unit, UnitAddTorus.mFourier_neg]
  rw [weylProbeCoefficient, weylProbeCoefficient, thermalFourierAmplitude_translateLocalWeylProbe,
    hPhase, mul_left_comm]

private theorem mFourier_add_position (k : Mode) (x y : UnitAddTorus (Fin 3)) :
    UnitAddTorus.mFourier k (x + y) = UnitAddTorus.mFourier k x * UnitAddTorus.mFourier k y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, zsmul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

/-- Integrating the physical Husimi phase over spatial translations makes it
exactly invariant under translations of its probe, on every outcome. -/
theorem physicalWeylSpatialAverage_translateLocalWeylProbe {I : Type*} [Fintype I]
    (L : SideLength) (r R : ℝ) (lo : I → Mode) (y : Position) (f : Position → ℂ) :
    physicalWeylSpatialAverage L r R lo (translateLocalWeylProbe y f) =
      physicalWeylSpatialAverage L r R lo f := by
  let x₀ : UnitAddTorus (Fin 3) := fun j ↦ circleToUnit L (torusProjectLocalPosition L 0 y j)
  let A (i : I) := weylProbeCoefficient L f (lo i)
  let B (j : thermalAnnulusModes L r R) := weylProbeCoefficient L f j
  let _ : weylSpatialHaar.IsAddRightInvariant := by
    unfold weylSpatialHaar
    infer_instance
  funext z
  change (∫ x, weylSpatialTest lo Subtype.val
    (fun i ↦ weylProbeCoefficient L (translateLocalWeylProbe y f) (lo i))
    (fun j : thermalAnnulusModes L r R ↦ weylProbeCoefficient L (translateLocalWeylProbe y f) j)
    z x ∂weylSpatialHaar) = ∫ x, weylSpatialTest lo Subtype.val A B z x ∂weylSpatialHaar
  rw [← integral_add_right_eq_self (weylSpatialTest lo Subtype.val A B z) x₀ (μ := weylSpatialHaar)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have hPoint (k : Mode) (w : ℂ) :
      conj w * weylProbeCoefficient L (translateLocalWeylProbe y f) k * UnitAddTorus.mFourier (-k) x =
        conj w * weylProbeCoefficient L f k * UnitAddTorus.mFourier (-k) (x + x₀) := by
    rw [weylProbeCoefficient_translateLocalWeylProbe, mFourier_add_position]
    dsimp only [x₀]
    ring
  simp only [weylSpatialTest, A, B, hPoint]

/-- The origin Fourier amplitude is the spatial integral of the probe. -/
theorem thermalFourierAmplitude_zero_eq_integral (f : Position → ℂ) :
    thermalFourierAmplitude f 0 = ∫ x, f x := by
  rw [thermalFourierAmplitude_eq]
  simp

/-- The continuum Bose covariance is the same for each translated probe. -/
theorem continuumThermalWeylCovariance_translateLocalWeylProbe (β : ℝ) (y : Position)
    (f : Position → ℂ) :
    continuumThermalWeylCovariance β
        (fun p ↦ ‖thermalFourierAmplitude (translateLocalWeylProbe y f) p‖ ^ 2) =
      continuumThermalWeylCovariance β (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2) := by
  simp only [norm_thermalFourierAmplitude_translateLocalWeylProbe]

/-- The Weyl coefficient of a constant amplitude law with an independent
thermal contribution. The covariance may be the continuum Bose covariance
or zero in the diverging inverse-temperature case. -/
def localEquilibriumWeylCoefficient (μ : Measure ℂ)
    (covariance : ((Fin 3 → ℝ) → ℝ) → ℝ) (f : Position → ℂ) : ℂ :=
  Complex.exp ((-(∫ x, ‖f x‖ ^ 2) / 2 -
      covariance (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2) : ℝ) : ℂ) *
    ∫ z, husimiFieldPhase (thermalFourierAmplitude f 0) z ∂μ

/-- The same continuum Weyl coefficient tests a local law on each translated cube. -/
theorem localEquilibriumWeylCoefficient_translate (μ : Measure ℂ)
    (covariance : ((Fin 3 → ℝ) → ℝ) → ℝ) (y : Position) (f : Position → ℂ) :
    localEquilibriumWeylCoefficient μ covariance (translateLocalWeylProbe y f) =
      localEquilibriumWeylCoefficient μ covariance f := by
  have hL2 : (∫ x, ‖translateLocalWeylProbe y f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
    simpa only [translateLocalWeylProbe, sub_eq_add_neg] using
      integral_add_right_eq_self (fun x : Position ↦ ‖f x‖ ^ 2) (-y)
  have hZero : thermalFourierAmplitude (translateLocalWeylProbe y f) 0 =
      thermalFourierAmplitude f 0 := by
    simp [thermalFourierAmplitude_translateLocalWeylProbe]
  simp only [localEquilibriumWeylCoefficient, hL2, norm_thermalFourierAmplitude_translateLocalWeylProbe,
    hZero]

/-- Translating a half-open cube translates its lower corner and preserves
the half-open convention in every coordinate. -/
theorem preimage_add_localHalfOpenCube (o y : Fin 3 → ℝ) (l : ℝ) :
    (fun x ↦ x + y) ⁻¹' localHalfOpenCube (o + y) l = localHalfOpenCube o l := by
  ext x
  change x + y ∈ localHalfOpenCube (o + y) l ↔ x ∈ localHalfOpenCube o l
  constructor <;> intro h j _
  · have hj := h j (mem_univ j)
    change o j + y j ≤ x j + y j ∧ x j + y j < o j + y j + l at hj
    change o j ≤ x j ∧ x j < o j + l
    constructor <;> linarith [hj.1, hj.2]
  · have hj := h j (mem_univ j)
    change o j ≤ x j ∧ x j < o j + l at hj
    change o j + y j ≤ x j + y j ∧ x j + y j < o j + y j + l
    constructor <;> linarith [hj.1, hj.2]

/-- Cartesian orbital measures on a fixed cube and its translate are
identified by the same translation as the local Weyl probes. -/
theorem measurePreserving_add_localHalfOpenCube (o y : Fin 3 → ℝ) (l : ℝ) :
    MeasurePreserving (fun x ↦ x + y) (volume.restrict (localHalfOpenCube o l))
      (volume.restrict (localHalfOpenCube (o + y) l)) := by
  simpa only [preimage_add_localHalfOpenCube] using
    (measurePreserving_add_right (volume : Measure (Fin 3 → ℝ)) y).restrict_preimage
      (measurableSet_localHalfOpenCube (o + y) l)

/-- A translated probe vanishes off the translated half-open cube whenever
the original probe vanished off its cube. -/
theorem translateLocalWeylProbe_eq_zero_off_localHalfOpenCube (y : Position)
    (o : Fin 3 → ℝ) (l : ℝ) {f : Position → ℂ}
    (hf : ∀ x : Position, WithLp.ofLp x ∉ localHalfOpenCube o l → f x = 0)
    (x : Position) (hx : WithLp.ofLp x ∉ localHalfOpenCube (o + WithLp.ofLp y) l) :
    translateLocalWeylProbe y f x = 0 := by
  apply hf
  intro h
  apply hx
  intro j _
  have hj := h j (mem_univ j)
  change o j ≤ x j - y j ∧ x j - y j < o j + l at hj
  change o j + y j ≤ x j ∧ x j < o j + y j + l
  constructor <;> linarith [hj.1, hj.2]

private theorem thermalFourierAmplitude_zero_mul (f : Position → ℂ) (c : ℂ) :
    thermalFourierAmplitude (fun x ↦ c * f x) 0 = c * thermalFourierAmplitude f 0 := by
  simp only [thermalFourierAmplitude_zero_eq_integral, integral_const_mul]

/-- For a common covariance, the scalar multiples of a single local probe
with nonzero spatial integral determine the entire constant amplitude law. -/
theorem measure_eq_of_localEquilibriumWeylCoefficient {μ ν : Measure ℂ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (covariance : ((Fin 3 → ℝ) → ℝ) → ℝ) {f : Position → ℂ}
    (hf : (∫ x, f x) ≠ 0)
    (h : ∀ c : ℂ, localEquilibriumWeylCoefficient μ covariance (fun x ↦ c * f x) =
      localEquilibriumWeylCoefficient ν covariance (fun x ↦ c * f x)) : μ = ν := by
  apply measure_eq_of_husimi_characteristic
  intro a
  let c : ℂ := a / thermalFourierAmplitude f 0
  have hc : thermalFourierAmplitude (fun x ↦ c * f x) 0 = a := by
    rw [thermalFourierAmplitude_zero_mul, div_mul_cancel₀ _]
    rwa [thermalFourierAmplitude_zero_eq_integral]
  have heq := h c
  simp only [localEquilibriumWeylCoefficient, hc] at heq
  have hCharacteristic := mul_left_cancel₀ (Complex.exp_ne_zero _) heq
  have hPhase (z : ℂ) : Complex.exp (2 * ((⟪z, a⟫_ℂ).im : ℂ) * Complex.I) = husimiFieldPhase a z := by
    rw [RCLike.inner_apply', husimiFieldPhase]
    congr 1
    push_cast
    ring
  simpa only [hPhase] using hCharacteristic

/-- Even when measured in different cube locations, agreeing local Weyl
coefficients on the same translated probe family give a common amplitude law. -/
theorem measure_eq_of_localEquilibriumWeylCoefficient_translate {μ ν : Measure ℂ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (covariance : ((Fin 3 → ℝ) → ℝ) → ℝ) {f : Position → ℂ} (hf : (∫ x, f x) ≠ 0)
    (y : Position)
    (h : ∀ c : ℂ, localEquilibriumWeylCoefficient μ covariance (fun x ↦ c * f x) =
      localEquilibriumWeylCoefficient ν covariance (translateLocalWeylProbe y (fun x ↦ c * f x))) :
    μ = ν := by
  apply measure_eq_of_localEquilibriumWeylCoefficient covariance hf
  simpa only [localEquilibriumWeylCoefficient_translate] using h

/-- Evaluate the field relative to a new spatial origin. -/
def recenterContinuousField (y : Position) (φ : ContinuousMap Position ℂ) : ContinuousMap Position ℂ :=
  ⟨fun x ↦ φ (x + y), φ.continuous.comp (continuous_id.add continuous_const)⟩

theorem measurable_recenterContinuousField (y : Position) : Measurable (recenterContinuousField y) :=
  ContinuousMap.measurable_iff_eval.2 fun x ↦ ContinuousMap.measurable_eval (x + y)

/-- Finite-dimensional laws determine a finite law on continuous fields. -/
theorem continuousFieldMeasure_eq_of_finiteDimensional {μ ν : Measure (ContinuousMap Position ℂ)}
    [IsFiniteMeasure ν]
    (h : ∀ S : Finset Position, μ.map (fun φ (x : S) ↦ φ x) = ν.map (fun φ (x : S) ↦ φ x)) : μ = ν := by
  let toFun (φ : ContinuousMap Position ℂ) : Position → ℂ := φ
  have hToFun : Measurable toFun := .of_eval ContinuousMap.measurable_eval
  let P (S : Finset Position) : Measure (S → ℂ) := ν.map (fun φ x ↦ φ x)
  let (S : Finset Position) : IsFiniteMeasure (P S) := by
    unfold P
    infer_instance
  have hProj (ρ : Measure (ContinuousMap Position ℂ)) (S : Finset Position) :
      (ρ.map toFun).map S.restrict = ρ.map (fun φ (x : S) ↦ φ x) :=
    Measure.map_map (.of_eval fun x ↦ measurable_pi_apply (x : Position)) hToFun
  have hμ : IsProjectiveLimit (μ.map toFun) P := fun S ↦ (hProj μ S).trans (h S)
  have hν : IsProjectiveLimit (ν.map toFun) P := hProj ν
  have hMaps := hμ.unique hν
  have hSpace : (inferInstance : MeasurableSpace (ContinuousMap Position ℂ)) =
      (inferInstance : MeasurableSpace (Position → ℂ)).comap toFun := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp, Function.comp_def, toFun]
  ext s hs
  have hs' : @MeasurableSet _ ((inferInstance : MeasurableSpace (Position → ℂ)).comap toFun) s := hSpace ▸ hs
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs'
  rw [← Measure.map_apply hToFun ht, hMaps, Measure.map_apply hToFun ht]

/-- Stationarity of all finite-dimensional laws makes the continuous-field
law invariant under recentering. -/
theorem continuousFieldMeasure_map_recenter_of_finiteDimensional
    (μ : Measure (ContinuousMap Position ℂ)) [IsFiniteMeasure μ] (y : Position)
    (h : ∀ S : Finset Position, μ.map (fun φ (x : S) ↦ φ ((x : Position) + y)) =
      μ.map (fun φ (x : S) ↦ φ x)) : μ.map (recenterContinuousField y) = μ := by
  apply continuousFieldMeasure_eq_of_finiteDimensional
  intro S
  have hEval : Measurable (fun (φ : ContinuousMap Position ℂ) (x : S) ↦ φ x) :=
    .of_eval fun x ↦ ContinuousMap.measurable_eval (x : Position)
  rw [Measure.map_map hEval (measurable_recenterContinuousField y)]
  exact h S

/-- Add a spatially constant amplitude to a continuous field. -/
def addConstantContinuousField (p : ℂ × ContinuousMap Position ℂ) : ContinuousMap Position ℂ :=
  ⟨fun x ↦ p.1 + p.2 x, continuous_const.add p.2.continuous⟩

theorem measurable_addConstantContinuousField : Measurable addConstantContinuousField :=
  ContinuousMap.measurable_iff_eval.2 fun x ↦
    measurable_fst.add ((ContinuousMap.measurable_eval x).comp measurable_snd)

/-- Adding an independent constant amplitude preserves stationarity of a
continuous thermal field. -/
theorem measure_map_recenter_addConstantContinuousField (μ : Measure ℂ)
    (ν : Measure (ContinuousMap Position ℂ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (y : Position)
    (hν : ν.map (recenterContinuousField y) = ν) :
    ((μ.prod ν).map addConstantContinuousField).map (recenterContinuousField y) =
      (μ.prod ν).map addConstantContinuousField := by
  have hT := measurable_recenterContinuousField y
  rw [Measure.map_map hT measurable_addConstantContinuousField]
  have hComm : recenterContinuousField y ∘ addConstantContinuousField =
      addConstantContinuousField ∘ Prod.map id (recenterContinuousField y) := by
    funext p
    ext x
    rfl
  rw [hComm, ← Measure.map_map measurable_addConstantContinuousField (measurable_id.prodMap hT),
    ← Measure.map_prod_map μ ν measurable_id hT, Measure.map_id, hν]

/-- The coherent isolated-partner term with the shell and exclusion ball
centered at the partner position `y`. -/
def coherentIsolationWeightAt (ν : Measure Position) (l : ℝ) (φ : ContinuousMap Position ℂ)
    (y : Position) : ℝ≥0∞ :=
  ENNReal.ofReal (‖φ y‖ ^ 2 * ‖∫ x, φ x ∂ν.map (fun x ↦ x + y)‖ ^ 2 *
    Real.exp (-(∫ x in Metric.closedBall y (2 * l), ‖φ x‖ ^ 2)))

/-- The centered shell and exclusion volume give the origin formula applied
to the recentered field. -/
theorem coherentIsolationWeightAt_eq_recenter (ν : Measure Position) (l : ℝ)
    (φ : ContinuousMap Position ℂ) (y : Position) :
    coherentIsolationWeightAt ν l φ y = coherentIsolationWeight ν l (recenterContinuousField y φ) := by
  have hAdd : Measurable (fun x : Position ↦ x + y) := measurable_id.add_const y
  have hShell : (∫ x, φ x ∂ν.map (fun x ↦ x + y)) = ∫ x, recenterContinuousField y φ x ∂ν :=
    integral_map hAdd.aemeasurable φ.continuous.measurable.aestronglyMeasurable
  have hBall : (fun x : Position ↦ x + y) ⁻¹' Metric.closedBall y (2 * l) =
      Metric.closedBall 0 (2 * l) := by
    ext x
    have hDist : dist (x + y) y = dist x 0 := by
      simpa only [zero_add] using dist_add_right x 0 y
    simp only [mem_preimage, Metric.mem_closedBall, hDist]
  have hPres := (measurePreserving_add_right (volume : Measure Position) y).restrict_preimage
    (show MeasurableSet (Metric.closedBall y (2 * l)) from measurableSet_closedBall)
  rw [hBall] at hPres
  have hNorm : (∫ x in Metric.closedBall y (2 * l), ‖φ x‖ ^ 2) =
      ∫ x in Metric.closedBall (0 : Position) (2 * l), ‖recenterContinuousField y φ x‖ ^ 2 := by
    have hG : Continuous (fun x : Position ↦ ‖φ x‖ ^ 2) := φ.continuous.norm.pow 2
    rw [← hPres.map_eq, integral_map hAdd.aemeasurable hG.measurable.aestronglyMeasurable]
    rfl
  rw [coherentIsolationWeightAt, coherentIsolationWeight, hShell, hNorm]
  simp only [recenterContinuousField, ContinuousMap.coe_mk, zero_add]

theorem measurable_coherentIsolationWeightAt (ν : Measure Position) [SFinite ν] (l : ℝ) :
    Measurable (fun p : ContinuousMap Position ℂ × Position ↦ coherentIsolationWeightAt ν l p.1 p.2) := by
  have hEval : Continuous (fun p : (ContinuousMap Position ℂ × Position) × Position ↦
      p.1.1 (p.2 + p.1.2)) := by fun_prop
  simp only [coherentIsolationWeightAt_eq_recenter]
  exact measurable_coherentIsolationWeight ν l hEval.measurable

/-- The integral of the coherent isolated-partner term over a spatial region
is its volume multiplied by the expected origin term for a stationary field. -/
theorem lintegral_coherentIsolationWeightAt_eq_volume_mul (μ : Measure (ContinuousMap Position ℂ))
    [IsFiniteMeasure μ] (ν : Measure Position) [SFinite ν] (l : ℝ) (Q : Set Position)
    (hStationary : ∀ y, μ.map (recenterContinuousField y) = μ) :
    (∫⁻ φ, ∫⁻ y in Q, coherentIsolationWeightAt ν l φ y ∂volume ∂μ) =
      volume Q * ∫⁻ φ : ContinuousMap Position ℂ, coherentIsolationWeight ν l φ ∂μ := by
  rw [lintegral_lintegral_swap (measurable_coherentIsolationWeightAt ν l).aemeasurable]
  have hEval : Continuous (fun p : ContinuousMap Position ℂ × Position ↦ p.1 p.2) := by fun_prop
  have hW : Measurable (fun φ : ContinuousMap Position ℂ ↦ coherentIsolationWeight ν l φ) :=
    measurable_coherentIsolationWeight ν l hEval.measurable
  have hAt (y : Position) : (∫⁻ φ, coherentIsolationWeightAt ν l φ y ∂μ) =
      ∫⁻ φ : ContinuousMap Position ℂ, coherentIsolationWeight ν l φ ∂μ := by
    simp_rw [coherentIsolationWeightAt_eq_recenter]
    rw [← lintegral_map hW (measurable_recenterContinuousField y), hStationary y]
  simp only [hAt, lintegral_const, Measure.restrict_apply_univ, mul_comm]

end
end BoseEinstein
