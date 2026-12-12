import BoseEinstein.PinnedBridgeSplit
import BoseEinstein.OpenArmPinnedPathDisintegration
import BoseEinstein.MarkedSegmentCutBuffers

/-!
# Subperiod cuts of canonical pinned paths

The cut is made in the actual path of a canonical branch, at arbitrary
positive adjacent durations. The reference measure at a fixed winding
keeps the physical cut displacement and independent bridge noises.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal NNReal

noncomputable section

/-- The normalized time of the cut when the two durations are `l` and `r`. -/
def subperiodCutTime (l r : ℝ) (hl : 0 < l) (hr : 0 < r) : Time :=
  ⟨l / (l + r), (div_pos hl (add_pos hl hr)).le,
    (div_le_one (add_pos hl hr)).mpr (by linarith)⟩

theorem subperiodCutTime_pos {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    0 < (subperiodCutTime l r hl hr : ℝ) := div_pos hl (add_pos hl hr)

theorem subperiodCutTime_lt_one {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    (subperiodCutTime l r hl hr : ℝ) < 1 := (div_lt_one (add_pos hl hr)).mpr (by linarith)

/-- The normalized maps evaluate at the expected elapsed physical times. -/
theorem subperiodCutTime_physical {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (s : Time) :
    (l + r) * (prefixTime (subperiodCutTime l r hl hr) s : ℝ) = l * (s : ℝ) ∧
    (l + r) * (suffixTime (subperiodCutTime l r hl hr) s : ℝ) = l + r * (s : ℝ) := by
  have h : l + r ≠ 0 := (add_pos hl hr).ne'
  change (l + r) * (l / (l + r) * (s : ℝ)) = l * (s : ℝ) ∧
    (l + r) * (l / (l + r) + (1 - l / (l + r)) * (s : ℝ)) = l + r * (s : ℝ)
  constructor
  · field_simp
  · field_simp
    ring

abbrev SubperiodBridgeData (b : Box) :=
  ConfigurationDisplacement b × (CoordinatePaths b.particles × CoordinatePaths b.particles)

/-- The actual unfolded displacement at the cut and the two normalized
noises extracted from a pinned branch. -/
def subperiodBridgeSplit (b : Box) (t : ℝ) (u : Time) (z : ConfigurationDisplacement b)
    (β : CoordinatePaths b.particles) : SubperiodBridgeData b :=
  ((fun j ↦ (u : ℝ) * z j + Real.sqrt (2 * t) * β j u),
    (fun j ↦ (splitPinnedBridge u (β j)).2.1,
      fun j ↦ (splitPinnedBridge u (β j)).2.2))

/-- The physical Gaussian law of the cut displacement of a branch with
unfolded endpoint displacement `z`. -/
def subperiodBridgeCutLaw (b : Box) (t : ℝ) (u : Time) (z : ConfigurationDisplacement b) :
    Measure (ConfigurationDisplacement b) :=
  Measure.pi fun j ↦ gaussianReal ((u : ℝ) * z j) (2 * t * ((u : ℝ) * (1 - (u : ℝ)))).toNNReal

private theorem subperiodScalarCut_preserving {t : ℝ} (ht : 0 ≤ t) (u : Time) (z : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ (u : ℝ) * z + Real.sqrt (2 * t) * x)
      (gaussianReal 0 ((u : ℝ) * (1 - (u : ℝ))).toNNReal)
      (gaussianReal ((u : ℝ) * z) (2 * t * ((u : ℝ) * (1 - (u : ℝ)))).toNNReal) := by
  let v := ((u : ℝ) * (1 - (u : ℝ))).toNNReal
  let s := Real.sqrt (2 * t)
  have h := gaussianReal_const_add (gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 v)) s) ((u : ℝ) * z)
  have hVar : NNReal.mk (s ^ 2) (sq_nonneg _) * v =
      (2 * t * ((u : ℝ) * (1 - (u : ℝ)))).toNNReal := by
    apply Subtype.ext
    have hu : 0 ≤ (u : ℝ) * (1 - (u : ℝ)) := mul_nonneg u.property.1 (sub_nonneg.mpr u.property.2)
    change s ^ 2 * (v : ℝ) = ((2 * t * ((u : ℝ) * (1 - (u : ℝ)))).toNNReal : ℝ)
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * t),
      show (v : ℝ) = (u : ℝ) * (1 - (u : ℝ)) from Real.coe_toNNReal _ hu,
      Real.coe_toNNReal _ (mul_nonneg (by positivity : 0 ≤ 2 * t) hu)]
  refine ⟨by fun_prop, ?_⟩
  simpa only [id_eq, mul_zero, zero_add, hVar] using h.map_eq

/-- Cutting the normalized bridge noise and keeping the actual cut
displacement produces three independent reference variables. -/
theorem subperiodBridgeSplit_preserving (b : Box) {t : ℝ} (ht : 0 ≤ t)
    (u : Time) (hu : 0 < (u : ℝ)) (hu' : (u : ℝ) < 1) (z : ConfigurationDisplacement b) :
    MeasurePreserving (subperiodBridgeSplit b t u z) (coordinateBridge b.particles)
      ((subperiodBridgeCutLaw b t u z).prod
        ((coordinateBridge b.particles).prod (coordinateBridge b.particles))) := by
  let ν := bridgeLaw
  let D := Direction b
  let μ (j : D) := gaussianReal ((u : ℝ) * z j) (2 * t * ((u : ℝ) * (1 - (u : ℝ)))).toNNReal
  let H (j : D) (w : C(Time, ℝ)) :=
    ((u : ℝ) * z j + Real.sqrt (2 * t) * w u, (splitPinnedBridge u w).2)
  have hH (j : D) : MeasurePreserving (H j) ν ((μ j).prod (ν.prod ν)) :=
    ((subperiodScalarCut_preserving ht u (z j)).prod (MeasurePreserving.id _)).comp
      (splitPinnedBridge_preserving u hu hu')
  have hPi : MeasurePreserving (fun w : D → C(Time, ℝ) ↦ fun j ↦ H j (w j))
      (coordinateBridge b.particles) (Measure.pi fun j ↦ (μ j).prod (ν.prod ν)) := by
    refine ⟨measurable_pi_iff.mpr fun j ↦ (hH j).measurable.comp (measurable_pi_apply j), ?_⟩
    change (Measure.pi (fun _ : D ↦ ν)).map (fun w j ↦ H j (w j)) = _
    rw [Measure.pi_map_pi (fun j ↦ (hH j).measurable.aemeasurable)]
    simp only [(hH _).map_eq]
  have hOuter := measurePreserving_arrowProdEquivProdArrow ℝ (C(Time, ℝ) × C(Time, ℝ)) D μ
    (fun _ ↦ ν.prod ν)
  have hInner := measurePreserving_arrowProdEquivProdArrow C(Time, ℝ) C(Time, ℝ) D (fun _ ↦ ν) (fun _ ↦ ν)
  exact ((MeasurePreserving.id _).prod hInner).comp (hOuter.comp hPi)

abbrev SubperiodCutPaths (b : Box) :=
  Configuration b × (ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side)

/-- The cut point and the two restrictions of a torus configuration path. -/
def subperiodCutPaths (b : Box) (u : Time) (ω : ConfigurationPath b.particles b.side) :
    SubperiodCutPaths b :=
  (ω u, (ω.comp (prefixTime u), ω.comp (suffixTime u)))

theorem measurable_subperiodCutPaths (b : Box) (u : Time) :
    Measurable (subperiodCutPaths b u) := by
  have h (q : C(Time, Time)) :
      Continuous (fun ω : ConfigurationPath b.particles b.side ↦ ω.comp q) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_fst.eval (q.continuous.comp continuous_snd)
  exact (continuous_eval_const u).measurable.prodMk
    ((h (prefixTime u)).measurable.prodMk (h (suffixTime u)).measurable)

/-- The adjacent pinned paths constructed from the physical cut
displacement and the two normalized noises. -/
def subperiodAdjacentPaths (b : Box) (l r : ℝ) (X : Configuration b)
    (z : ConfigurationDisplacement b) (p : SubperiodBridgeData b) : SubperiodCutPaths b :=
  (displaceConfiguration b X p.1,
    (bridgeTrajectory b l ((p.1, p.2.1), X),
      bridgeTrajectory b r ((z - p.1, p.2.2), displaceConfiguration b X p.1)))

theorem measurable_subperiodAdjacentPaths (b : Box) (l r : ℝ) (X : Configuration b)
    (z : ConfigurationDisplacement b) : Measurable (subperiodAdjacentPaths b l r X z) := by
  have hc : Measurable (fun p : SubperiodBridgeData b ↦ displaceConfiguration b X p.1) := by
    apply Continuous.measurable
    unfold displaceConfiguration
    fun_prop
  have h₁ : Measurable (fun p : SubperiodBridgeData b ↦ bridgeTrajectory b l ((p.1, p.2.1), X)) :=
    (continuous_bridgeTrajectory b l).measurable.comp
    ((measurable_fst.prodMk measurable_snd.fst).prodMk (measurable_const (a := X)))
  have h₂ := (continuous_bridgeTrajectory b r).measurable.comp
    ((((measurable_const (a := z)).sub measurable_fst).prodMk measurable_snd.snd).prodMk hc)
  exact hc.prodMk (h₁.prodMk h₂)

private theorem subperiod_sqrt_mul_inv {t v : ℝ} (ht : 0 ≤ t) (hv : 0 < v) :
    Real.sqrt (2 * (t * v)) * (Real.sqrt v)⁻¹ = Real.sqrt (2 * t) := by
  rw [← mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ 2 * t), mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hv).ne', mul_one]

/-- The reconstructed pinned pieces are the restrictions of the original
torus path, with the unfolded displacements adding to the original winding. -/
theorem subperiodCutPaths_bridgeTrajectory (b : Box) {t : ℝ} (ht : 0 ≤ t)
    (u : Time) (hu : 0 < (u : ℝ)) (hu' : (u : ℝ) < 1) (X : Configuration b)
    (z : ConfigurationDisplacement b) (β : CoordinatePaths b.particles)
    (hEnd : ∀ j, β j 1 = 0) :
    subperiodCutPaths b u (bridgeTrajectory b t ((z, β), X)) =
      subperiodAdjacentPaths b (t * (u : ℝ)) (t * (1 - (u : ℝ))) X z
        (subperiodBridgeSplit b t u z β) := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Prod.ext
  · ext s i j
    change X i j + (((prefixTime u s : ℝ) * z (i, j) +
      Real.sqrt (2 * t) * β (i, j) (prefixTime u s) : ℝ) : AddCircle b.side.val) =
      X i j + (((s : ℝ) * ((u : ℝ) * z (i, j) + Real.sqrt (2 * t) * β (i, j) u) +
        Real.sqrt (2 * (t * (u : ℝ))) * (splitPinnedBridge u (β (i, j))).2.1 s : ℝ) :
          AddCircle b.side.val)
    congr 2
    simp only [splitPinnedBridge, centerAtEndpoint_apply, normalizedPrefix, smul_apply,
      ContinuousMap.smul_apply, smul_eq_mul, prefixMap_apply, prefixTime_one]
    change (u : ℝ) * (s : ℝ) * z (i, j) + Real.sqrt (2 * t) * β (i, j) (prefixTime u s) = _
    have h := subperiod_sqrt_mul_inv ht hu
    linear_combination - (β (i, j) (prefixTime u s) - (s : ℝ) * β (i, j) u) * h
  · ext s i j
    let w := β (i, j)
    let d := (u : ℝ) * z (i, j) + Real.sqrt (2 * t) * w u
    change X i j + (((suffixTime u s : ℝ) * z (i, j) + Real.sqrt (2 * t) * w (suffixTime u s) : ℝ) :
      AddCircle b.side.val) = (X i j + (d : AddCircle b.side.val)) +
      (((s : ℝ) * (z (i, j) - d) +
        Real.sqrt (2 * (t * (1 - (u : ℝ)))) * (splitPinnedBridge u w).2.2 s : ℝ) : AddCircle b.side.val)
    rw [add_assoc, ← AddCircle.coe_add]
    congr 2
    have hS : (suffixTime u s : ℝ) = (u : ℝ) + (1 - (u : ℝ)) * (s : ℝ) := rfl
    have hw : w 1 = 0 := hEnd (i, j)
    simp only [hS, splitPinnedBridge, centerAtEndpoint_apply, normalizedSuffix, smul_apply,
      ContinuousMap.smul_apply, smul_eq_mul, suffixMap_apply, suffixTime_one, hw, zero_sub]
    have h := subperiod_sqrt_mul_inv ht (sub_pos.mpr hu')
    dsimp only [d]
    linear_combination -(w (suffixTime u s) - w u) * h - (s : ℝ) * w u * h

/-- A cut at arbitrary positive durations has the Gaussian cut law and a
product of adjacent pinned laws. -/
theorem map_bridgeTrajectory_subperiodCutPaths (b : Box) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (X : Configuration b) (z : ConfigurationDisplacement b) :
    let t := l + r
    let u := subperiodCutTime l r hl hr
    (coordinateBridge b.particles).map (fun β ↦ subperiodCutPaths b u (bridgeTrajectory b t ((z, β), X))) =
      ((subperiodBridgeCutLaw b t u z).prod
        ((coordinateBridge b.particles).prod (coordinateBridge b.particles))).map
          (subperiodAdjacentPaths b l r X z) := by
  intro t u
  have ht : 0 < t := add_pos hl hr
  have hL : t * (u : ℝ) = l := by
    change (l + r) * (l / (l + r)) = l
    field_simp
  have hR : t * (1 - (u : ℝ)) = r := by
    rw [mul_sub, mul_one, hL]
    dsimp [t]
    ring
  have hP := subperiodBridgeSplit_preserving b ht.le u
    (subperiodCutTime_pos hl hr) (subperiodCutTime_lt_one hl hr) z
  rw [← hP.map_eq, Measure.map_map (measurable_subperiodAdjacentPaths b l r X z) hP.measurable]
  apply Measure.map_congr
  filter_upwards [coordinateBridge_endpoints b.particles] with β hβ
  have h := subperiodCutPaths_bridgeTrajectory b ht.le u (subperiodCutTime_pos hl hr)
    (subperiodCutTime_lt_one hl hr) X z β (fun j ↦ (hβ j).2)
  rwa [hL, hR] at h

/-- The one-cut identity on the actual branch in a canonical path sample,
pointwise in the torus endpoints and winding. -/
theorem map_loopBranchPath_subperiodCutPaths (b : Box) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (e : LabelledEndpoints b) (n : Direction b → ℤ) :
    let t := l + r
    let u := subperiodCutTime l r hl hr
    let z := windingDisplacement b e n
    (coordinateBridge b.particles).map (fun β ↦ subperiodCutPaths b u (loopBranchPath b t e (n, β))) =
      ((subperiodBridgeCutLaw b t u z).prod
        ((coordinateBridge b.particles).prod (coordinateBridge b.particles))).map
          (subperiodAdjacentPaths b l r e.1 z) :=
  map_bridgeTrajectory_subperiodCutPaths b hl hr e.1 (windingDisplacement b e n)

/-- Euclidean density of the physical cut displacement. -/
def subperiodBridgeCutPDF (b : Box) (t : ℝ) (u : Time)
    (z d : ConfigurationDisplacement b) : ℝ≥0∞ :=
  ∏ j, gaussianPDF ((u : ℝ) * z j) (2 * t * ((u : ℝ) * (1 - (u : ℝ)))).toNNReal (d j)

theorem measurable_subperiodBridgeCutPDF (b : Box) (t : ℝ) (u : Time)
    (z : ConfigurationDisplacement b) : Measurable (subperiodBridgeCutPDF b t u z) :=
  Finset.measurable_fun_prod _ (fun _ _ ↦ (measurable_gaussianPDF _ _).comp (measurable_pi_apply _))

theorem subperiodBridgeCutLaw_eq_withDensity (b : Box) {t : ℝ} (ht : 0 < t) (u : Time)
    (hu : 0 < (u : ℝ)) (hu' : (u : ℝ) < 1) (z : ConfigurationDisplacement b) :
    subperiodBridgeCutLaw b t u z = volume.withDensity (subperiodBridgeCutPDF b t u z) := by
  let v := (2 * t * ((u : ℝ) * (1 - (u : ℝ)))).toNNReal
  have hv : v ≠ 0 :=
    (Real.toNNReal_pos.mpr (mul_pos (by positivity) (mul_pos hu (sub_pos.mpr hu')))).ne'
  have hS (j : Direction b) :
      SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF ((u : ℝ) * z j) v)) := by
    rw [← gaussianReal_of_var_ne_zero _ hv]
    infer_instance
  have h := @prodMeasure_withDensity_eq (Direction b) ℝ _ _
    (fun _ ↦ (volume : Measure ℝ)) (fun _ ↦ inferInstance)
    (fun j ↦ gaussianPDF ((u : ℝ) * z j) v) (fun _ ↦ measurable_gaussianPDF _ _) hS
  change Measure.pi (fun j : Direction b ↦ gaussianReal ((u : ℝ) * z j) v) = _
  simp_rw [gaussianReal_of_var_ne_zero _ hv]
  rw [show (volume : Measure (ConfigurationDisplacement b)) =
    Measure.pi (fun _ : Direction b ↦ volume) by rw [volume_pi]]
  exact h

private theorem gaussianPDF_subperiod_prod {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (z d : ℝ) :
    gaussianPDF 0 (2 * (l + r)).toNNReal z *
      gaussianPDF (l / (l + r) * z)
        (2 * (l + r) * ((l / (l + r)) * (1 - l / (l + r)))).toNNReal d =
      gaussianPDF 0 (2 * l).toNNReal d * gaussianPDF 0 (2 * r).toNNReal (z - d) := by
  have h := add_pos hl hr
  let v := 2 * l * r / (l + r)
  have hv : 0 < v := by dsimp [v]; positivity
  have hvEq : 2 * (l + r) * ((l / (l + r)) * (1 - l / (l + r))) = v := by
    dsimp [v]
    field_simp
    ring
  rw [hvEq]
  simp only [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..)]
  congr 1
  have hMul (a b x y : ℝ) :
      (a * Real.exp x) * (b * Real.exp y) = (a * b) * Real.exp (x + y) := by
    rw [Real.exp_add]
    ring
  have hPre :
      (Real.sqrt (2 * Real.pi * (2 * (l + r))))⁻¹ * (Real.sqrt (2 * Real.pi * v))⁻¹ =
      (Real.sqrt (2 * Real.pi * (2 * l)))⁻¹ * (Real.sqrt (2 * Real.pi * (2 * r)))⁻¹ := by
    simp only [← Real.sqrt_inv]
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    dsimp [v]
    field_simp [Real.pi_ne_zero, hl.ne', hr.ne', h.ne']
  have hExp : -(z ^ 2) / (2 * (2 * (l + r))) +
      -((d - l / (l + r) * z) ^ 2) / (2 * v) =
      -(d ^ 2) / (2 * (2 * l)) + -((z - d) ^ 2) / (2 * (2 * r)) := by
    dsimp [v]
    field_simp [hl.ne', hr.ne', h.ne']
    ring
  simp only [gaussianPDFReal, sub_zero, Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * (l + r)),
    Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * l),
    Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * r), Real.coe_toNNReal _ hv.le, hMul, hPre, hExp]

/-- In the unnormalized cut identity the original branch density times
the cut density is exactly the product of the adjacent free densities. -/
theorem displacementPDF_mul_subperiodBridgeCutPDF (b : Box) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (z d : ConfigurationDisplacement b) :
    displacementPDF b (l + r) z * subperiodBridgeCutPDF b (l + r) (subperiodCutTime l r hl hr) z d =
      displacementPDF b l d * displacementPDF b r (z - d) := by
  simp only [displacementPDF, subperiodBridgeCutPDF, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ ↦ gaussianPDF_subperiod_prod hl hr (z j) (d j))

/-- The unnormalized canonical branch cut formula, at fixed winding,
uses the two adjacent displacement densities and two pinned laws. -/
theorem lintegral_loopBranchPath_subperiodCutPaths (b : Box) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (e : LabelledEndpoints b) (n : Direction b → ℤ)
    {f : SubperiodCutPaths b → ℝ≥0∞} (hf : Measurable f) :
    let t := l + r
    let u := subperiodCutTime l r hl hr
    let z := windingDisplacement b e n
    let ν := coordinateBridge b.particles
    displacementPDF b t z *
        (∫⁻ β, f (subperiodCutPaths b u (loopBranchPath b t e (n, β))) ∂ν) =
      ∫⁻ d, (displacementPDF b l d * displacementPDF b r (z - d)) *
        (∫⁻ p, f (subperiodAdjacentPaths b l r e.1 z (d, p)) ∂(ν.prod ν)) := by
  intro t u z ν
  let C (β : CoordinatePaths b.particles) := subperiodCutPaths b u (loopBranchPath b t e (n, β))
  let R := subperiodAdjacentPaths b l r e.1 z
  have hC : Measurable C := by
    change Measurable (fun β : CoordinatePaths b.particles ↦
      subperiodCutPaths b u (bridgeTrajectory b t ((z, β), e.1)))
    exact (measurable_subperiodCutPaths b u).comp
      ((continuous_bridgeTrajectory b t).measurable.comp
        ((measurable_const.prodMk measurable_id).prodMk measurable_const))
  have hR : Measurable R := measurable_subperiodAdjacentPaths b l r e.1 z
  have hD := measurable_subperiodBridgeCutPDF b t u z
  have hAvg : Measurable (fun d : ConfigurationDisplacement b ↦ ∫⁻ p, f (R (d, p)) ∂(ν.prod ν)) :=
    (hf.comp hR).lintegral_prod_right'
  change displacementPDF b t z * (∫⁻ β, f (C β) ∂ν) = _
  rw [← lintegral_map hf hC, map_loopBranchPath_subperiodCutPaths b hl hr e n, lintegral_map hf hR,
    lintegral_prod (fun p ↦ f (R p)) (hf.comp hR).aemeasurable,
    subperiodBridgeCutLaw_eq_withDensity b (add_pos hl hr) u
      (subperiodCutTime_pos hl hr) (subperiodCutTime_lt_one hl hr),
    lintegral_withDensity_eq_lintegral_mul _ hD hAvg, ← lintegral_const_mul _ (hD.mul hAvg)]
  apply lintegral_congr
  intro d
  simp only [Pi.mul_apply]
  rw [← mul_assoc, displacementPDF_mul_subperiodBridgeCutPDF b hl hr]

abbrev SubperiodThreeCutPaths (b : Box) :=
  Configuration b × (ConfigurationPath b.particles b.side × SubperiodCutPaths b)

/-- Cut the suffix at a second normalized time. The result retains the
two joints and the three pieces in physical order. -/
def subperiodCutTail (b : Box) (v : Time) (p : SubperiodCutPaths b) :
    SubperiodThreeCutPaths b :=
  (p.1, (p.2.1, subperiodCutPaths b v p.2.2))

theorem measurable_subperiodCutTail (b : Box) (v : Time) : Measurable (subperiodCutTail b v) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk ((measurable_subperiodCutPaths b v).comp measurable_snd.snd))

/-- The three nested normalized restrictions realize consecutive
physical windows of lengths `l`, `m`, and `r`. -/
theorem subperiodThreeCutTimes_physical {l m r : ℝ} (hl : 0 < l) (hm : 0 < m) (hr : 0 < r) (s : Time) :
    let t := l + (m + r)
    let u := subperiodCutTime l (m + r) hl (add_pos hm hr)
    let v := subperiodCutTime m r hm hr
    t * (prefixTime u s : ℝ) = l * (s : ℝ) ∧
      t * (suffixTime u (prefixTime v s) : ℝ) = l + m * (s : ℝ) ∧
      t * (suffixTime u (suffixTime v s) : ℝ) = l + m + r * (s : ℝ) := by
  intro t u v
  exact ⟨(subperiodCutTime_physical hl (add_pos hm hr) s).1, by
    rw [(subperiodCutTime_physical hl (add_pos hm hr) (prefixTime v s)).2,
      (subperiodCutTime_physical hm hr s).1], by
    rw [(subperiodCutTime_physical hl (add_pos hm hr) (suffixTime v s)).2,
      (subperiodCutTime_physical hm hr s).2]
    ring⟩

/-- At phase zero the incoming arm is the terminal piece of the
predecessor leg. The outgoing arm is the initial piece of the successor
leg read in reverse, so both point from their anchor to the mark. -/
theorem subperiodArmPath_cutClock {ι X : Type*} (γ : ι → ℝ → X) {period a : ℝ}
    (ha : 0 < a) (hShort : 2 * a < period) (σ : Equiv.Perm ι) (x : ι) (s : Time) :
    let m := period - 2 * a
    let hm : 0 < m := sub_pos.mpr hShort
    let u := subperiodCutTime a (m + a) ha (add_pos hm ha)
    let v := subperiodCutTime m a hm ha
    MarkedSegment.subperiodArmPath γ period a σ x true (a * (s : ℝ)) =
      γ (σ.symm x) (period * (suffixTime u (suffixTime v s) : ℝ)) ∧
    MarkedSegment.subperiodArmPath γ period a σ x false (a * (s : ℝ)) =
      γ x (period * (prefixTime u (reverseTime s) : ℝ)) := by
  intro m hm u v
  have hPeriod : a + (m + a) = period := by dsimp [m]; ring
  have hLast := (subperiodThreeCutTimes_physical ha hm ha s).2.2
  have hFirst := (subperiodThreeCutTimes_physical ha hm ha (reverseTime s)).1
  change (a + (m + a)) * (suffixTime u (suffixTime v s) : ℝ) =
    a + m + a * (s : ℝ) at hLast
  change (a + (m + a)) * (prefixTime u (reverseTime s) : ℝ) =
    a * (1 - (s : ℝ)) at hFirst
  rw [hPeriod] at hLast hFirst
  constructor
  · simp only [MarkedSegment.subperiodArmPath, MarkedSegment.subperiodLeg, ite_true, hLast]
    congr 1
    linarith only [hPeriod]
  · simp only [MarkedSegment.subperiodArmPath, MarkedSegment.subperiodLeg, Bool.false_eq_true, ite_false, hFirst]
    congr 1
    ring

/-- Disintegrate both subperiod joints of an actual canonical branch.
The cut displacements are drawn successively and, given them, the
three bridge pieces use independent normalized pinned noises. -/
theorem lintegral_loopBranchPath_subperiodThreeCutPaths (b : Box) {l m r : ℝ}
    (hl : 0 < l) (hm : 0 < m) (hr : 0 < r)
    (e : LabelledEndpoints b) (n : Direction b → ℤ)
    {f : SubperiodThreeCutPaths b → ℝ≥0∞} (hf : Measurable f) :
    let t := l + (m + r)
    let u := subperiodCutTime l (m + r) hl (add_pos hm hr)
    let v := subperiodCutTime m r hm hr
    let z := windingDisplacement b e n
    let ν := coordinateBridge b.particles
    (∫⁻ β, f (subperiodCutTail b v (subperiodCutPaths b u (loopBranchPath b t e (n, β)))) ∂ν) =
      ∫⁻ d, ∫⁻ β₁, ∫⁻ p,
        f (displaceConfiguration b e.1 d, (bridgeTrajectory b l ((d, β₁), e.1),
          subperiodAdjacentPaths b m r (displaceConfiguration b e.1 d) (z - d) p))
        ∂((subperiodBridgeCutLaw b (m + r) v (z - d)).prod (ν.prod ν)) ∂ν
        ∂subperiodBridgeCutLaw b t u z := by
  intro t u v z ν
  let C (β : CoordinatePaths b.particles) := subperiodCutPaths b u (loopBranchPath b t e (n, β))
  let Q := f ∘ subperiodCutTail b v
  let R := subperiodAdjacentPaths b l (m + r) e.1 z
  have hC : Measurable C := by
    change Measurable (fun β : CoordinatePaths b.particles ↦
      subperiodCutPaths b u (bridgeTrajectory b t ((z, β), e.1)))
    exact (measurable_subperiodCutPaths b u).comp
      ((continuous_bridgeTrajectory b t).measurable.comp
        ((measurable_const.prodMk measurable_id).prodMk measurable_const))
  have hQ : Measurable Q := hf.comp (measurable_subperiodCutTail b v)
  have hR : Measurable R := measurable_subperiodAdjacentPaths b l (m + r) e.1 z
  change (∫⁻ β, Q (C β) ∂ν) = _
  rw [← lintegral_map hQ hC, map_loopBranchPath_subperiodCutPaths b hl (add_pos hm hr) e n,
    lintegral_map hQ hR, lintegral_prod (fun p ↦ Q (R p)) (hQ.comp hR).aemeasurable]
  apply lintegral_congr
  intro d
  have hQR : Measurable (fun p : CoordinatePaths b.particles × CoordinatePaths b.particles ↦ Q (R (d, p))) :=
    (hQ.comp hR).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hQR.aemeasurable]
  apply lintegral_congr
  intro β₁
  let X := displaceConfiguration b e.1 d
  let g (p : SubperiodCutPaths b) := f (X, (bridgeTrajectory b l ((d, β₁), e.1), p))
  let S (β₂ : CoordinatePaths b.particles) :=
    subperiodCutPaths b v (bridgeTrajectory b (m + r) ((z - d, β₂), X))
  have hg : Measurable g := hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hS : Measurable S := (measurable_subperiodCutPaths b v).comp
    ((continuous_bridgeTrajectory b (m + r)).measurable.comp
      ((measurable_const.prodMk measurable_id).prodMk measurable_const))
  change (∫⁻ β₂, g (S β₂) ∂ν) =
    ∫⁻ p, g (subperiodAdjacentPaths b m r X (z - d) p)
      ∂((subperiodBridgeCutLaw b (m + r) v (z - d)).prod (ν.prod ν))
  rw [← lintegral_map hg hS, map_bridgeTrajectory_subperiodCutPaths b hm hr X (z - d),
    lintegral_map hg (measurable_subperiodAdjacentPaths b m r X (z - d))]

end
end BoseEinstein
