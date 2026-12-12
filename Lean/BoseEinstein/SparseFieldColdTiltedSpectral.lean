import BoseEinstein.SparseFieldActiveTiltedGibbs
import BoseEinstein.StaticProbeSpectralTrace
import BoseEinstein.CanonicalMarkedColdSpectralInterpolation

/-! # Compensated heat spectra for the attractive cold one-particle window -/

namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal ComplexConjugate InnerProductSpace
open private staticFieldHalfOccupation_complement from BoseEinstein.StaticProbeAttractiveVariational
open private dyadicTime_pos from BoseEinstein.StaticProbeHardSphereEigen
open private staticProbeKernel staticProbeRowAverage_eq_inner from BoseEinstein.StaticProbePathOperator

noncomputable section

/-- The attractive bridge kernel is the physical repulsive-complement kernel with its constant
sector energy shift restored at the actual duration of the bridge. -/
theorem wholePeriodInteractingFieldKernel_attractive_eq_complement (b : Box) (v : Interaction)
    (t : ℝ) {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ}
    (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) (p : LabelledEndpoints b) :
    staticFieldEndpointKernel b v t f t p =
      ENNReal.ofReal (Real.exp (t * C * b.particles)) *
        wholePeriodInteractingFieldKernel b v t (fun x ↦ C - f x) p := by
  let K := ENNReal.ofReal (Real.exp (t * C * b.particles))
  let U (ω : ConfigurationPath b.particles b.side) :=
    interactionPathWeight b v t ω * wholePeriodFieldWeight b t (fun x ↦ C - f x) ω
  have hW (ω : ConfigurationPath b.particles b.side) :
      interactionPathWeight b v t ω * staticFieldHalfWeight b f t ω = K * U ω := by
    have hField : staticFieldHalfWeight b f t ω = K * wholePeriodFieldWeight b t (fun x ↦ C - f x) ω := by
      change ENNReal.ofReal (Real.exp (t * staticFieldHalfOccupation b f ω)) =
        ENNReal.ofReal (Real.exp (t * C * b.particles)) *
          ENNReal.ofReal (Real.exp (-t * staticFieldHalfOccupation b (fun x ↦ C - f x) ω))
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
        staticFieldHalfOccupation_complement b hf hf₀ hfC]
      congr 2
      ring
    rw [hField]
    dsimp only [U]
    ac_rfl
  unfold wholePeriodInteractingFieldKernel staticFieldEndpointKernel bridgeEndpointKernel bridgeWeightAverage
  simp only [hW]
  have hLin (n : Direction b → ℤ) :
      (∫⁻ β, K * U (bridgeTrajectory b t ((windingDisplacement b p n, β), p.1)) ∂coordinateBridge b.particles) =
        K * ∫⁻ β, U (bridgeTrajectory b t ((windingDisplacement b p n, β), p.1)) ∂coordinateBridge b.particles := by
    apply lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [hLin]
  change _ = K * (displacementPDF b t (windingDisplacement b p n) *
    ∫⁻ β, U (bridgeTrajectory b t ((windingDisplacement b p n, β), p.1)) ∂coordinateBridge b.particles)
  ac_rfl

/-- Constant compensation also holds for the full unnormalized thermal partition measure. -/
theorem canonicalStaticFieldLoopMeasure_attractive_eq_complement (b : Box) (v : Interaction)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ}
    (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :
    canonicalStaticFieldLoopMeasure b v T f 1 =
      ENNReal.ofReal (Real.exp (C * b.particles / T.val)) •
        canonicalStaticFieldLoopMeasure b v T (fun x ↦ C - f x) (-1) := by
  let d := ENNReal.ofReal (Real.exp (C * b.particles / T.val))
  have hOcc (p : CanonicalLoopSample b) :
      canonicalStaticFieldOccupation b T (fun x ↦ C - f x) p =
        C * b.particles - canonicalStaticFieldOccupation b T f p := by
    simp only [canonicalStaticFieldOccupation, staticFieldHalfOccupation_complement b hf hf₀ hfC]
    ring
  apply Measure.ext
  intro s hs
  rw [canonicalStaticFieldLoopMeasure, Measure.smul_apply, smul_eq_mul, canonicalStaticFieldLoopMeasure,
    withDensity_apply _ hs, withDensity_apply _ hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro p
  rw [hOcc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

private theorem natMultiple_pos {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 < ((n : ℝ) + 1) * t :=
  mul_pos (by positivity) ht

set_option maxHeartbeats 1000000 in
/-- Positive integer multiples use the same physical heat eigenvectors. -/
theorem staticProbeHardSphereHeat_natMultiple_apply_of_apply (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) (x : HardSphereL2 b a.val) {E : ℝ}
    (hx : staticProbeHardSphereHeat b a hw hw₀ ht x = (Real.exp (-t * E) : ℂ) • x) (n : ℕ) :
    staticProbeHardSphereHeat b a hw hw₀ (natMultiple_pos ht n) x =
      (Real.exp (-(((n : ℝ) + 1) * t) * E) : ℂ) • x := by
  let A (u : {u : ℝ // 0 < u}) := staticProbeHardSphereHeat b a hw hw₀ u.property
  induction n with
  | zero =>
    change A ⟨(((0 : ℕ) : ℝ) + 1) * t, natMultiple_pos ht 0⟩ x = _
    rw [show (⟨(((0 : ℕ) : ℝ) + 1) * t, natMultiple_pos ht 0⟩ : {u : ℝ // 0 < u}) = ⟨t, ht⟩ from
      Subtype.ext (by simp)]
    simpa only [Nat.cast_zero, zero_add, one_mul] using hx
  | succ n ih =>
    change A ⟨((n.succ : ℝ) + 1) * t, natMultiple_pos ht n.succ⟩ x = _
    have hTime : ((n.succ : ℝ) + 1) * t = ((n : ℝ) + 1) * t + t := by rw [Nat.cast_succ]; ring
    rw [show (⟨((n.succ : ℝ) + 1) * t, natMultiple_pos ht n.succ⟩ : {u : ℝ // 0 < u}) =
      ⟨((n : ℝ) + 1) * t + t, add_pos (natMultiple_pos ht n) ht⟩ from Subtype.ext hTime]
    change staticProbeHardSphereHeat b a hw hw₀ (add_pos (natMultiple_pos ht n) ht) x = _
    rw [staticProbeHardSphereHeat_add b a hw hw₀ hwC (natMultiple_pos ht n) ht, ContinuousLinearMap.comp_apply, hx, map_smul, ih,
      smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, hTime]
    congr 2
    ring

/-- For a common positive thermal reference time, the physical heat eigenbasis applies to
every positive integral multiple of a dyadic subinterval. -/
theorem staticProbeHardSphereHeat_dyadicMultiple_apply_of_apply (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) (x : HardSphereL2 b a.val) {E : ℝ}
    (hx : staticProbeHardSphereHeat b a hw hw₀ ht x = (Real.exp (-t * E) : ℂ) • x) (p n : ℕ) :
    let s := t * (1 / 2 : ℝ) ^ p
    staticProbeHardSphereHeat b a hw hw₀ (natMultiple_pos (dyadicTime_pos ht p) n) x =
      (Real.exp (-(((n : ℝ) + 1) * s) * E) : ℂ) • x :=
  staticProbeHardSphereHeat_natMultiple_apply_of_apply b a hw hw₀ hwC (dyadicTime_pos ht p) x
    (staticProbeHardSphereHeat_dyadic_apply_of_apply b a hw hw₀ hwC ht x hx p) n

set_option maxHeartbeats 1600000 in
/-- The original attractive partition mass is summation of the Boltzmann weights after
subtracting the constant sector energy from the complementary repulsive spectrum. -/
theorem hasSum_staticProbeAttractiveBoltzmannWeight (b : Box) (a : {a : ℝ // 0 < a})
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :
    let w (x : Torus b.side) := C - f x
    let hw : Measurable w := measurable_const.sub hf
    let hw₀ : ∀ x, 0 ≤ w x := fun x ↦ sub_nonneg.mpr (hfC x)
    let hwC : ∀ x, |w x| ≤ C := fun x ↦ (abs_of_nonneg (hw₀ x)).trans_le (sub_le_self _ (hf₀ x))
    let hwc : ∀ᵐ x ∂volume, ContinuousAt w x := hfc.mono (fun _ hx ↦ continuousAt_const.sub hx)
    let S := staticProbeSpectralResolution b a hw hwc hw₀ hwC (half_pos (inv_pos.mpr T.property))
    HasSum (boltzmannWeight (fun i ↦ S.energy i - C * b.particles) T)
      (canonicalStaticFieldLoopMeasure b (.hardSphere a) T f 1 univ).toReal := by
  intro w hw hw₀ hwC hwc S
  let v := Interaction.hardSphere a
  let Y := canonicalStaticFieldLoopMeasure b v T w (-1) univ
  have hFinite : Y ≠ ∞ := by
    rw [show Y = canonicalStaticFieldLoopMeasure b v T w (-1) univ from rfl,
      canonicalStaticFieldLoopMeasure_univ b v T hw hwC hZ]
    exact ENNReal.ofReal_ne_top
  have hL : MemLp (fun _ : Configuration b ↦ (1 : ℂ)) ∞ volume := memLp_const _
  have hTrace := lintegral_staticProbeCut_eq_weightedSpectralTrace b a T hw hw₀
    (g := fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) hL
    (fun _ _ ↦ rfl) S.basis S.energy S.heat_eigen
  have hOne (i : S.Index) : (∫ X : Configuration b, ‖(S.basis i).val.val X‖ ^ 2) = 1 := by
    rw [← OAI.IndicatorStrong.norm_sq_integral]
    change ‖S.basis i‖ ^ 2 = 1
    rw [S.basis.orthonormal.norm_eq_one, one_pow]
  simp only [one_pow, ENNReal.ofReal_one, lintegral_one, one_mul, hOne, mul_one] at hTrace
  have hSum : HasSum (boltzmannWeight S.energy T) Y.toReal := by
    have ht := ENNReal.hasSum_toReal (f := fun i ↦ ENNReal.ofReal (boltzmannWeight S.energy T i))
      (hTrace ▸ hFinite)
    rw [← ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top), ← hTrace] at ht
    simpa only [ENNReal.toReal_ofReal (boltzmannWeight_pos _ _ _).le] using ht
  have hMass := congrArg (fun M : Measure (CanonicalLoopSample b) ↦ (M univ).toReal)
    (canonicalStaticFieldLoopMeasure_attractive_eq_complement b v T hf hf₀ hfC)
  change (canonicalStaticFieldLoopMeasure b v T f 1 univ).toReal =
    ((ENNReal.ofReal (Real.exp (C * b.particles / T.val))) • canonicalStaticFieldLoopMeasure b v T w (-1) univ).toReal at hMass
  simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hMass
  rw [hMass]
  refine (hSum.mul_left (Real.exp (C * b.particles / T.val))).congr_fun (fun i ↦ ?_)
  rw [boltzmannWeight, boltzmannWeight, ← Real.exp_add]
  congr 1
  ring

/-- The hard-sphere heat with the attractive one-body field, obtained by restoring the constant
energy shift on the physical hard-sphere subspace. -/
def staticProbeAttractiveHeat (b : Box) (a : {a : ℝ // 0 < a})
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) : HardSphereL2 b a.val →L[ℂ] HardSphereL2 b a.val :=
  (Real.exp (t * C * b.particles) : ℂ) • staticProbeHardSphereHeat b a (measurable_const.sub hf)
    (fun x ↦ sub_nonneg.mpr (hfC x)) ht

set_option maxHeartbeats 1250000 in
/-- A row of the signed attractive bridge kernel is the zero extension of the actual
attractive heat acting on the chosen hard-sphere vector. -/
theorem staticProbeAttractiveHeat_ae_row (b : Box) (a : {a : ℝ // 0 < a})
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) (u : HardSphereL2 b a.val) :
    (staticProbeAttractiveHeat b a hf hfC ht u).val.val =ᵐ[volume] fun X ↦
      ∫ Y : Configuration b, ((staticFieldEndpointKernel b (.hardSphere a) t f t (X, Y)).toReal : ℂ) * u.val.val Y := by
  let w (x : Torus b.side) := C - f x
  let hw : Measurable w := measurable_const.sub hf
  let hw₀ (x : Torus b.side) : 0 ≤ w x := sub_nonneg.mpr (hfC x)
  let U := staticProbePathOperator b (.hardSphere a) hw hw₀ ht u.val.val
  let q := Real.exp (t * C * b.particles)
  change (q : ℂ) • U =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul (q : ℂ) U, staticProbePathOperator_ae_row b (.hardSphere a) hw hw₀ ht u.val.val]
    with X hScale hRow
  rw [hScale, Pi.smul_apply, smul_eq_mul]
  change U X = _ at hRow
  rw [hRow, ← staticProbeRowAverage_eq_inner, ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro Y
  change (q : ℂ) * (staticProbeKernel b (.hardSphere a) t w (X, Y) * u.val.val Y) =
    ((staticFieldEndpointKernel b (.hardSphere a) t f t (X, Y)).toReal : ℂ) * u.val.val Y
  rw [wholePeriodInteractingFieldKernel_attractive_eq_complement b (.hardSphere a) t hf hf₀ hfC,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), Complex.ofReal_mul]
  change (q : ℂ) * (((wholePeriodInteractingFieldKernel b (.hardSphere a) t w (X, Y)).toReal : ℂ) * u.val.val Y) = _
  exact (mul_assoc _ _ _).symm

/-- The physical compensated heat has the shifted eigenvalues at the dyadic segment and
complementary windows of the same thermal reference. -/
theorem staticProbeAttractiveHeat_dyadicMultiple_apply_of_complement (b : Box) (a : {a : ℝ // 0 < a})
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) (u : HardSphereL2 b a.val) {E : ℝ}
    (hEigen : staticProbeHardSphereHeat b a (measurable_const.sub hf) (fun x ↦ sub_nonneg.mpr (hfC x)) ht u =
      (Real.exp (-t * E) : ℂ) • u) (p n : ℕ) :
    let s := ((n : ℝ) + 1) * (t * (1 / 2 : ℝ) ^ p)
    staticProbeAttractiveHeat b a hf hfC (natMultiple_pos (dyadicTime_pos ht p) n) u =
      (Real.exp (-s * (E - C * b.particles)) : ℂ) • u := by
  intro s
  have hwC (x : Torus b.side) : |C - f x| ≤ C := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hfC x))]
    exact sub_le_self _ (hf₀ x)
  have h := staticProbeHardSphereHeat_dyadicMultiple_apply_of_apply b a (measurable_const.sub hf)
    (fun x ↦ sub_nonneg.mpr (hfC x)) hwC ht u hEigen p n
  unfold staticProbeAttractiveHeat
  rw [smul_apply, h, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  apply congrArg Real.exp
  change s * C * b.particles + -s * E = -s * (E - C * b.particles)
  ring

set_option maxHeartbeats 1350000 in
/-- The complete attractive cut trace is read in the same physical eigenbasis as the mixed
time windows, without changing the original unnormalized cut measure. -/
theorem lintegral_staticProbeAttractiveCut_eq_weightedSpectralTrace (b : Box) (a : {a : ℝ // 0 < a})
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {g : Configuration b → ℝ} (hg : Measurable g) (hg₀ : ∀ X, 0 ≤ g X)
    {D : ℝ} (hD : ∀ X, g X ≤ D) (hLp : MemLp (fun X ↦ (g X : ℂ)) ∞ volume)
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) X, g (relabelConfiguration b σ X) = g X) :
    let w (x : Torus b.side) := C - f x
    let hw : Measurable w := measurable_const.sub hf
    let hw₀ : ∀ x, 0 ≤ w x := fun x ↦ sub_nonneg.mpr (hfC x)
    let hwC : ∀ x, |w x| ≤ C := fun x ↦ (abs_of_nonneg (hw₀ x)).trans_le (sub_le_self _ (hf₀ x))
    let hwc : ∀ᵐ x ∂volume, ContinuousAt w x := hfc.mono (fun _ hx ↦ continuousAt_const.sub hx)
    let S := staticProbeSpectralResolution b a hw hwc hw₀ hwC (half_pos (inv_pos.mpr T.property))
    (∫⁻ p, ENNReal.ofReal (g p.2.1.1 ^ 2) ∂canonicalStaticFieldLoopMeasure b (.hardSphere a) T f 1) =
      ∑' i, ENNReal.ofReal (boltzmannWeight (fun i ↦ S.energy i - C * b.particles) T i *
        ∫ X, g X ^ 2 * ‖(S.basis i).val.val X‖ ^ 2) := by
  intro w hw hw₀ hwC hwc S
  have hTr := lintegral_staticProbeCut_eq_weightedSpectralTrace b a T hw hw₀ hg hg₀ hD hLp hSym
    S.basis S.energy S.heat_eigen
  rw [canonicalStaticFieldLoopMeasure_attractive_eq_complement b (.hardSphere a) T hf hf₀ hfC,
    lintegral_smul_measure, smul_eq_mul, hTr, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro i
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc]
  congr 2
  rw [boltzmannWeight, boltzmannWeight, ← Real.exp_add]
  apply congrArg Real.exp
  ring

end
end BoseEinstein
