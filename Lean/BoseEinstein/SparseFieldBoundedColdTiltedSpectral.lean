import BoseEinstein.SparseFieldColdTiltedSpectral
import BoseEinstein.StaticProbeBoundedGibbsState

/-! The attractive short-window heat spectra for bounded repulsion. -/
namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal ComplexConjugate InnerProductSpace
open private dyadicTime_pos from BoseEinstein.StaticProbeHardSphereEigen
open private natMultiple_pos from BoseEinstein.SparseFieldColdTiltedSpectral
open private staticProbeKernel staticProbeRowAverage_eq_inner from BoseEinstein.StaticProbePathOperator

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1000000 in
/-- Positive integer multiples use the same physical heat eigenvectors. -/
theorem staticProbeBoundedHeat_natMultiple_apply_of_apply (b : Box) (p : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) (x : BosonicL2 b) {E : ℝ}
    (hx : staticProbeBoundedHeat b p hw hw₀ ht x = (Real.exp (-t * E) : ℂ) • x) (n : ℕ) :
    staticProbeBoundedHeat b p hw hw₀ (natMultiple_pos ht n) x =
      (Real.exp (-(((n : ℝ) + 1) * t) * E) : ℂ) • x := by
  let A (u : {u : ℝ // 0 < u}) := staticProbeBoundedHeat b p hw hw₀ u.property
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
    change staticProbeBoundedHeat b p hw hw₀ (add_pos (natMultiple_pos ht n) ht) x = _
    rw [staticProbeBoundedHeat_add b p hw hw₀ hwC (natMultiple_pos ht n) ht, ContinuousLinearMap.comp_apply, hx, map_smul, ih,
      smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, hTime]
    congr 2
    ring

/-- For a common positive thermal reference time, the physical heat eigenbasis applies to
every positive integral multiple of a dyadic subinterval. -/
theorem staticProbeBoundedHeat_dyadicMultiple_apply_of_apply (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) (x : BosonicL2 b) {E : ℝ}
    (hx : staticProbeBoundedHeat b v hw hw₀ ht x = (Real.exp (-t * E) : ℂ) • x) (p n : ℕ) :
    let s := t * (1 / 2 : ℝ) ^ p
    staticProbeBoundedHeat b v hw hw₀ (natMultiple_pos (dyadicTime_pos ht p) n) x =
      (Real.exp (-(((n : ℝ) + 1) * s) * E) : ℂ) • x :=
  staticProbeBoundedHeat_natMultiple_apply_of_apply b v hw hw₀ hwC (dyadicTime_pos ht p) x
    (staticProbeBoundedHeat_dyadic_apply_of_apply b v hw hw₀ hwC ht x hx p) n

set_option maxHeartbeats 1600000 in
/-- The original attractive partition mass is summation of the Boltzmann weights after
subtracting the constant sector energy from the complementary repulsive spectrum. -/
theorem hasSum_staticProbeBoundedAttractiveBoltzmannWeight (b : Box) (p : BoundedRepulsion)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b (.bounded p) T)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :
    let w (x : Torus b.side) := C - f x
    let hw : Measurable w := measurable_const.sub hf
    let hw₀ : ∀ x, 0 ≤ w x := fun x ↦ sub_nonneg.mpr (hfC x)
    let hwC : ∀ x, |w x| ≤ C := fun x ↦ (abs_of_nonneg (hw₀ x)).trans_le (sub_le_self _ (hf₀ x))
    let hwc : ∀ᵐ x ∂volume, ContinuousAt w x := hfc.mono (fun _ hx ↦ continuousAt_const.sub hx)
    let S := staticProbeBoundedSpectralResolution b p hw hwc hw₀ hwC (half_pos (inv_pos.mpr T.property))
    HasSum (boltzmannWeight (fun i ↦ S.energy i - C * b.particles) T)
      (canonicalStaticFieldLoopMeasure b (.bounded p) T f 1 univ).toReal := by
  intro w hw hw₀ hwC hwc S
  let v := Interaction.bounded p
  have hSum := staticProbeBoundedSpectralBoltzmann_hasSum b p T hZ hw hw₀ hwC S.basis S.energy S.heat_eigen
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

/-- The bounded-interaction heat with the attractive one-body field, obtained by restoring the constant
energy shift on the physical bounded-interaction subspace. -/
def staticProbeBoundedAttractiveHeat (b : Box) (p : BoundedRepulsion)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) : BosonicL2 b →L[ℂ] BosonicL2 b :=
  (Real.exp (t * C * b.particles) : ℂ) • staticProbeBoundedHeat b p (measurable_const.sub hf)
    (fun x ↦ sub_nonneg.mpr (hfC x)) ht

set_option maxHeartbeats 1250000 in
/-- A row of the signed attractive bridge kernel is the corresponding row of the actual
attractive heat on the symmetric bounded-interaction space. -/
theorem staticProbeBoundedAttractiveHeat_ae_row (b : Box) (p : BoundedRepulsion)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) (u : BosonicL2 b) :
    (staticProbeBoundedAttractiveHeat b p hf hfC ht u).val =ᵐ[volume] fun X ↦
      ∫ Y : Configuration b, ((staticFieldEndpointKernel b (.bounded p) t f t (X, Y)).toReal : ℂ) * u.val Y := by
  let w (x : Torus b.side) := C - f x
  let hw : Measurable w := measurable_const.sub hf
  let hw₀ (x : Torus b.side) : 0 ≤ w x := sub_nonneg.mpr (hfC x)
  let U := staticProbePathOperator b (.bounded p) hw hw₀ ht u.val
  let q := Real.exp (t * C * b.particles)
  change (q : ℂ) • U =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul (q : ℂ) U, staticProbePathOperator_ae_row b (.bounded p) hw hw₀ ht u.val]
    with X hScale hRow
  rw [hScale, Pi.smul_apply, smul_eq_mul]
  change U X = _ at hRow
  rw [hRow, ← staticProbeRowAverage_eq_inner, ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro Y
  change (q : ℂ) * (staticProbeKernel b (.bounded p) t w (X, Y) * u.val Y) =
    ((staticFieldEndpointKernel b (.bounded p) t f t (X, Y)).toReal : ℂ) * u.val Y
  rw [wholePeriodInteractingFieldKernel_attractive_eq_complement b (.bounded p) t hf hf₀ hfC,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), Complex.ofReal_mul]
  change (q : ℂ) * (((wholePeriodInteractingFieldKernel b (.bounded p) t w (X, Y)).toReal : ℂ) * u.val Y) = _
  exact (mul_assoc _ _ _).symm

/-- The physical compensated heat has the shifted eigenvalues at the dyadic segment and
complementary windows of the same thermal reference. -/
theorem staticProbeBoundedAttractiveHeat_dyadicMultiple_apply_of_complement (b : Box) (v : BoundedRepulsion)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) (u : BosonicL2 b) {E : ℝ}
    (hEigen : staticProbeBoundedHeat b v (measurable_const.sub hf) (fun x ↦ sub_nonneg.mpr (hfC x)) ht u =
      (Real.exp (-t * E) : ℂ) • u) (p n : ℕ) :
    let s := ((n : ℝ) + 1) * (t * (1 / 2 : ℝ) ^ p)
    staticProbeBoundedAttractiveHeat b v hf hfC (natMultiple_pos (dyadicTime_pos ht p) n) u =
      (Real.exp (-s * (E - C * b.particles)) : ℂ) • u := by
  intro s
  have hwC (x : Torus b.side) : |C - f x| ≤ C := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hfC x))]
    exact sub_le_self _ (hf₀ x)
  have h := staticProbeBoundedHeat_dyadicMultiple_apply_of_apply b v (measurable_const.sub hf)
    (fun x ↦ sub_nonneg.mpr (hfC x)) hwC ht u hEigen p n
  unfold staticProbeBoundedAttractiveHeat
  rw [smul_apply, h, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  apply congrArg Real.exp
  change s * C * b.particles + -s * E = -s * (E - C * b.particles)
  ring

set_option maxHeartbeats 1350000 in
/-- The complete attractive cut trace is read in the same physical eigenbasis as the mixed
time windows, without changing the original unnormalized cut measure. -/
theorem lintegral_staticProbeBoundedAttractiveCut_eq_weightedSpectralTrace (b : Box) (p : BoundedRepulsion)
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
    let S := staticProbeBoundedSpectralResolution b p hw hwc hw₀ hwC (half_pos (inv_pos.mpr T.property))
    (∫⁻ p, ENNReal.ofReal (g p.2.1.1 ^ 2) ∂canonicalStaticFieldLoopMeasure b (.bounded p) T f 1) =
      ∑' i, ENNReal.ofReal (boltzmannWeight (fun i ↦ S.energy i - C * b.particles) T i *
        ∫ X, g X ^ 2 * ‖(S.basis i).val X‖ ^ 2) := by
  intro w hw hw₀ hwC hwc S
  have hTr := lintegral_staticProbeBoundedCut_eq_weightedSpectralTrace b p T hw hw₀ hg hg₀ hD hLp hSym
    S.basis S.energy S.heat_eigen
  rw [canonicalStaticFieldLoopMeasure_attractive_eq_complement b (.bounded p) T hf hf₀ hfC,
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

