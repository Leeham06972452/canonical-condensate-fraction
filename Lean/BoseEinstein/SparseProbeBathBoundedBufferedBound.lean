import BoseEinstein.SparseProbeBathBoundedEndpointBound
import BoseEinstein.SparseProbeBathBufferClock

/-! The exact bounded FK bath multiplier is controlled by its two smoothed cut densities. -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private sparseProbeTagSplit from BoseEinstein.SparseProbeBufferedBathIntensity
open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
open private measurable_canonicalStaticFieldCutOneBodyDensity' from BoseEinstein.SparseFieldColdNormalizedOneBody
open private sparseProbe_heatColumnSum_moments from BoseEinstein.SparseProbeBathHardSphereBufferedBound

noncomputable section

private theorem sparseProbeTiltedArcRankOneTest_double (b : Box) (m : ℕ)
    (e : Fin m ⊕ Fin 1 ≃ Fin b.particles) (v : Interaction) (w : Torus b.side → ℝ)
    (t h : ℝ) (f : Torus b.side → ℝ≥0∞) :
    sparseProbeTiltedArcRankOneTest b m e v w t h (fun x ↦ 2 * f x) =
      4 * sparseProbeTiltedArcRankOneTest b m e v w t h f := by
  unfold sparseProbeTiltedArcRankOneTest
  rw [← lintegral_const_mul' _ _ (by norm_num : (4 : ℝ≥0∞) ≠ ∞)]
  apply lintegral_congr
  intro p
  dsimp only
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
  ac_rfl

set_option maxHeartbeats 2800000 in
/-- The physical bounded-repulsion bath multiplier is bounded by the
same smoothed density at both endpoints. -/
theorem sparseProbeBoundedBufferedBathKernel_le_smoothed (b : Box) {m : ℕ}
    (hm : m + 1 ≤ b.particles) (a : BoundedRepulsion) (T : Temperature) (p : ℕ)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) (μ : ℝ)
    {s δ : ℝ} (hδ : 0 < δ) (hTime : δ + (s + δ) = coldDyadicWindow T p)
    (K : ℝ≥0∞) (hReturn : ∀ z, freeTorusHeatKernel b.side (δ + δ) z z ≤ K)
    (pin : LabelledEndpoints ((b.withParticles (m + 1)).withParticles 1)) :
    let B := b.withParticles (m + 1)
    let v := Interaction.bounded a
    let w (x : Torus b.side) := C - f x
    let q := staticFieldSectorWeight b v T w (-1) μ
    let qA := ENNReal.ofReal (q ⟨m, by omega⟩)
    let qB := ENNReal.ofReal (q ⟨m + 1, by omega⟩)
    let D := sparseProbeSmoothedBathDensity B v T w δ qB qA
    (qB * (canonicalStaticFieldLoopMeasure B v T w (-1) univ)⁻¹) *
      sparseProbeBufferedBathKernel B (m := m) rfl v T w s δ pin ≤
        (ENNReal.ofReal (Real.exp (μ * coldDyadicWindow T p)) * (2 * (1 + K))) *
          (D (pin.1 0) + D (pin.2 0)) := by
  intro B v w q qA qB D
  let x := pin.1 0
  let y := pin.2 0
  let G (z : Torus b.side) := freeTorusHeatKernel b.side δ x z + freeTorusHeatKernel b.side δ y z
  let g (z : Torus b.side) := (G z).toReal / 2
  let H (z : Torus b.side) := ENNReal.ofReal (g z)
  let t := coldDyadicWindow T p
  let r := t / T.val⁻¹
  let i : Fin (b.particles + 1) := ⟨m, by omega⟩
  let j : Fin (b.particles + 1) := ⟨m + 1, by omega⟩
  let ρ (k : Fin (b.particles + 1)) (z : Torus b.side) := ENNReal.ofReal (q k) *
    canonicalStaticFieldCutOneBodyDensity (b.withParticles k) v T w (-1) z
  let Z := (canonicalStaticFieldLoopMeasure B v T w (-1) univ)⁻¹
  let S := sparseProbeTiltedArcRankOneTest B m finSumFinEquiv v w t (T.val⁻¹ - t) H
  have hw : Measurable w := measurable_const.sub hf
  have hG : Measurable G := (measurable_freeTorusHeatKernel_right b.side δ x).add
    (measurable_freeTorusHeatKernel_right b.side δ y)
  have hg : Measurable g := hG.ennreal_toReal.div_const 2
  have hg₀ (z) : 0 ≤ g z := div_nonneg ENNReal.toReal_nonneg (by norm_num)
  have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hGfin (z) : G z ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨freeTorusHeatKernel_ne_top b.side hδ _ _, freeTorusHeatKernel_ne_top b.side hδ _ _⟩
  have hH (z) : H z = 2⁻¹ * G z := by
    unfold H g
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)⁻¹),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal (hGfin z)]
  have hDouble : G = fun z ↦ 2 * H z := by
    funext z
    rw [hH, ← mul_assoc, h2, one_mul]
  obtain ⟨L, hL, hBound⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hδ
  have hgM (z) : g z ≤ (L + L).toReal := by
    exact (div_le_self ENNReal.toReal_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans
      (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hL, hL⟩) (add_le_add (hBound x z) (hBound y z)))
  let ν : Measure (Torus b.side) := volume
  have hLp : MemLp (fun z ↦ (g z : ℂ)) 2 ν :=
    MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hg).aestronglyMeasurable (L + L).toReal
      (Eventually.of_forall (fun z ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hg₀ z)]; exact hgM z))
  let u := hLp.toLp (fun z ↦ (g z : ℂ))
  have hu := hLp.coeFn_toLp
  have hmom := sparseProbe_heatColumnSum_moments b.side hδ x y K hReturn
  have hMassG : (∫⁻ z, G z) = 2 := hmom.1
  have hMass : (∫⁻ z, H z) ≤ 1 := by
    simp_rw [hH]
    rw [lintegral_const_mul _ hG, hMassG, mul_comm, h2]
  let d := ∫⁻ z, ENNReal.ofReal (g z ^ 2)
  have h4 : (4 : ℝ≥0∞) * 4⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hRing : d ≤ K := by
    have hEq (z) : ENNReal.ofReal (g z ^ 2) = 4⁻¹ * ENNReal.ofReal ((G z).toReal ^ 2) := by
      unfold g
      rw [div_pow, div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num : 0 ≤ ((2 : ℝ) ^ 2)⁻¹)]
      rw [ENNReal.ofReal_inv_of_pos (by positivity : 0 < (2 : ℝ) ^ 2)]
      norm_num
    have hBound' : (∫⁻ z, ENNReal.ofReal ((G z).toReal ^ 2)) ≤ 4 * K := hmom.2
    unfold d
    simp_rw [hEq]
    rw [lintegral_const_mul _ (hG.ennreal_toReal.pow_const 2).ennreal_ofReal]
    exact (mul_le_mul' le_rfl hBound').trans_eq (by rw [← mul_assoc, mul_comm (4⁻¹ : ℝ≥0∞), h4, one_mul])
  have hPacket : qB * Z * ((m + 1 : ℕ) : ℝ≥0∞) * S ≤
      ENNReal.ofReal (Real.exp (μ * t)) *
        (ENNReal.ofReal (1 - r) * (∫⁻ z, H z * ρ j z) + ENNReal.ofReal r * (d + ∫⁻ z, H z * ρ i z)) :=
    sparseProbeBoundedRankOneTest_le_weightedCut b hm a T p hf hfc hf₀ hfC μ u hg hg₀ ENNReal.toReal_nonneg hgM hu hMass
  have hBoundK : sparseProbeBufferedBathKernel B (m := m) rfl v T w s δ pin ≤
      ((m + 1 : ℕ) : ℝ≥0∞) * (4 * S) := by
    unfold sparseProbeBufferedBathKernel
    rw [hTime]
    calc
      _ ≤ ∑ _ : Fin B.particles, 4 * S := by
        apply Finset.sum_le_sum
        intro k _
        let e := sparseProbeTagSplit B (m := m) rfl k
        refine (sparseProbeFreeRightLeftBuffer_removedArc_le_rankOne B m e v hw t (T.val⁻¹ - t) δ pin).trans_eq ?_
        rw [sparseProbeTiltedArcRankOneTest_relabel B m e finSumFinEquiv v hw t (T.val⁻¹ - t) hG, hDouble]
        exact sparseProbeTiltedArcRankOneTest_double B m finSumFinEquiv v w t (T.val⁻¹ - t) H
      _ = _ := by simp [B, nsmul_eq_mul]
  have hρ (k : Fin (b.particles + 1)) : Measurable (ρ k) :=
    (measurable_canonicalStaticFieldCutOneBodyDensity' (b.withParticles k) v T hw (-1)).const_mul _
  have hConv (k : Fin (b.particles + 1)) :
      (∫⁻ z, H z * ρ k z) = 2⁻¹ * ∫⁻ z, G z * ρ k z := by
    simp_rw [hH, mul_assoc]
    have hMeas : Measurable (fun z ↦ G z * ρ k z) := hG.mul (hρ k)
    exact lintegral_const_mul _ hMeas
  have hSum : (∫⁻ z, G z * ρ j z) + ∫⁻ z, G z * ρ i z =
      ((∫⁻ z, freeTorusHeatKernel b.side δ x z * (ρ j z + ρ i z)) +
        ∫⁻ z, freeTorusHeatKernel b.side δ y z * (ρ j z + ρ i z)) := by
    have hJ : Measurable (fun z ↦ G z * ρ j z) := hG.mul (hρ j)
    rw [← lintegral_add_left hJ]
    simp_rw [← mul_add, G, add_mul]
    have hLeft : Measurable (fun z ↦ freeTorusHeatKernel b.side δ x z * (ρ j z + ρ i z)) :=
      (measurable_freeTorusHeatKernel_right b.side δ x).mul ((hρ j).add (hρ i))
    exact lintegral_add_left hLeft _
  let U := (∫⁻ z, G z * ρ j z) + ∫⁻ z, G z * ρ i z
  have hD : D x + D y = 2 + U := by
    unfold D sparseProbeSmoothedBathDensity
    have hPred : B.particles - 1 = m := Nat.add_sub_cancel m 1
    rw [hPred]
    unfold U
    rw [hSum, ← show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    ac_rfl
  have hr : r ≤ 1 := (div_le_one₀ (inv_pos.mpr T.property)).mpr (coldDyadicWindow_lt_period T p).le
  have hR : ENNReal.ofReal r ≤ 1 := (ENNReal.ofReal_le_ofReal hr).trans_eq ENNReal.ofReal_one
  have hB₀ : ENNReal.ofReal (1 - r) ≤ 1 :=
    (ENNReal.ofReal_le_ofReal (sub_le_self _ (div_nonneg (coldDyadicWindow_pos T p).le (inv_nonneg.mpr T.property.le)))).trans_eq
      ENNReal.ofReal_one
  have hFinal : 4 * (ENNReal.ofReal (1 - r) * (∫⁻ z, H z * ρ j z) +
        ENNReal.ofReal r * (d + ∫⁻ z, H z * ρ i z)) ≤ 2 * (1 + K) * (D x + D y) := by
    calc
      _ ≤ 4 * ((∫⁻ z, H z * ρ j z) + (K + ∫⁻ z, H z * ρ i z)) :=
        mul_le_mul' le_rfl (add_le_add (mul_le_of_le_one_left' hB₀)
          ((mul_le_of_le_one_left' hR).trans (add_le_add hRing le_rfl)))
      _ = 4 * K + 2 * U := by
        rw [hConv i, hConv j]
        unfold U
        have hScale : (4 : ℝ≥0∞) * 2⁻¹ = 2 := by
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc, h2, mul_one]
        rw [mul_add, mul_add, ← mul_assoc, hScale, ← mul_assoc, hScale, mul_add]
        ac_rfl
      _ ≤ 2 * (1 + K) * (D x + D y) := by
        rw [hD, mul_add (2 * (1 + K))]
        have hConst : 4 * K ≤ 2 * (1 + K) * 2 := by
          have h : 2 * K * 2 ≤ 2 * (1 + K) * 2 :=
            mul_le_mul' (mul_le_mul' le_rfl le_add_self) le_rfl
          exact (show 4 * K = 2 * K * 2 by ring) ▸ h
        exact add_le_add hConst (mul_le_mul' (le_mul_of_one_le_right' (le_self_add (a := (1 : ℝ≥0∞)))) le_rfl)
  calc
    _ ≤ qB * Z * (((m + 1 : ℕ) : ℝ≥0∞) * (4 * S)) := mul_le_mul' le_rfl hBoundK
    _ = 4 * (qB * Z * ((m + 1 : ℕ) : ℝ≥0∞) * S) := by ac_rfl
    _ ≤ _ := by
      refine (mul_le_mul' le_rfl hPacket).trans ?_
      rw [mul_left_comm (4 : ℝ≥0∞), mul_assoc (ENNReal.ofReal (Real.exp (μ * t)))]
      exact mul_le_mul' le_rfl hFinal

/-- Forward and backward Wiener domination of the bounded tilted bath
at any positive bin with the enlarged arc on the dyadic clock. -/
theorem sparseProbeBoundedBathIntensity_le_smoothed (b : Box) {m : ℕ}
    (hm : m + 1 ≤ b.particles) (a : BoundedRepulsion) (T : Temperature) (p : ℕ)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) (μ : ℝ)
    (branch : Bool) (a₀ d : Time) (ha₁ : (a₀ : ℝ) < 1) (hd₀ : 0 < (d : ℝ))
    {δ : ℝ} (hδ : 0 < δ) (hTime : δ + (sparseProbeBathBinDuration T a₀ d + δ) = coldDyadicWindow T p)
    (K : ℝ≥0∞) (hReturn : ∀ z, freeTorusHeatKernel b.side (δ + δ) z z ≤ K) :
    let B := b.withParticles (m + 1)
    let v := Interaction.bounded a
    let w (x : Torus b.side) := C - f x
    let q := staticFieldSectorWeight b v T w (-1) μ
    let qA := ENNReal.ofReal (q ⟨m, by omega⟩)
    let qB := ENNReal.ofReal (q ⟨m + 1, by omega⟩)
    let D := sparseProbeSmoothedBathDensity B v T w δ qB qA
    let s := sparseProbeBathBinDuration T a₀ d
    sparseProbeBathIntensity B v T w qB branch a₀ d ≤
        (ENNReal.ofReal (Real.exp (μ * coldDyadicWindow T p)) * (2 * (1 + K))) •
          (sparseProbeFreeBathLaw B.side s D false + sparseProbeFreeBathLaw B.side s D true) := by
  intro B v w q qA qB D s
  have hw : Measurable w := measurable_const.sub hf
  have hw₀ (x) : 0 ≤ w x := sub_nonneg.mpr (hfC x)
  have hwC (x) : |w x| ≤ C := (abs_of_nonneg (hw₀ x)).trans_le (sub_le_self _ (hf₀ x))
  have hRest : 0 < T.val⁻¹ - (δ + (s + δ)) := by
    rw [hTime]
    exact sub_pos.mpr (coldDyadicWindow_lt_period T p)
  exact sparseProbeBathIntensity_le_orientedFree_of_endpoint B (m := m) rfl v T hw hw₀ hwC
    (boundedPartitionFunction_pos B a T) qB branch a₀ d ha₁ hd₀ hδ hRest
    (measurable_sparseProbeSmoothedBathDensity B v T hw δ qB qA) _
    (sparseProbeBoundedBufferedBathKernel_le_smoothed b hm a T p hf hfc hf₀ hfC μ hδ hTime K hReturn)

/-- A single finite constant controls the physical bounded bath on all
sufficiently small positive bins, with comparable buffers. -/
theorem exists_sparseProbeBoundedBathIntensity_le_uniform {b₀ M : ℝ} (h₀ : 0 < b₀) (hM : 0 ≤ M) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (b : Box) {m : ℕ} (hm : m + 1 ≤ b.particles)
      (a : BoundedRepulsion) (T : Temperature), b₀ ≤ T.val⁻¹ → 2 * b₀ ≤ b.side.val ^ 2 →
      ∀ {f : Torus b.side → ℝ}, Measurable f → (∀ᵐ x ∂volume, ContinuousAt f x) →
      ∀ {C : ℝ}, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ C) →
      ∀ {μ : ℝ}, μ ≤ M → ∀ (branch : Bool) (a₀ d : Time), (a₀ : ℝ) < 1 → 0 < (d : ℝ) →
      let s := sparseProbeBathBinDuration T a₀ d
      s ≤ b₀ / 4 →
      let B := b.withParticles (m + 1)
      let v := Interaction.bounded a
      let w (x : Torus b.side) := C - f x
      let q := staticFieldSectorWeight b v T w (-1) μ
      let qA := ENNReal.ofReal (q ⟨m, by omega⟩)
      let qB := ENNReal.ofReal (q ⟨m + 1, by omega⟩)
      ∃ δ : ℝ, b₀ / 8 ≤ δ ∧ δ ≤ b₀ ∧
        let D := sparseProbeSmoothedBathDensity B v T w δ qB qA
        sparseProbeBathIntensity B v T w qB branch a₀ d ≤
          K • (sparseProbeFreeBathLaw B.side s D false + sparseProbeFreeBathLaw B.side s D true) := by
  obtain ⟨R, hR, hReturn⟩ := exists_sparseProbeBathBufferReturnBound h₀
  let K := ENNReal.ofReal (Real.exp (M * (2 * b₀))) * (2 * (1 + R))
  have hK : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hR⟩))
  refine ⟨K, hK, ?_⟩
  intro b m hm a T hβ hSide f hf hfc C hf₀ hfC μ hμ branch a₀ d ha₁ hd₀ s hs B v w q qA qB
  have hs₀ : 0 ≤ s := mul_nonneg (mul_nonneg (div_nonneg (inv_nonneg.mpr T.property.le)
    (by norm_num)) (sub_nonneg.mpr ha₁.le)) hd₀.le
  obtain ⟨p, δ, hLo, hHi, hTime, hT⟩ := exists_sparseProbeBathBufferClock T h₀ hβ hs₀ hs
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hLo
  refine ⟨δ, hLo, hHi, ?_⟩
  intro D
  have hBound := sparseProbeBoundedBathIntensity_le_smoothed b hm a T p hf hfc hf₀ hfC μ branch a₀ d
    ha₁ hd₀ hδ hTime R (hReturn b.side hSide hLo hHi)
  refine hBound.trans ?_
  have hFactor : ENNReal.ofReal (Real.exp (μ * coldDyadicWindow T p)) * (2 * (1 + R)) ≤ K := by
    apply mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) le_rfl
    exact (mul_le_mul_of_nonneg_right hμ (coldDyadicWindow_pos T p).le).trans
      (mul_le_mul_of_nonneg_left hT hM)
  intro S
  rw [Measure.smul_apply, Measure.smul_apply]
  exact mul_le_mul' hFactor le_rfl

end
end BoseEinstein
