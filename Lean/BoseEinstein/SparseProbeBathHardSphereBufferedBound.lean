import BoseEinstein.SparseProbeBathHardSphereEndpointBound
import BoseEinstein.SparseProbeBathEndpointHeatColumns

/-! # The hard-sphere physical bath bound by two smoothed one-body densities -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private sparseProbeTagSplit from BoseEinstein.SparseProbeBufferedBathIntensity
open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss
open private measurable_canonicalStaticFieldCutOneBodyDensity' from BoseEinstein.SparseFieldColdNormalizedOneBody

noncomputable section

set_option maxHeartbeats 1200000 in
private theorem sparseProbe_heatColumnSum_moments (L : SideLength) {δ : ℝ} (hδ : 0 < δ)
    (x y : Torus L) (K : ℝ≥0∞) (hReturn : ∀ z, freeTorusHeatKernel L (δ + δ) z z ≤ K) :
    let G (z : Torus L) := freeTorusHeatKernel L δ x z + freeTorusHeatKernel L δ y z
    let g (z : Torus L) := (G z).toReal
    (∫⁻ z, G z) = 2 ∧ (∫⁻ z, ENNReal.ofReal (g z ^ 2)) ≤ 4 * K := by
  intro G g
  let A (z : Torus L) := freeTorusHeatKernel L δ x z
  let B (z : Torus L) := freeTorusHeatKernel L δ y z
  have hA : Measurable A := measurable_freeTorusHeatKernel_right L δ x
  have hB : Measurable B := measurable_freeTorusHeatKernel_right L δ y
  constructor
  · change (∫⁻ z, A z + B z) = 2
    rw [lintegral_add_left hA, lintegral_freeTorusHeatKernel_right L hδ x,
      lintegral_freeTorusHeatKernel_right L hδ y]
    norm_num
  have hSqA : Measurable (fun z ↦ ENNReal.ofReal ((A z).toReal ^ 2)) := (hA.ennreal_toReal.pow_const 2).ennreal_ofReal
  have hSqB : Measurable (fun z ↦ ENNReal.ofReal ((B z).toReal ^ 2)) := (hB.ennreal_toReal.pow_const 2).ennreal_ofReal
  calc
    _ ≤ ∫⁻ z, 2 * (ENNReal.ofReal ((A z).toReal ^ 2) + ENNReal.ofReal ((B z).toReal ^ 2)) := by
      apply lintegral_mono
      intro z
      have hEq : g z = (A z).toReal + (B z).toReal := ENNReal.toReal_add
        (freeTorusHeatKernel_ne_top L hδ _ _) (freeTorusHeatKernel_ne_top L hδ _ _)
      change ENNReal.ofReal (g z ^ 2) ≤ 2 * (ENNReal.ofReal ((A z).toReal ^ 2) + ENNReal.ofReal ((B z).toReal ^ 2))
      rw [hEq, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg ((A z).toReal - (B z).toReal)])
    _ = 2 * (freeTorusHeatKernel L (δ + δ) x x + freeTorusHeatKernel L (δ + δ) y y) := by
      have hSq : Measurable (fun z ↦ ENNReal.ofReal ((A z).toReal ^ 2) + ENNReal.ofReal ((B z).toReal ^ 2)) :=
        hSqA.add hSqB
      rw [lintegral_const_mul _ hSq, lintegral_add_left hSqA]
      have hA' : (∫⁻ z, ENNReal.ofReal ((A z).toReal ^ 2)) = freeTorusHeatKernel L (δ + δ) x x := by
        rw [← lintegral_freeTorusHeatKernel_convolution L hδ hδ x x]
        apply lintegral_congr
        intro z
        rw [freeTorusHeatKernel_symm L δ z x, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (freeTorusHeatKernel_ne_top L hδ x z), pow_two]
      have hB' : (∫⁻ z, ENNReal.ofReal ((B z).toReal ^ 2)) = freeTorusHeatKernel L (δ + δ) y y := by
        rw [← lintegral_freeTorusHeatKernel_convolution L hδ hδ y y]
        apply lintegral_congr
        intro z
        rw [freeTorusHeatKernel_symm L δ z y, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (freeTorusHeatKernel_ne_top L hδ y z), pow_two]
      rw [hA', hB']
    _ ≤ 4 * K := (mul_le_mul' le_rfl (add_le_add (hReturn x) (hReturn y))).trans_eq (by ring)

set_option maxHeartbeats 2300000 in
/-- With the enlarged arc on the dyadic clock, the physical hard-sphere
bath multiplier is bounded by the same smoothed density on both endpoints. -/
theorem sparseProbeHardSphereBufferedBathKernel_le_smoothed (b : Box) {m : ℕ}
    (hm : m + 1 ≤ b.particles) (a : {a : ℝ // 0 < a}) (T : Temperature) (p : ℕ)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (hZA : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZB : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) (μ : ℝ)
    {s δ : ℝ} (hδ : 0 < δ) (hTime : δ + (s + δ) = coldDyadicWindow T p)
    (K : ℝ≥0∞) (hReturn : ∀ z, freeTorusHeatKernel b.side (δ + δ) z z ≤ K)
    (pin : LabelledEndpoints ((b.withParticles (m + 1)).withParticles 1)) :
    let B := b.withParticles (m + 1)
    let v := Interaction.hardSphere a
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
  let g (z : Torus b.side) := (G z).toReal
  let t := coldDyadicWindow T p
  let r := t / T.val⁻¹
  let i : Fin (b.particles + 1) := ⟨m, by omega⟩
  let j : Fin (b.particles + 1) := ⟨m + 1, by omega⟩
  let ρ (k : Fin (b.particles + 1)) (z : Torus b.side) := ENNReal.ofReal (q k) *
    canonicalStaticFieldCutOneBodyDensity (b.withParticles k) v T w (-1) z
  let Z := (canonicalStaticFieldLoopMeasure B v T w (-1) univ)⁻¹
  let S := sparseProbeTiltedArcRankOneTest B m (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin B.particles) v w t (T.val⁻¹ - t) G
  have hw : Measurable w := measurable_const.sub hf
  have hG : Measurable G := (measurable_freeTorusHeatKernel_right b.side δ x).add
    (measurable_freeTorusHeatKernel_right b.side δ y)
  have hg : Measurable g := hG.ennreal_toReal
  have hg₀ (z) : 0 ≤ g z := ENNReal.toReal_nonneg
  have hgEq (z) : ENNReal.ofReal (g z) = G z := ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr
    ⟨freeTorusHeatKernel_ne_top b.side hδ _ _, freeTorusHeatKernel_ne_top b.side hδ _ _⟩)
  obtain ⟨L, hL, hBound⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hδ
  have hgM (z) : g z ≤ (L + L).toReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hL, hL⟩)
    (add_le_add (hBound x z) (hBound y z))
  let ν : Measure (Torus b.side) := volume
  have hLp : MemLp (fun z ↦ (g z : ℂ)) 2 ν :=
    MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hg).aestronglyMeasurable (L + L).toReal
      (Eventually.of_forall (fun z ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hg₀ z)]; exact hgM z))
  let u := hLp.toLp (fun z ↦ (g z : ℂ))
  have hu := hLp.coeFn_toLp
  have hq (k : Fin (b.particles + 1)) : staticFieldSectorWeight b (.hardSphere a) T f 1 (μ - C) k = q k :=
    staticFieldSectorWeight_complement_shift b v T hf hf₀ hfC μ k
  have hPacket := sparseProbeHardSphereRankOneTest_le_weightedCut b hm a T p hZ hZA hZB
    hf hfc hf₀ hfC (μ - C) u hg hg₀ ENNReal.toReal_nonneg hgM hu
  simp only [hq, hgEq, sub_add_cancel] at hPacket
  let d := ∫⁻ z, ENNReal.ofReal (g z ^ 2)
  have hmom := sparseProbe_heatColumnSum_moments b.side hδ x y K hReturn
  have hMass : (∫⁻ z, G z) = 2 := hmom.1
  have hPacket' : qB * Z * ((m + 1 : ℕ) : ℝ≥0∞) * S ≤
      ENNReal.ofReal (Real.exp (μ * t)) *
        (ENNReal.ofReal (1 - r) * (2 * ∫⁻ z, G z * ρ j z) +
          ENNReal.ofReal r * (d + 2 * ∫⁻ z, G z * ρ i z)) := by
    change qB * Z * ((m + 1 : ℕ) : ℝ≥0∞) * S ≤ ENNReal.ofReal (Real.exp (μ * t)) *
      (ENNReal.ofReal (1 - r) * ((∫⁻ z, G z) * ∫⁻ z, G z * ρ j z) +
        ENNReal.ofReal r * (d + (∫⁻ z, G z) * ∫⁻ z, G z * ρ i z)) at hPacket
    rwa [hMass] at hPacket
  have hBoundK : sparseProbeBufferedBathKernel B (m := m) rfl v T w s δ pin ≤
      ((m + 1 : ℕ) : ℝ≥0∞) * S := by
    unfold sparseProbeBufferedBathKernel
    rw [hTime]
    calc
      _ ≤ ∑ _ : Fin B.particles, S := by
        apply Finset.sum_le_sum
        intro k _
        let e := sparseProbeTagSplit B (m := m) rfl k
        exact (sparseProbeFreeRightLeftBuffer_removedArc_le_rankOne B m e v hw t (T.val⁻¹ - t) δ pin).trans_eq
          (sparseProbeTiltedArcRankOneTest_relabel B m e finSumFinEquiv v hw t (T.val⁻¹ - t) hG)
      _ = _ := by simp [B, nsmul_eq_mul]
  have hρ (k : Fin (b.particles + 1)) : Measurable (ρ k) :=
    (measurable_canonicalStaticFieldCutOneBodyDensity' (b.withParticles k) v T hw (-1)).const_mul _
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
  have hFinal : ENNReal.ofReal (1 - r) * (2 * ∫⁻ z, G z * ρ j z) +
        ENNReal.ofReal r * (d + 2 * ∫⁻ z, G z * ρ i z) ≤ 2 * (1 + K) * (D x + D y) := by
    calc
      _ ≤ (2 * ∫⁻ z, G z * ρ j z) + (4 * K + 2 * ∫⁻ z, G z * ρ i z) :=
        add_le_add (mul_le_of_le_one_left' hB₀)
          ((mul_le_of_le_one_left' hR).trans (add_le_add hmom.2 le_rfl))
      _ = 4 * K + 2 * U := by unfold U; rw [mul_add]; ac_rfl
      _ ≤ 2 * (1 + K) * (D x + D y) := by
        rw [hD, mul_add (2 * (1 + K))]
        have hConst : 4 * K ≤ 2 * (1 + K) * 2 := by
          have h : 2 * K * 2 ≤ 2 * (1 + K) * 2 :=
            mul_le_mul' (mul_le_mul' le_rfl le_add_self) le_rfl
          exact (show 4 * K = 2 * K * 2 by ring) ▸ h
        exact add_le_add hConst (mul_le_mul' (le_mul_of_one_le_right' (le_self_add (a := (1 : ℝ≥0∞)))) le_rfl)
  calc
    _ ≤ qB * Z * (((m + 1 : ℕ) : ℝ≥0∞) * S) := mul_le_mul' le_rfl hBoundK
    _ ≤ _ := by
      rw [← mul_assoc, mul_assoc (ENNReal.ofReal (Real.exp (μ * t)))]
      exact hPacket'.trans (mul_le_mul' le_rfl hFinal)

/-- The actual tilted hard-sphere bath intensity has the forward and
backward Wiener domination used in the aggregate contact count. -/
theorem sparseProbeHardSphereBathIntensity_le_smoothed (b : Box) {m : ℕ}
    (hm : m + 1 ≤ b.particles) (a : {a : ℝ // 0 < a}) (T : Temperature) (p : ℕ)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (hZA : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZB : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) (μ : ℝ)
    (branch : Bool) (a₀ d : Time) (ha₁ : (a₀ : ℝ) < 1) (hd₀ : 0 < (d : ℝ))
    {δ : ℝ} (hδ : 0 < δ) (hTime : δ + (sparseProbeBathBinDuration T a₀ d + δ) = coldDyadicWindow T p)
    (K : ℝ≥0∞) (hReturn : ∀ z, freeTorusHeatKernel b.side (δ + δ) z z ≤ K) :
    let B := b.withParticles (m + 1)
    let v := Interaction.hardSphere a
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
  exact sparseProbeBathIntensity_le_orientedFree_of_endpoint B (m := m) rfl v T hw hw₀ hwC hZB
    qB branch a₀ d ha₁ hd₀ hδ hRest (measurable_sparseProbeSmoothedBathDensity B v T hw δ qB qA) _
    (sparseProbeHardSphereBufferedBathKernel_le_smoothed b hm a T p hZ hZA hZB hf hfc hf₀ hfC μ hδ hTime K hReturn)

end
end BoseEinstein
