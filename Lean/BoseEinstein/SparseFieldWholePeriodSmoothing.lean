import BoseEinstein.SparseFieldOpenBathDiagonal
import BoseEinstein.SparseFieldTorusKernel

/-! The many-period smoothing bound for the tested long-cycle contribution. -/

namespace BoseEinstein

open MeasureTheory Set Function
open OAI.HardSphere
open scoped ENNReal

open private measurable_wholePeriodInteractingFieldKernel from BoseEinstein.SparseFieldTiltedStationarity
open private measurable_wholePeriodOneParticleFieldKernel from BoseEinstein.SparseFieldWholePeriodRemoval

noncomputable section

private theorem measurable_wholePeriodOpenBathWeight (b : Box) (v : Interaction) (t : ℝ)
    {w : Torus b.side → ℝ} (hw : Measurable w) (root : Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) :
    Measurable (fun q : Torus b.side × Torus b.side ↦ wholePeriodOpenBathWeight b v t w root σ q.1 q.2) := by
  let Q := Torus b.side × Torus b.side
  let P := Configuration b × BathConfiguration b root
  let K := wholePeriodInteractingFieldKernel b v t w
  let R := splitRootConfiguration b root
  let X (p : Q × P) := R.symm (p.1.1, p.2.2)
  let Y (p : Q × P) := R.symm (p.1.2, p.2.2)
  have hK := measurable_wholePeriodInteractingFieldKernel b v hw t
  have hX : Measurable X := R.symm.measurable.comp (measurable_fst.fst.prodMk measurable_snd.snd)
  have hY : Measurable Y := R.symm.measurable.comp (measurable_fst.snd.prodMk measurable_snd.snd)
  let F (p : Q × P) := K (p.2.1, X p) * K (p.2.1, relabelConfiguration b σ (Y p))
  have hF : Measurable F := (hK.comp (measurable_snd.fst.prodMk hX)).mul
    (hK.comp (measurable_snd.fst.prodMk ((relabelConfiguration b σ).measurable.comp hY)))
  exact hF.lintegral_prod_right'

private theorem normalizedWholePeriodBath_lintegral_le_smooth (b : Box) (v : Interaction) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w) {l : ℝ} (hl : 0 < l) (c : ℝ≥0∞)
    (hHeat : ∀ x y, wholePeriodOneParticleFieldKernel b.side l w (x, y) ≤
      c * freeTorusHeatKernel b.side l x y) {f : Torus b.side → ℝ≥0∞} (hf : Measurable f) :
    let V := (canonicalStaticFieldLoopMeasure b v T w (-1) univ)⁻¹
    let t := T.val⁻¹ / 2
    let K := wholePeriodOneParticleFieldKernel b.side l w
    let n := canonicalStaticFieldCutOneBodyDensity b v T w (-1)
    V * ((b.particles.factorial : ℝ≥0∞)⁻¹ *
      ∑ p : Fin b.particles × Equiv.Perm (Fin b.particles),
        ∫⁻ q : Torus b.side × Torus b.side, wholePeriodOpenBathWeight b v t w p.1 p.2 q.1 q.2 *
          (∫⁻ x, K (q.2, x) * (K (x, q.1) * f x)) ∂(volume.prod volume)) ≤
      ∫⁻ x : Torus b.side, f x * (c * c * ∫⁻ y, freeTorusHeatKernel b.side l x y * n y) := by
  intro V t K n
  let X := Torus b.side
  let μ : Measure X := volume
  let Q := X × X
  let P := Fin b.particles × Equiv.Perm (Fin b.particles)
  let N : ℝ≥0∞ := b.particles.factorial
  let W (q : Q) := V * ∑ root : Fin b.particles,
    wholePeriodAveragedOpenBathWeight b v t w root q.1 q.2
  let H (q : Q × X) := K (q.1.2, q.2) * (K (q.2, q.1.1) * f q.2)
  let J (q : Q) := ∫⁻ x, H (q, x) ∂μ
  let A (p : P) (q : Q) := wholePeriodOpenBathWeight b v t w p.1 p.2 q.1 q.2
  have hK : Measurable K := measurable_wholePeriodOneParticleFieldKernel b.side l hw
  have hH : Measurable H := (hK.comp (measurable_fst.snd.prodMk measurable_snd)).mul
    ((hK.comp (measurable_snd.prodMk measurable_fst.fst)).mul (hf.comp measurable_snd))
  have hJ : Measurable J := hH.lintegral_prod_right'
  have hA (p : P) : Measurable (A p) := measurable_wholePeriodOpenBathWeight b v t hw p.1 p.2
  have hW : Measurable W := by
    unfold W wholePeriodAveragedOpenBathWeight
    exact (Finset.measurable_fun_sum _ (fun root _ ↦
      (Finset.measurable_fun_sum _ (fun σ _ ↦ hA (root, σ))).const_mul _)).const_mul _
  have hPairingMeas : Measurable (fun (q : Q × X) ↦ W q.1 * H q) := (hW.comp measurable_fst).mul hH
  calc
    _ = ∫⁻ q : Q, W q * J q ∂(μ.prod μ) := by
      change V * (N⁻¹ * (∑ p : P, ∫⁻ q : Q, A p q * J q ∂(μ.prod μ))) = _
      have hP (p : P) : Measurable (fun q : Q ↦ A p q * J q) := (hA p).mul hJ
      have hSum : (∑ p : P, ∫⁻ q : Q, A p q * J q ∂(μ.prod μ)) =
          ∫⁻ q : Q, ∑ p : P, A p q * J q ∂(μ.prod μ) :=
        (lintegral_finsetSum _ (fun p _ ↦ hP p)).symm
      have hS : Measurable (fun q : Q ↦ ∑ p : P, A p q * J q) :=
        Finset.measurable_fun_sum _ (fun p _ ↦ hP p)
      rw [hSum, ← lintegral_const_mul N⁻¹ hS, ← lintegral_const_mul V (hS.const_mul N⁻¹)]
      apply lintegral_congr
      intro q
      simp only [A, W, N, wholePeriodAveragedOpenBathWeight, P, Fintype.sum_prod_type,
        ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
    _ = ∫⁻ q : Q, ∫⁻ x : X, W q * H (q, x) ∂μ ∂(μ.prod μ) := by
      apply lintegral_congr
      intro q
      exact (lintegral_const_mul _ (hH.comp measurable_prodMk_left)).symm
    _ = ∫⁻ x : X, ∫⁻ q : Q, W q * H (q, x) ∂(μ.prod μ) ∂μ :=
      lintegral_lintegral_swap hPairingMeas.aemeasurable
    _ ≤ _ := by
      apply lintegral_mono
      intro x
      let U (q : Q) := K (q.2, x) * W q * K (x, q.1)
      have hU : Measurable U := ((hK.comp (measurable_snd.prodMk measurable_const)).mul hW).mul
        (hK.comp (measurable_const.prodMk measurable_fst))
      have hSmooth := lintegral_normalized_wholePeriodOpenBathFieldPair_le b v T hw hl c hHeat x
      calc
        _ = ∫⁻ q : Q, f x * U q ∂(μ.prod μ) := by
          apply lintegral_congr
          intro q
          simp only [H, U]
          ac_rfl
        _ = f x * ∫⁻ y : X, ∫⁻ z : X, U (z, y) ∂μ ∂μ := by
          rw [lintegral_const_mul _ hU, lintegral_prod_symm' _ hU]
        _ ≤ _ := mul_le_mul_of_nonneg_left hSmooth zero_le

/-- The long-cycle part of the static-field law, normalized against the
remaining bath partition, is bounded by the free heat convolution of the
physical bath density. The marked vertex is halfway through the removed arc. -/
theorem wholePeriod_longFieldBranches_normalized_le_smoothedDensity (b : Box) (v : Interaction)
    (T : Temperature) {m k : ℕ} (hN : m + (k + 1) = b.particles)
    (mark : Fin (k + 1)) (hMark : mark ≠ 0) (hMid : mark.val = k + 1 - mark.val)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    {f : Torus b.side → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞)
    (hHeat : ∀ x y, wholePeriodOneParticleFieldKernel b.side
      ((mark.val : ℝ) * T.val⁻¹) w (x, y) ≤
        c * freeTorusHeatKernel b.side ((mark.val : ℝ) * T.val⁻¹) x y) :
    let B := b.withParticles m
    let t := T.val⁻¹ / 2
    let l := (mark.val : ℝ) * T.val⁻¹
    let V := (canonicalStaticFieldLoopMeasure B v T w (-1) univ)⁻¹
    let n := canonicalStaticFieldCutOneBodyDensity B v T w (-1)
    V * ((b.particles.factorial : ℝ≥0∞)⁻¹ *
      (∑ p : {p : Fin b.particles × Equiv.Perm (Fin b.particles) // k + 1 < rootedCycleLength p.2 p.1},
        wholePeriodClosedFieldBranch b v t w p.val.1 p.val.2 f)) ≤
      ∫⁻ x : Torus b.side, f x * (c * c * ∫⁻ y, freeTorusHeatKernel b.side l x y * n y) := by
  intro B t l V n
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hMarkPos : 0 < mark.val := Nat.pos_of_ne_zero (fun h ↦ hMark (Fin.ext h))
  have hl : 0 < l := mul_pos (Nat.cast_pos.mpr hMarkPos) (inv_pos.mpr T.property)
  have hArc := wholePeriod_longFieldBranches_le_twoBridges b v ht hN mark hMark hw hC hf
  have hTime : 2 * t = T.val⁻¹ := by dsimp only [t]; ring
  have hLeft : (mark.val : ℝ) * (2 * t) = l := by rw [hTime]
  have hRight : ((k + 1 - mark.val : ℕ) : ℝ) * (2 * t) = l := by rw [← hMid, hLeft]
  rw [hLeft, hRight] at hArc
  exact (mul_le_mul_of_nonneg_left hArc (zero_le (a := V))).trans
    (normalizedWholePeriodBath_lintegral_le_smooth B v T hw hl c hHeat hf)

/-- The scalar domination used by the many-period smoothing theorem
follows uniformly from growth of the physical sparse list. -/
theorem exists_uniform_wholePeriodOneParticleFieldKernel_sparseEnvelope_le
    {C : ℝ≥0∞} (hC : C ≠ ∞) {ν : ℝ} (hν : ν < 1) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧
      ∀ {ι : Type*} [Fintype ι] (L : SideLength) (z : ι → Torus L) {r K l ε : ℝ},
        0 < r → r ≤ K → 4 * K < L.val → 0 < l → l ≤ 4 * K ^ 2 → 0 ≤ ε →
        SparseTorusGrowth L z r K C ν →
        ∀ (w : Torus L → ℝ), Measurable w →
          (∀ x, ENNReal.ofReal |w x| ≤ ENNReal.ofReal (ε / r ^ 2) * sparseTorusEnvelope L r z x) →
        ∀ x y, wholePeriodOneParticleFieldKernel L l w (x, y) ≤
          (1 - ENNReal.ofReal ε * A)⁻¹ * freeTorusHeatKernel L l x y := by
  obtain ⟨A, hA, hBound⟩ := exists_uniform_sparseTorusEnvelope_heatKernel_le hC hν
  refine ⟨A, hA, ?_⟩
  intro ι _ L z r K l ε hr hrK hSide hl hlK hε hGrowth w hw hDom x y
  rw [wholePeriodOneParticleFieldKernel_eq_action, mul_comm]
  exact hBound L z hr hrK hSide hl hlK hε hGrowth w hw hDom (fun _ ↦ x, fun _ ↦ y)

end
end BoseEinstein
