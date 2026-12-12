import BoseEinstein.PhysicalPeriodicWeylProbe
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Uniform disappearance of the vacuum Fourier tail in growing boxes
-/

namespace BoseEinstein

open MeasureTheory Filter Set Metric
open scoped BigOperators ContDiff Topology FourierTransform SchwartzMap

noncomputable section

/-- The actual squared Fourier mass outside the physical cutoff, after
periodizing the local probe. -/
def physicalWeylFourierTail (L : SideLength) (P : ℝ) (f : Position → ℂ) : ℝ :=
  (∫ x, ‖f x‖ ^ 2) - ∑ k : weylLowModes L P, ‖weylProbeCoefficient L f k‖ ^ 2

private theorem scaled_thermalMomentumGridPoint (L : SideLength) (k : Mode) :
    (2 * Real.pi)⁻¹ • (WithLp.toLp 2 (momentumGridPoint (thermalMomentumMesh L) k) : Position) =
      WithLp.toLp 2 (momentumGridPoint L.val⁻¹ k) := by
  have hp : 0 < 2 * Real.pi := by positivity
  ext j
  change (2 * Real.pi)⁻¹ * ((2 * Real.pi / L.val) * (k j : ℝ)) =
    L.val⁻¹ * (k j : ℝ)
  field_simp [hp.ne', L.property.ne']

private theorem momentumNorm_eq_frequencyGridNorm (L : SideLength) (k : Mode) :
    momentumNorm L k =
      (2 * Real.pi) * momentumEuclideanNorm (momentumGridPoint L.val⁻¹ k) := by
  have hp : 0 < 2 * Real.pi := by positivity
  change momentumEuclideanNorm (momentumGridPoint (thermalMomentumMesh L) k) = _
  rw [momentumEuclideanNorm_eq_norm_toLp, momentumEuclideanNorm_eq_norm_toLp, ← scaled_thermalMomentumGridPoint,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le), mul_inv_cancel_left₀ hp.ne']

private def frequencyCutoff (K : ℕ) (x : Fin 3 → ℝ) : ℝ :=
  max 0 (min 1 ((K : ℝ) + 1 - momentumEuclideanNorm x))

private theorem frequencyCutoff_nonneg (K : ℕ) (x : Fin 3 → ℝ) : 0 ≤ frequencyCutoff K x := le_max_left _ _

private theorem frequencyCutoff_le_one (K : ℕ) (x : Fin 3 → ℝ) : frequencyCutoff K x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem continuous_frequencyCutoff (K : ℕ) : Continuous (frequencyCutoff K) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_momentumEuclideanNorm))

private theorem frequencyCutoff_eq_zero (K : ℕ) (x : Fin 3 → ℝ)
    (h : (K : ℝ) + 1 < momentumEuclideanNorm x) : frequencyCutoff K x = 0 := by
  unfold frequencyCutoff
  apply max_eq_left
  exact (min_le_right _ _).trans (sub_nonpos.mpr h.le)

private theorem frequencyCutoff_eventually_eq_one (x : Fin 3 → ℝ) :
    ∀ᶠ K : ℕ in atTop, frequencyCutoff K x = 1 := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (momentumEuclideanNorm x)
  filter_upwards [h] with K hK
  unfold frequencyCutoff
  rw [min_eq_left (by linarith only [hK]), max_eq_right zero_le_one]

private theorem integral_frequencyCutoff_mul_tendsto (g : (Fin 3 → ℝ) → ℝ)
    (hg : Integrable g) (h₀ : ∀ x, 0 ≤ g x) :
    Tendsto (fun K ↦ ∫ x, frequencyCutoff K x * g x) atTop (𝓝 (∫ x, g x)) := by
  refine tendsto_integral_filter_of_dominated_convergence g
    (Eventually.of_forall (fun K ↦ (continuous_frequencyCutoff K).measurable.aestronglyMeasurable.mul hg.aestronglyMeasurable))
    (Eventually.of_forall (fun K ↦ Eventually.of_forall (fun x ↦ ?_))) hg
    (Eventually.of_forall (fun x ↦ ?_))
  · rw [Real.norm_of_nonneg (mul_nonneg (frequencyCutoff_nonneg K x) (h₀ x))]
    exact mul_le_of_le_one_left (h₀ x) (frequencyCutoff_le_one K x)
  · exact tendsto_const_nhds.congr' ((frequencyCutoff_eventually_eq_one x).mono (fun K hk ↦ by
      change g x = frequencyCutoff K x * g x
      rw [hk, one_mul]))

/-- In increasing boxes and at a diverging physical momentum cutoff, the
vacuum Fourier mass of a smooth compactly supported probe above the cutoff
goes to zero. The proof uses finite Riemann sums and continuum Plancherel. -/
private theorem tendsto_physicalWeylFourierTail_countablyGenerated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {L : ι → SideLength} {P : ι → ℝ}
    (hL : Tendsto (fun i ↦ (L i).val) l atTop) (hP : Tendsto P l atTop)
    {f : Position → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    Tendsto (fun i ↦ physicalWeylFourierTail (L i) (P i) f) l (𝓝 0) := by
  let F : 𝓢(Position, ℂ) := hs.toSchwartzMap hf
  let g (x : Fin 3 → ℝ) : ℝ := ‖(𝓕 F) (WithLp.toLp 2 x)‖ ^ 2
  let T := ∫ x, ‖f x‖ ^ 2
  let G (K : ℕ) (x : Fin 3 → ℝ) := frequencyCutoff K x * g x
  let A (K : ℕ) (i : ι) := weylLowModes (L i) ((2 * Real.pi) * ((K : ℝ) + 1))
  let h (i : ι) := (L i).val⁻¹
  let C := (∫ x, ‖f x‖) ^ 2
  have hFapply (x : Position) : F x = f x := rfl
  have hFourier (x : Position) : (𝓕 F) x = 𝓕 f x := by
    change ((𝓕 F : 𝓢(Position, ℂ)) : Position → ℂ) x = 𝓕 f x
    rw [SchwartzMap.fourier_coe]
    rfl
  have h₀ (x : Fin 3 → ℝ) : 0 ≤ g x := sq_nonneg _
  have hG₀ (K : ℕ) (x : Fin 3 → ℝ) : 0 ≤ G K x := mul_nonneg (frequencyCutoff_nonneg K x) (h₀ x)
  have hle (K : ℕ) (x : Fin 3 → ℝ) : G K x ≤ g x := mul_le_of_le_one_left (h₀ x) (frequencyCutoff_le_one K x)
  have hg : Continuous g := ((𝓕 F).continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ))).norm.pow 2
  let B := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hB : MeasurePreserving B (volume : Measure (Fin 3 → ℝ)) (volume : Measure Position) :=
    PiLp.volume_preserving_toLp (Fin 3)
  have hgInt : Integrable g := by
    have hFI : Integrable (fun y : Position ↦ ‖(𝓕 F) y‖ ^ 2) (volume : Measure Position) :=
      (𝓕 F).memLp 2 |>.integrable_norm_pow (by norm_num)
    change Integrable ((fun y : Position ↦ ‖(𝓕 F) y‖ ^ 2) ∘ B) (volume : Measure (Fin 3 → ℝ))
    exact (hB.integrable_comp_emb B.measurableEmbedding).2 hFI
  have hgEq : (∫ x, g x) = T :=
    (hB.integral_comp B.measurableEmbedding (fun y ↦ ‖(𝓕 F) y‖ ^ 2)).trans
      (SchwartzMap.integral_norm_sq_fourier F)
  have hgB (x : Fin 3 → ℝ) : g x ≤ C := by
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      simpa only [SchwartzMap.norm_toLp_one, hFapply] using SchwartzMap.norm_fourier_apply_le_toLp_one F (WithLp.toLp 2 x)) 2
  have hh (i) : 0 < h i := inv_pos.mpr (L i).property
  have hht : Tendsto h l (𝓝 0) := tendsto_inv_atTop_zero.comp hL
  have hGoal (i : ι) (k : Mode) :
      h i ^ 3 * g (momentumGridPoint (h i) k) = ‖weylProbeCoefficient (L i) f k‖ ^ 2 := by
    rw [norm_weylProbeCoefficient_sq, thermalFourierAmplitude, scaled_thermalMomentumGridPoint]
    change _ = ‖𝓕 f (WithLp.toLp 2 (momentumGridPoint (h i) k))‖ ^ 2 / (L i).val ^ 3
    dsimp only [h, g]
    rw [hFourier, inv_pow, div_eq_mul_inv, mul_comm]
  have hSum (K : ℕ) : Tendsto (fun i ↦ h i ^ 3 * ∑ k ∈ A K i, G K (momentumGridPoint (h i) k))
      l (𝓝 (∫ x, G K x)) := by
    refine tendsto_momentumGrid_sum_integral hh hht (C := C) (R := (K : ℝ) + 1)
      (fun x ↦ (Real.norm_of_nonneg (hG₀ K x)).trans_le ((hle K x).trans (hgB x))) ?_
      (Eventually.of_forall (fun _ ↦ ((continuous_frequencyCutoff K).mul hg).continuousAt)) (A K) ?_
    · intro x hx
      simp only [G, frequencyCutoff_eq_zero K x (hx.trans_le (coordinate_supNorm_le_momentumEuclideanNorm x)), zero_mul]
    · intro i k hk
      have H : (K : ℝ) + 1 < momentumEuclideanNorm (momentumGridPoint (h i) k) := by
        apply lt_of_not_ge
        intro hle'
        apply hk
        apply (mem_weylLowModes _ _ _).mpr
        rw [momentumNorm_eq_frequencyGridNorm]
        exact mul_le_mul_of_nonneg_left hle' (by positivity)
      simp only [G, frequencyCutoff_eq_zero K _ H, zero_mul]
  have hMon (K : ℕ) : ∀ᶠ i in l,
      h i ^ 3 * ∑ k ∈ A K i, G K (momentumGridPoint (h i) k) ≤
        ∑ k : weylLowModes (L i) (P i), ‖weylProbeCoefficient (L i) f k‖ ^ 2 := by
    filter_upwards [hP.eventually_ge_atTop ((2 * Real.pi) * ((K : ℝ) + 1))] with i hi
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ ↦ hle K _))
      (pow_nonneg (hh i).le _)).trans ?_
    rw [Finset.mul_sum]
    simp_rw [hGoal i]
    rw [Finset.sum_coe_sort (weylLowModes (L i) (P i)) (fun k ↦ ‖weylProbeCoefficient (L i) f k‖ ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ (mem_weylLowModes _ _ _).mpr
      (((mem_weylLowModes _ _ _).mp hk).trans hi)) (fun _ _ _ ↦ sq_nonneg _)
  have hPos : ∀ᶠ i in l, 0 ≤ physicalWeylFourierTail (L i) (P i) f := by
    obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : Position)
    have hSupp (x : Position) (hx : R < ‖x‖) : f x = 0 := by
      by_contra hn
      exact (not_le_of_gt hx) (by
        simpa only [Metric.mem_closedBall, dist_zero_right] using
          hR (subset_tsupport f (show x ∈ Function.support f from hn)))
    have hF₂ : Integrable (fun x : Position ↦ ‖F x‖ ^ 2) (volume : Measure Position) :=
      F.memLp 2 |>.integrable_norm_pow (by norm_num)
    have hf₂ : Integrable (fun x ↦ ‖f x‖ ^ 2) := by simpa only [hFapply] using hF₂
    filter_upwards [hL.eventually_gt_atTop (2 * R)] with i hi
    have hR' : R < (L i).val / 2 := by linarith only [hi]
    have he := norm_physicalCartesianWeylProbe_tail_sq (L i) (weylLowModes (L i) (P i))
      hf.continuous.measurable hf₂ hR' hSupp
    rw [physicalWeylFourierTail, ← he]
    positivity
  refine tendsto_order.2 ⟨fun x hx ↦ hPos.mono (fun _ h ↦ hx.trans_le h), fun ε hε ↦ ?_⟩
  have hInt := integral_frequencyCutoff_mul_tendsto g hgInt h₀
  rw [hgEq] at hInt
  obtain ⟨K, hK⟩ := ((tendsto_order.1 hInt).1 (T - ε / 2) (by linarith)).exists
  filter_upwards [hMon K, (tendsto_order.1 (hSum K)).1 (T - ε) (by linarith only [hK, hε])] with i hi hj
  unfold physicalWeylFourierTail
  have hBound := hj.trans_le hi
  change T - (∑ k : weylLowModes (L i) (P i), ‖weylProbeCoefficient (L i) f k‖ ^ 2) < ε
  linarith only [hBound]

/-- Under the canonical kinetic-energy density cap, the true periodic
Weyl expectation and the one used in the finite selected Husimi argument
have asymptotically vanishing difference. -/
theorem tendsto_physicalWeylFourierTail {ι : Type*} {l : Filter ι}
    {L : ι → SideLength} {P : ι → ℝ}
    (hL : Tendsto (fun i ↦ (L i).val) l atTop) (hP : Tendsto P l atTop)
    {f : Position → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    Tendsto (fun i ↦ physicalWeylFourierTail (L i) (P i) f) l (𝓝 0) := by
  let k := comap (fun i ↦ (L i).val) atTop ⊓ comap P atTop
  have : k.IsCountablyGenerated := by dsimp only [k]; infer_instance
  exact (tendsto_physicalWeylFourierTail_countablyGenerated (l := k)
    (tendsto_iff_comap.mpr inf_le_left) (tendsto_iff_comap.mpr inf_le_right) hf hs).mono_left
    (le_inf (tendsto_iff_comap.mp hL) (tendsto_iff_comap.mp hP))

theorem tendsto_periodicWeylExpectation_physicalProbe_cutoff_error
    {ι : Type*} {l : Filter ι} {b : ι → Box} {v : ι → Interaction}
    (s : ∀ i, SectorSpectralTrial (b i) (v i))
    (hStat : ∀ᶠ i in l, (s i).selectedHusimiWaveStationary)
    {P : ι → ℝ} (hL : Tendsto (fun i ↦ (b i).side.val) l atTop) (hP : Tendsto P l atTop)
    {C : ℝ} (hE : ∀ᶠ i in l, (s i).energy / (b i).side.val ^ 3 ≤ C)
    {f : Position → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hf₂ : Integrable (fun x ↦ ‖f x‖ ^ 2)) :
    Tendsto (fun i ↦
      let u := physicalCartesianWeylProbe (b i).side hf.continuous.measurable hf₂
      ‖(s i).periodicWeylExpectation u -
        (s i).periodicWeylExpectation (selectedModeProjection (b i).side (weylLowModes (b i).side (P i)) u)‖)
      l (𝓝 0) := by
  let D (i : ι) := physicalWeylFourierTail (b i).side (P i) f
  let E (i : ι) := (∫ x, ‖f x‖) ^ 2 * C / P i ^ 2
  let K := Real.exp ((∫ x, ‖f x‖ ^ 2) / 2)
  have hD : Tendsto D l (𝓝 0) := tendsto_physicalWeylFourierTail (L := fun i ↦ (b i).side) hL hP hf hs
  have hELim : Tendsto E l (𝓝 0) := by
    have hInv := (tendsto_inv_atTop_zero.comp hP).pow 2
    simpa only [E, Function.comp_def, inv_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, div_eq_mul_inv] using
      hInv.const_mul ((∫ x, ‖f x‖) ^ 2 * C)
  have hB : Tendsto (fun i ↦ K * (2 * Real.sqrt (D i + E i) + D i / 2)) l (𝓝 0) := by
    have hR : Tendsto (fun i ↦ Real.sqrt (D i + E i)) l (𝓝 0) := by
      simpa only [Function.comp_def, add_zero, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp (hD.add hELim)
    simpa only [mul_zero, zero_div, add_zero] using
      ((hR.const_mul 2).add (hD.div_const 2)).const_mul K
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : Position)
  have hSupp (x : Position) (hx : R < ‖x‖) : f x = 0 := by
    by_contra hn
    exact (not_le_of_gt hx) (by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        hR (subset_tsupport f (show x ∈ Function.support f from hn)))
  have hCmp : ∀ᶠ i in l,
      (let u := physicalCartesianWeylProbe (b i).side hf.continuous.measurable hf₂
       ‖(s i).periodicWeylExpectation u -
         (s i).periodicWeylExpectation (selectedModeProjection (b i).side (weylLowModes (b i).side (P i)) u)‖) ≤
        K * (2 * Real.sqrt (D i + E i) + D i / 2) := by
    filter_upwards [hStat, hE, hL.eventually_gt_atTop (2 * R), hP.eventually_gt_atTop 0] with i hiStat hiE hiL hiP
    have hiR : R < (b i).side.val / 2 := by linarith only [hiL]
    have h := (s i).norm_periodicWeylExpectation_physicalProbe_cutoff_le hiStat
      hf.continuous.measurable hf₂ hiR hSupp hiP
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
    refine add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)) le_rfl
    apply add_le_add_right
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hiE (sq_nonneg _)) (sq_nonneg _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall (fun _ ↦ norm_nonneg _)) hCmp

end
end BoseEinstein
