import BoseEinstein.DeletionTransportTerminalCubeLifts
import BoseEinstein.DeletionTransportTerminalExclusions
import BoseEinstein.DeletionTransportTerminalGaussian
import BoseEinstein.DeletionTransportTerminalWindingLimit

/-! # The paired arm summand on a physical terminal cube -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

/-- The loss factor includes the winding bound of each arm, the variation
of the two direct Gaussians, the retained arm fractions, and the allowed
fraction of the terminal volume. -/
def deletionTerminalPairFactor (t₀ : ℝ) (winding fraction : Fin 2 → ℝ) (excluded : ℝ) : ℝ :=
  ((∏ i, (1 + winding i) ^ 3) * Real.exp (4 * t₀) / ∏ i, fraction i) / (1 - excluded)

/-- Uniform small winding, arm loss, endpoint variation and excluded volume
give a terminal factor tending to one. -/
theorem tendsto_deletionTerminalPairFactor {ι : Type*} {l : Filter ι}
    (t₀ : ι → ℝ) (winding fraction : Fin 2 → ι → ℝ) (excluded : ι → ℝ)
    (ht : Tendsto t₀ l (𝓝 0)) (hw : ∀ i, Tendsto (winding i) l (𝓝 0))
    (hF : ∀ i, Tendsto (fraction i) l (𝓝 1)) (hE : Tendsto excluded l (𝓝 0)) :
    Tendsto (fun a ↦ deletionTerminalPairFactor (t₀ a) (fun i ↦ winding i a)
      (fun i ↦ fraction i a) (excluded a)) l (𝓝 1) := by
  have hw' (i : Fin 2) : Tendsto (fun a ↦ (1 + winding i a) ^ 3) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hw i) |>.pow 3
  have ht' : Tendsto (fun a ↦ Real.exp (4 * t₀ a)) l (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto (4 * 0)).comp (ht.const_mul 4)
  have hE' : Tendsto (fun a ↦ 1 - excluded a) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hE
  simp only [deletionTerminalPairFactor, Fin.prod_univ_two]
  simpa [Pi.div_def] using ((((hw' 0).mul (hw' 1)).mul ht').div ((hF 0).mul (hF 1)) (by norm_num)).div hE'
    (by norm_num)

/-- At fixed positive arm times the torus winding correction vanishes with
the inverse box size. -/
theorem tendsto_deletionTerminalPairFactor_of_torus {ι : Type*} {l : Filter ι}
    (L : ι → SideLength) (hL : Tendsto (fun a ↦ (L a).val) l atTop)
    (t : Fin 2 → ℝ) (ht : ∀ i, 0 < t i)
    (t₀ : ι → ℝ) (fraction : Fin 2 → ι → ℝ) (excluded : ι → ℝ)
    (hScale : Tendsto t₀ l (𝓝 0)) (hF : ∀ i, Tendsto (fraction i) l (𝓝 1))
    (hE : Tendsto excluded l (𝓝 0)) :
    Tendsto (fun a ↦ deletionTerminalPairFactor (t₀ a)
      (fun i ↦ deletionTerminalWindingRemainder (L a) (t i))
      (fun i ↦ fraction i a) (excluded a)) l (𝓝 1) :=
  tendsto_deletionTerminalPairFactor t₀ _ fraction excluded hScale
    (fun i ↦ tendsto_deletionTerminalWindingRemainder L hL (ht i)) hF hE

/-- The varying portion of a closed deletion summand, with both physical
arm kernels and the fixed phase-zero exclusions. -/
def deletionTerminalPairedSummand (L : SideLength) (allowed : Set (Torus L))
    (K : Fin 2 → Torus L → ℝ≥0∞) : Torus L → ℝ :=
  allowed.indicator fun x ↦ ∏ i, (K i x).toReal

/-- The physical two-arm summand is the paired unary term of the exact
closed assignment with its fixed phase-zero mask. -/
theorem deletionTerminalPairedSummand_eq_openArmPairedUnary {I O : Type*}
    (L : SideLength) (p : I ≃ O) (allowed : Set (Torus L))
    (k : I → Torus L → ℝ≥0∞) (l : O → Torus L → ℝ≥0∞) (i : I) :
    deletionTerminalPairedSummand L allowed (Fin.cases (k i) (fun _ ↦ l (p i))) =
      openArmPairedUnary p allowed k l i := by
  have hOne : (1 : Fin 2) = (0 : Fin 1).succ := by decide
  simp only [deletionTerminalPairedSummand, openArmPairedUnary, Fin.prod_univ_two, hOne,
    Fin.cases_zero, Fin.cases_succ]

private theorem torusLocalPosition_coord_projects (L : SideLength) (a x : Torus L) (j : Fin 3) :
    (torusLocalPosition L a x j : AddCircle L.val) = x j - a j := by
  apply eq_sub_of_add_eq
  exact congrFun (torusProjectLocalPosition_torusLocalPosition L a x) j

/-- The physical summand is bounded on the actual terminal cube by its
spatial mean times the paired loss factor. The one-arm lower estimates
use precisely the centered lifts used in the winding estimates. -/
theorem deletionTerminalPairedSummand_le_mean
    (L : SideLength) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n) {w : ℝ} (hw₀ : 0 ≤ w) (hw : w < 1 / 2)
    (t : Fin 2 → ℝ) (a : Fin 2 → Torus L) (K : Fin 2 → Torus L → ℝ≥0∞)
    (hK : ∀ i, Measurable (K i)) {F : Type*} (fixed : Finset F) (center : F → Torus L)
    {s t₀ : ℝ} (hs : 0 ≤ s) (ht₀ : 0 < t₀) {d : ℕ}
    (fraction : Fin 2 → ℝ) (hFraction : ∀ i, 0 < fraction i) :
    let r := torusMeshWidth L m
    let T := torusTerminalCube L site w sub
    let allowed := deletionRetainedFixedAllowed L fixed center s
    let μ := terminalEndpointMeasure volume T
    let δ := (d : ℝ) * (4 * Real.pi * s ^ 3) / (volume : Measure (Torus L)).real T
    let D := deletionTerminalPairFactor t₀ (fun i ↦ deletionTerminalWindingRemainder L (t i)) fraction δ
    let f := deletionTerminalPairedSummand L allowed K
    s ≤ r → (∀ i, t₀ * r ^ 2 ≤ t i) → 4 * r ≤ L.val / 4 →
      2 * torusTerminalCubeWidth L m n w ≤ t₀ ^ 2 * r → δ < 1 →
      (fixed.filter fun j ↦ torusDistance L (a 0) (center j) ≤ 7 * r).card ≤ d →
      (∀ i x, x ∈ T → torusDistance L (a i) x ≤ 4 * r) →
      (∀ i x, x ∈ T → K i x ≤ freeTorusHeatKernel L (t i) (a i) x) →
      (∀ i x, x ∈ T → x ∈ allowed →
        ENNReal.ofReal (fraction i) * deletionArmDirectGaussian (t i) (torusLocalPosition L (a i) x) ≤ K i x) →
      Integrable f μ ∧ (∀ x ∈ T, f x ≤ D * ∫ y, f y ∂μ) ∧
        Real.sqrt ((∫ x, f x ∂μ) / D) ≤ ∫ x, Real.sqrt (f x) ∂μ := by
  intro r T allowed μ δ D f hsr ht hLarge hWidth hδ hCount hDistance hUpper hLower
  have hr : 0 < r := div_pos L.property (Nat.cast_pos.mpr hm)
  have htPos (i : Fin 2) : 0 < t i := (by positivity : 0 < t₀ * r ^ 2).trans_le (ht i)
  have hT : MeasurableSet T := measurableSet_torusTerminalCube L site w sub
  have hTPos : (volume : Measure (Torus L)) T ≠ 0 := by
    change volume (torusTerminalCube L site w sub) ≠ 0
    rw [volume_torusTerminalCube L hm hn site sub hw₀ hw.le]
    exact (ENNReal.ofReal_pos.mpr (pow_pos (torusTerminalCubeWidth_pos L hm hn hw) 3)).ne'
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_terminalEndpointMeasure volume hTPos
  have hAE : ∀ᵐ x ∂μ, x ∈ T := by
    change μ Tᶜ = 0
    simp [μ, terminalEndpointMeasure, Measure.restrict_apply hT.compl]
  have hAllowed : MeasurableSet allowed := measurableSet_deletionRetainedFixedAllowed L fixed center s
  have hVol : 1 - δ ≤ (μ (allowed ∩ T)).toReal := by
    have hμ : μ (allowed ∩ T) = μ allowed := by
      simp only [μ, terminalEndpointMeasure, Measure.smul_apply, Measure.restrict_apply (hAllowed.inter hT),
        Measure.restrict_apply hAllowed, inter_assoc, inter_self]
    rw [hμ]
    exact deletionTerminalEndpointMeasure_allowed_ge L fixed center (a 0) hTPos hs hsr
      (fun x hx ↦ (hDistance 0 x hx).trans (by linarith)) hCount
  let z (i : Fin 2) := torusLocalPosition L (a i)
  let b (i : Fin 2) := (1 + deletionTerminalWindingRemainder L (t i)) ^ 3
  have hb (i : Fin 2) : 0 < b i := by
    apply pow_pos
    exact add_pos_of_pos_of_nonneg zero_lt_one (deletionTerminalWindingRemainder_nonneg L (htPos i))
  have hLift (i : Fin 2) := terminalCube_anchorLift_bounds L site sub hw.le hLarge (a i) (hDistance i)
  have hGaussian (i : Fin 2) (x : Torus L) : deletionArmDirectGaussian (t i) (z i x) ≠ ∞ := by
    rw [deletionArmDirectGaussian_eq (htPos i)]
    exact ENNReal.ofReal_ne_top
  have hUp (i : Fin 2) (x : Torus L) (hx : x ∈ T) :
      K i x ≤ deletionArmDirectGaussian (t i) (z i x) * ENNReal.ofReal (b i) :=
    (hUpper i x hx).trans (freeTorusHeatKernel_le_deletionArmDirectGaussian_mul_winding L (htPos i)
      (a i) x (z i x) (torusLocalPosition_coord_projects L (a i) x) ((hLift i).1 x hx).2)
  have hKFin (i : Fin 2) (x : Torus L) (hx : x ∈ T) : K i x ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (hGaussian i x) ENNReal.ofReal_ne_top) (hUp i x hx)
  have hf₀ (x : Torus L) : 0 ≤ f x :=
    Set.indicator_nonneg (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) x
  have hMeas : Measurable f :=
    (Finset.measurable_prod Finset.univ (fun i _ ↦ (hK i).ennreal_toReal)).indicator hAllowed
  have hUpR (i : Fin 2) (x : Torus L) (hx : x ∈ T) :
      (K i x).toReal ≤ b i * (deletionArmDirectGaussian (t i) (z i x)).toReal := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hb i).le, mul_comm] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (hGaussian i x) ENNReal.ofReal_ne_top) (hUp i x hx)
  have hfUp (x : Torus L) (hx : x ∈ T) :
      f x ≤ (∏ i, b i) * ∏ i, (deletionArmDirectGaussian (t i) (z i x)).toReal := by
    rw [← Finset.prod_mul_distrib]
    by_cases ha : x ∈ allowed
    · simp only [f, deletionTerminalPairedSummand, indicator_of_mem ha]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) (fun i _ ↦ hUpR i x hx)
    · rw [show f x = 0 from indicator_of_notMem ha _]
      exact Finset.prod_nonneg fun i _ ↦ mul_nonneg (hb i).le ENNReal.toReal_nonneg
  have hfLo (x : Torus L) (hx : x ∈ allowed ∩ T) :
      (∏ i, fraction i) * ∏ i, (deletionArmDirectGaussian (t i) (z i x)).toReal ≤ f x := by
    rw [← Finset.prod_mul_distrib, show f x = _ from indicator_of_mem hx.1 _]
    apply Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (hFraction i).le ENNReal.toReal_nonneg)
    intro i _
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hFraction i).le] using
      ENNReal.toReal_mono (hKFin i x hx.2) (hLower i x hx.2 hx.1)
  have hf : Integrable f μ := by
    let C := (∏ i, b i) * ∏ i, (deletionArmDirectGaussian (t i) (0 : Fin 3 → ℝ)).toReal
    apply (integrable_const C).mono' hMeas.aestronglyMeasurable
    filter_upwards [hAE] with x hx
    rw [Real.norm_of_nonneg (hf₀ x)]
    refine (hfUp x hx).trans (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦ (hb i).le))
    apply Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg)
    intro i _
    rw [deletionArmDirectGaussian_eq (htPos i), deletionArmDirectGaussian_eq (htPos i)]
    apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hNeg : -(∑ j, z i x j ^ 2) / (4 * t i) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (mul_nonneg (by norm_num) (htPos i).le)
    simpa using hNeg
  have hD : 0 < D := by
    apply div_pos (div_pos (mul_pos (Finset.prod_pos (fun i _ ↦ hb i)) (Real.exp_pos _))
      (Finset.prod_pos (fun i _ ↦ hFraction i))) (sub_pos.mpr hδ)
  have hCell (x : Torus L) (hx : x ∈ T) : f x ≤ D * ∫ y, f y ∂μ :=
    deletionPairedTerminalDensity_le_mean_of_gaussian hf hf₀ (hAllowed.inter hT) hδ hVol ht₀ hr
      (Finset.prod_pos (fun i _ ↦ hFraction i)) (Finset.prod_nonneg (fun i _ ↦ (hb i).le)) t ht z x
      (fun i ↦ ((hLift i).1 x hx).1) (fun i y hy ↦ ((hLift i).1 y hy.2).1)
      (fun i y hy ↦ ((hLift i).2 x hx y hy.2).trans hWidth) (hfUp x hx) hfLo
  exact ⟨hf, hCell, sqrt_mean_div_le_mean_sqrt hf (Eventually.of_forall hf₀) hD
    (hAE.mono hCell)⟩

end
end BoseEinstein
