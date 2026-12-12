import BoseEinstein.LocalScatteringObservableTruncation
import BoseEinstein.CoherentPoissonPosition

/-!
# Coherent shell amplitudes

The distinguished particle contributes the shell average of the coherent
field. The other particles contribute their product intensity and the
absence of a neighbor around the selected partner.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal NNReal ComplexConjugate InnerProductSpace

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- The one-particle average centered at the partner. -/
def coherentShellAverage (μ : Measure X) (K : X × X → ℂ) (φ : X → ℂ) (y : X) : ℂ :=
  ∫ x, conj (K (x, y)) * φ x ∂μ

theorem measurable_coherentShellAverage (μ : Measure X) [SFinite μ]
    {K : X × X → ℂ} {φ : X → ℂ} (hK : Measurable K) (hφ : Measurable φ) :
    Measurable (coherentShellAverage μ K φ) :=
  ((continuous_star.measurable.comp hK).mul (hφ.comp measurable_fst)).stronglyMeasurable
    |>.integral_prod_left' |>.measurable

/-- Pairing one coordinate of the coherent wave with the shell row leaves
the product wave on the bath. -/
theorem shellFibreAmplitude_coherentSectorAmplitude (μ : Measure X)
    (K : X × X → ℂ) (Q : Set X) (D : Set (X × X)) (φ : X → ℂ) (n : ℕ)
    (i : Fin n) (j : {k : Fin n // k ≠ i}) (Y : {k : Fin n // k ≠ i} → X) :
    shellFibreAmplitude (μ := μ) (isolatedShellRow K Q D j)
      (fun p ↦ coherentSectorAmplitude μ φ n ((splitShellConfiguration i).symm p)) Y =
      if Y ∈ isolatedShellConfigurations Q D j then
        (↑(Real.exp (-(coherentIntensity μ φ).real univ / 2) /
          Real.sqrt (n.factorial : ℝ)) : ℂ) * (∏ k, φ (Y k)) * coherentShellAverage μ K φ (Y j)
      else 0 := by
  by_cases hY : Y ∈ isolatedShellConfigurations Q D j
  · rw [ite_eq_left hY, shellFibreAmplitude, coherentShellAverage, ← integral_const_mul]
    apply congrArg (fun g : X → ℂ ↦ ∫ x, g x ∂μ)
    funext x
    simp only [isolatedShellRow, ite_eq_left hY, coherentSectorAmplitude]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
    simp only [mergeShellConfiguration_root, mergeShellConfiguration_bath]
    ring
  · simp [shellFibreAmplitude, isolatedShellRow, hY]

/-- Under product intensity the isolated shell mask contributes the mass
of the allowed bath to the power given by the number of bath labels. -/
theorem lintegral_isolatedShellConfigurations {ι : Type*} [Fintype ι]
    (ν : Measure X) [IsFiniteMeasure ν] (j : ι) {Q : Set X} {D : Set (X × X)}
    (hQ : MeasurableSet Q) (hD : MeasurableSet D) {g : X → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ Y, (isolatedShellConfigurations Q D j).indicator (fun Y ↦ g (Y j)) Y
      ∂shellConfigurationMeasure ν ι) =
      ∫⁻ y in Q, g y * coherentAvoidingBath ν (Prod.mk y ⁻¹' D) (Fintype.card ι - 1) ∂ν := by
  let e := splitShellConfiguration (X := X) j
  let I := {k : ι // k ≠ j}
  let ν' := shellConfigurationMeasure ν I
  let G := (isolatedShellConfigurations Q D j).indicator (fun Y ↦ g (Y j))
  have hG : Measurable G := (hg.comp (measurable_pi_apply j)).indicator
    (measurableSet_isolatedShellConfigurations hQ hD j)
  change (∫⁻ Y, G Y ∂shellConfigurationMeasure ν ι) = _
  have hMeas : AEMeasurable (fun p ↦ G (e.symm p)) (ν.prod ν') :=
    (hG.comp e.symm.measurable).aemeasurable
  rw [((measurePreserving_splitShellConfiguration ν j).symm e).lintegral_map_equiv G e.symm,
    lintegral_prod _ hMeas, ← lintegral_indicator hQ]
  apply lintegral_congr
  intro y
  let S := (Prod.mk y ⁻¹' D)ᶜ
  have hS : MeasurableSet S := (measurable_prodMk_left hD).compl
  have hIsol (z : I → X) :
      e.symm (y, z) ∈ isolatedShellConfigurations Q D j ↔
        y ∈ Q ∧ z ∈ univ.pi (fun _ : I ↦ S) := by
    simp only [e, isolatedShellConfigurations, mem_ofPred_eq, mergeShellConfiguration_root,
      mergeShellConfiguration_bath, mem_univ_pi]
    rfl
  by_cases hy : y ∈ Q
  · rw [indicator_of_mem hy, coherentAvoidingBath_eq ν (measurable_prodMk_left hD)]
    have hcard : Fintype.card I = Fintype.card ι - 1 := by simp [I]
    have hY : (fun z : I → X ↦ G (e.symm (y, z))) =
        (univ.pi (fun _ : I ↦ S)).indicator (fun _ ↦ g y) := by
      funext z
      by_cases hz : z ∈ univ.pi (fun _ : I ↦ S)
      · have hEz := (hIsol z).mpr ⟨hy, hz⟩
        simp [G, hEz, hz, e]
      · have hEz : e.symm (y, z) ∉ isolatedShellConfigurations Q D j := fun h ↦ hz ((hIsol z).mp h).2
        simp [G, hEz, hz]
    rw [hY, lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ hS), lintegral_const]
    rw [Measure.restrict_apply_univ, Measure.pi_pi, Finset.prod_const, Finset.card_univ, hcard, mul_comm]
  · rw [indicator_of_notMem hy]
    calc
      _ = ∫⁻ _z : I → X, (0 : ℝ≥0∞) ∂ν' :=
        lintegral_congr fun z ↦ indicator_of_notMem (fun h ↦ hy ((hIsol z).mp h).1) _
      _ = 0 := lintegral_zero

/-- The coherent sector quadratic form has the ordered-pair factor, with
the coherent coefficient and the bath avoidance mass left explicit. -/
theorem isolatedShellSectorOperator_coherent (μ : Measure X) [IsFiniteMeasure μ]
    {K : X × X → ℂ} {φ : X → ℂ} (hK : Measurable K) (hφ : Measurable φ)
    (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) μ)
    {Q : Set X} {D : Set (X × X)} (hQ : MeasurableSet Q) (hD : MeasurableSet D)
    {C : ℝ≥0} (hC : ∀ y, (∫⁻ x, ‖K (x, y)‖ₑ ^ 2 ∂μ) ≤ (C : ℝ≥0∞) ^ 2)
    (n : ℕ) (f : Lp ℂ 2 (shellConfigurationMeasure μ (Fin (n + 2))))
    (hf : f =ᵐ[shellConfigurationMeasure μ (Fin (n + 2))] coherentSectorAmplitude μ φ (n + 2)) :
    let ν := coherentIntensity μ φ
    let A := coherentShellAverage μ K φ
    ENNReal.ofReal ((⟪f, isolatedShellSectorOperator μ K Q D hK hQ hD C hC f⟫_ℂ).re) =
      (↑((n + 2) * (n + 1) : ℕ) : ℝ≥0∞) * coherentConfigurationWeight ν (n + 2) *
        (∫⁻ y in Q, ENNReal.ofReal (‖A y‖ ^ 2) * coherentAvoidingBath ν (Prod.mk y ⁻¹' D) n ∂ν) := by
  let ν := coherentIntensity μ φ
  let : IsFiniteMeasure ν := isFiniteMeasure_coherentIntensity μ φ hφ₂
  let A := coherentShellAverage μ K φ
  let d (x : X) := ENNReal.ofReal (‖φ x‖ ^ 2)
  let c := (↑(Real.exp (-ν.real univ / 2) / Real.sqrt ((n + 2).factorial : ℝ)) : ℂ)
  let w := coherentConfigurationWeight ν (n + 2)
  have hA : Measurable A := measurable_coherentShellAverage μ hK hφ
  have hd : Measurable d := (hφ.norm.pow_const 2).ennreal_ofReal
  have hc : ENNReal.ofReal (‖c‖ ^ 2) = w := by
    have hExp (a : ℝ) : Real.exp (-a / 2) ^ 2 = Real.exp (-a) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [show ‖c‖ = Real.exp (-ν.real univ / 2) / Real.sqrt ((n + 2).factorial : ℝ) by
          dsimp only [c]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)],
      div_pow, hExp, Real.sq_sqrt (Nat.cast_nonneg _)]
    rfl
  have hPair (i : Fin (n + 2)) (j : {k : Fin (n + 2) // k ≠ i}) :
      ENNReal.ofReal (‖isolatedShellPairOperator μ K Q D hK hQ hD C hC i j f‖ ^ 2) =
        w * (∫⁻ y in Q, ENNReal.ofReal (‖A y‖ ^ 2) *
          coherentAvoidingBath ν (Prod.mk y ⁻¹' D) n ∂ν) := by
    let e := splitShellConfiguration (X := X) i
    let J := isolatedShellConfigurations Q D j
    let G := J.indicator (fun Y ↦ ENNReal.ofReal (‖A (Y j)‖ ^ 2))
    have hG : Measurable G := ((hA.norm.pow_const 2).ennreal_ofReal.comp
      (measurable_pi_apply j)).indicator (measurableSet_isolatedShellConfigurations hQ hD j)
    let μ' := shellConfigurationMeasure μ {k : Fin (n + 2) // k ≠ i}
    let ν' := shellConfigurationMeasure ν {k : Fin (n + 2) // k ≠ i}
    have hDensity : μ'.withDensity (fun Y ↦ ∏ k, d (Y k)) = ν' :=
      (prodMeasure_withDensity_eq (fun _ : {k : Fin (n + 2) // k ≠ i} ↦ μ)
        (fun _ ↦ d) (fun _ ↦ hd)).symm
    let hPres := (measurePreserving_splitShellConfiguration μ i).symm e
    have hFibre := ae_shellFibre (hPres.quasiMeasurePreserving.ae hf)
    rw [← lintegral_sq_enorm_Lp_eq]
    calc
      _ = ∫⁻ Y, w * (G Y * ∏ k, d (Y k)) ∂μ' := by
        have hμ : μ' = @shellConfigurationMeasure X _ μ {k : Fin (n + 2) // k ≠ i}
            (@Subtype.fintype _ _ (fun k ↦ @instDecidableNot (k = i) (Classical.propDecidable _)) _) :=
          congrArg (fun E ↦ @shellConfigurationMeasure X _ μ {k : Fin (n + 2) // k ≠ i} E)
            (Subsingleton.elim _ _)
        rw [hμ]
        apply lintegral_congr_ae
        filter_upwards [isolatedShellPairOperator_ae μ K Q D hK hQ hD C hC j f, hFibre] with Y hY hfY
        rw [hY, show shellFibreAmplitude (μ := μ) (isolatedShellRow K Q D j)
            (fun p ↦ f (e.symm p)) Y =
              shellFibreAmplitude (μ := μ) (isolatedShellRow K Q D j)
                (fun p ↦ coherentSectorAmplitude μ φ (n + 2) (e.symm p)) Y from
          integral_congr_ae (hfY.mono fun _ hx ↦ congrArg (_ * ·) hx),
          shellFibreAmplitude_coherentSectorAmplitude]
        by_cases hJ : Y ∈ J
        · change ‖if Y ∈ J then c * (∏ k, φ (Y k)) * A (Y j) else 0‖ₑ ^ 2 = _
          rw [ite_eq_left hJ, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
            norm_mul, norm_mul, mul_pow, mul_pow, ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
            ENNReal.ofReal_mul (sq_nonneg _), hc, norm_prod, ← Finset.prod_pow,
            ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ sq_nonneg _)]
          simp only [G, indicator_of_mem hJ, d, mul_assoc]
          rw [mul_comm (∏ k : {k : Fin (n + 2) // k ≠ i}, ENNReal.ofReal (‖φ (Y k)‖ ^ 2))]
        · simp [J, G, hJ]
      _ = w * ∫⁻ Y, G Y ∂ν' := by
        have hProd : Measurable (fun Y : {k : Fin (n + 2) // k ≠ i} → X ↦ ∏ k, d (Y k)) :=
          Finset.measurable_fun_prod _ fun k _ ↦ hd.comp (measurable_pi_apply k)
        have hGP : Measurable (fun Y ↦ G Y * ∏ k, d (Y k)) := hG.mul hProd
        rw [lintegral_const_mul _ hGP, ← hDensity,
          lintegral_withDensity_eq_lintegral_mul _ hProd hG]
        congr 1
        exact lintegral_congr fun Y ↦ mul_comm _ _
      _ = _ := by
        dsimp only [ν']
        rw [lintegral_isolatedShellConfigurations ν j hQ hD (hA.norm.pow_const 2).ennreal_ofReal]
        simp
  rw [isolatedShellSectorOperator_quadratic, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), hPair]
  simp [mul_assoc, w, A, ν]

/-- The coherent ordered-pair series in the selected window has the void
probability as a multiplier of the squared shell average and intensity. -/
theorem coherentShellAverage_isolated_tsum (μ : Measure X) [SFinite μ]
    {K : X × X → ℂ} {φ : X → ℂ} (hK : Measurable K) (hφ : Measurable φ)
    (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) μ) {Q : Set X} {D : Set (X × X)}
    (hQ : MeasurableSet Q) (hD : MeasurableSet D) :
    let ν := coherentIntensity μ φ
    let A := coherentShellAverage μ K φ
    (∑' n : ℕ, (↑((n + 2) * (n + 1) : ℕ) : ℝ≥0∞) * coherentConfigurationWeight ν (n + 2) *
        (∫⁻ y in Q, ENNReal.ofReal (‖A y‖ ^ 2) * coherentAvoidingBath ν (Prod.mk y ⁻¹' D) n ∂ν)) =
      ∫⁻ y in Q, ENNReal.ofReal (‖φ y‖ ^ 2) * ENNReal.ofReal (‖A y‖ ^ 2) *
        ENNReal.ofReal (Real.exp (-(∫ x in Prod.mk y ⁻¹' D, ‖φ x‖ ^ 2 ∂μ))) ∂μ := by
  let ν := coherentIntensity μ φ
  let A := coherentShellAverage μ K φ
  let : IsFiniteMeasure ν := isFiniteMeasure_coherentIntensity μ φ hφ₂
  have hA := measurable_coherentShellAverage μ hK hφ
  have h := coherentIsolatedPartner_intensity_tsum μ φ (Q.indicator A) hφ
    (hA.indicator hQ) hφ₂ hD
  dsimp only at h ⊢
  have left (n : ℕ) :
      (∫⁻ y, ENNReal.ofReal (‖Q.indicator A y‖ ^ 2) *
        coherentAvoidingBath ν (Prod.mk y ⁻¹' D) n ∂ν) =
      ∫⁻ y in Q, ENNReal.ofReal (‖A y‖ ^ 2) * coherentAvoidingBath ν (Prod.mk y ⁻¹' D) n ∂ν := by
    rw [← lintegral_indicator hQ]
    exact lintegral_congr fun y ↦ by by_cases hy : y ∈ Q <;> simp [hy]
  have right :
      (∫⁻ y, ENNReal.ofReal (‖φ y‖ ^ 2) * ENNReal.ofReal (‖Q.indicator A y‖ ^ 2) *
        ENNReal.ofReal (Real.exp (-(∫ x in Prod.mk y ⁻¹' D, ‖φ x‖ ^ 2 ∂μ))) ∂μ) =
      ∫⁻ y in Q, ENNReal.ofReal (‖φ y‖ ^ 2) * ENNReal.ofReal (‖A y‖ ^ 2) *
        ENNReal.ofReal (Real.exp (-(∫ x in Prod.mk y ⁻¹' D, ‖φ x‖ ^ 2 ∂μ))) ∂μ := by
    rw [← lintegral_indicator hQ]
    exact lintegral_congr fun y ↦ by by_cases hy : y ∈ Q <;> simp [hy]
  change (∑' n : ℕ, (↑((n + 2) * (n + 1) : ℕ) : ℝ≥0∞) * coherentConfigurationWeight ν (n + 2) *
        (∫⁻ y, ENNReal.ofReal (‖Q.indicator A y‖ ^ 2) * coherentAvoidingBath ν (Prod.mk y ⁻¹' D) n ∂ν)) = _ at h
  simp_rw [left, right] at h
  exact h

/-- The coherent limit of the truncated local expectations gives the
untruncated lower bound as the coherent shell intensity with its void factor. -/
theorem coherentShellIntegral_le_liminf_of_truncations (μ : Measure X) [IsFiniteMeasure μ]
    {K : X × X → ℂ} {φ : X → ℂ} (hK : Measurable K) (hφ : Measurable φ)
    (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) μ)
    {Q : Set X} {D : Set (X × X)} (hQ : MeasurableSet Q) (hD : MeasurableSet D)
    {C : ℝ≥0} (hC : ∀ y, (∫⁻ x, ‖K (x, y)‖ₑ ^ 2 ∂μ) ≤ (C : ℝ≥0∞) ^ 2)
    (u : lp (ShellSector μ) 2)
    (hu : ∀ k, u k =ᵐ[shellConfigurationMeasure μ (Fin k)] coherentSectorAmplitude μ φ k)
    {ρ : ℕ → LocalExpectation (lp (ShellSector μ) 2)}
    (hρ : Tendsto ρ atTop (nhds (vectorExpectation u))) (G : ℕ → ℝ≥0∞)
    (hG : ∀ N, ∀ᶠ i in atTop,
      ENNReal.ofReal (ρ i (isolatedShellTruncation μ K Q D hK hQ hD C hC N)).re ≤ G i) :
    (∫⁻ y in Q, ENNReal.ofReal (‖φ y‖ ^ 2) * ENNReal.ofReal (‖coherentShellAverage μ K φ y‖ ^ 2) *
      ENNReal.ofReal (Real.exp (-(∫ x in Prod.mk y ⁻¹' D, ‖φ x‖ ^ 2 ∂μ))) ∂μ) ≤ liminf G atTop := by
  let A (n : ℕ) := isolatedShellSectorOperator (ι := Fin n) μ K Q D hK hQ hD C hC
  let a (n : ℕ) := ENNReal.ofReal ((⟪u n, A n (u n)⟫_ℂ).re)
  let B := isolatedShellTruncation μ K Q D hK hQ hD C hC
  have ha₀ (n : ℕ) : 0 ≤ (⟪u n, A n (u n)⟫_ℂ).re := by
    change 0 ≤ (⟪u n, isolatedShellSectorOperator μ K Q D hK hQ hD C hC (u n)⟫_ℂ).re
    rw [isolatedShellSectorOperator_quadratic]
    positivity
  have hCoef (N : ℕ) :
      ENNReal.ofReal (vectorExpectation u (B N)).re = ∑ n ∈ Finset.range (N + 1), a n := by
    rw [vectorExpectation_apply, show B N = _ from rfl, isolatedShellTruncation_quadratic, Complex.re_sum,
      ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ ha₀ n)]
  have hBound := iSup_localExpectation_le_liminf_of_truncations hρ B G hG
  rw [← coherentShellAverage_isolated_tsum μ hK hφ hφ₂ hQ hD]
  simp_rw [← isolatedShellSectorOperator_coherent μ hK hφ hφ₂ hQ hD hC _ _ (hu _)]
  change (∑' n, a (n + 2)) ≤ liminf G atTop
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  have hSub := le_iSup (fun M ↦ ENNReal.ofReal (vectorExpectation u (B M)).re) (N + 2)
  refine le_trans ?_ (hSub.trans hBound)
  rw [hCoef, Finset.sum_range_succ', Finset.sum_range_succ']
  calc
    _ ≤ ∑ k ∈ Finset.range (N + 1), a (k + 2) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ _))
    _ ≤ _ := le_self_add.trans le_self_add

end
end BoseEinstein
