import BoseEinstein.WarmTransportAcceptedMeasure
import BoseEinstein.DeletionTransportProjectedTV

/-! Replacing endpoint weights before the common randomized readout. -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {E Y : Type*} [MeasurableSpace E] [MeasurableSpace Y]

/-- Keeping the same deletion and random relabeling kernel, replacing
its exact terminal weight by a unary weight costs at most the expected
absolute weight difference. -/
theorem warmTransportKernelWeight_totalVariation_le (ν : Measure E) [IsFiniteMeasure ν]
    (K : Kernel E Y) [IsMarkovKernel K] {a b : E → ℝ} (ha : Measurable a) (hb : Measurable b)
    (haI : Integrable a ν) (hbI : Integrable b ν) (ha₀ : 0 ≤ᵐ[ν] a) (hb₀ : 0 ≤ᵐ[ν] b) :
    let νa := ν.withDensity (fun x ↦ ENNReal.ofReal (a x))
    let νb := ν.withDensity (fun x ↦ ENNReal.ofReal (b x))
    let _ : IsFiniteMeasure νa := isFiniteMeasure_deletionIntensity ν haI ha₀
    let _ : IsFiniteMeasure νb := isFiniteMeasure_deletionIntensity ν hbI hb₀
    ((K ∘ₘ νa).toSignedMeasure - (K ∘ₘ νb).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal (∫ x, |a x - b x| ∂ν) := by
  intro νa νb hFina hFinb
  let joint := ν ⊗ₘ K
  let fst : E × Y → E := Prod.fst
  let snd : E × Y → Y := Prod.snd
  have hPres : MeasurePreserving fst joint ν := ⟨measurable_fst, Measure.fst_compProd ν K⟩
  have hSigned (w : E → ℝ) (hw : Measurable w) (hwI : Integrable w ν) (hw₀ : 0 ≤ᵐ[ν] w) :
      let νw := ν.withDensity (fun x ↦ ENNReal.ofReal (w x))
      let _ : IsFiniteMeasure νw := isFiniteMeasure_deletionIntensity ν hwI hw₀
      (K ∘ₘ νw).toSignedMeasure = (joint.withDensityᵥ (w ∘ fst)).map snd := by
    intro νw hFin
    have hwJ := hPres.integrable_comp_of_integrable hwI
    have hwJ₀ : 0 ≤ᵐ[joint] w ∘ fst := hPres.quasiMeasurePreserving.ae hw₀
    let _ := isFiniteMeasure_withDensity_ofReal hwJ.2
    have hMap : (joint.withDensity fun x ↦ ENNReal.ofReal ((w ∘ fst) x)).map Prod.snd = K ∘ₘ νw := by
      rw [← Measure.snd_compProd νw K, Measure.snd, Measure.withDensity_compProd hw.ennreal_ofReal]
      rfl
    rw [← deletion_withDensity_toSignedMeasure hwJ hwJ₀, ← deletion_toSignedMeasure_map measurable_snd]
    ext A hA
    rw [Measure.toSignedMeasure_apply_measurable hA, Measure.toSignedMeasure_apply_measurable hA,
      measureReal_def, measureReal_def, hMap]
  rw [hSigned a ha haI ha₀, hSigned b hb hbI hb₀]
  refine (deletionProjected_totalVariation_le measurable_snd (hPres.integrable_comp_of_integrable haI)
    (hPres.integrable_comp_of_integrable hbI)).trans_eq ?_
  congr 1
  change (∫ p : E × Y, |a (fst p) - b (fst p)| ∂(ν ⊗ₘ K)) = _
  have hInt : Integrable (fun p : E × Y ↦ |a (fst p) - b (fst p)|) (ν ⊗ₘ K) :=
    hPres.integrable_comp_of_integrable (haI.sub hbI).abs
  rw [Measure.integral_compProd hInt]
  change (∫ x, ∫ _ : Y, |a x - b x| ∂K x ∂ν) = _
  simp only [integral_const, probReal_univ, one_smul]

/-- A uniform cost per retained label bounds the total cost after
each label is deleted using its own measurable randomized kernel. -/
theorem warmTransportEndpointKernelMixture_totalVariation_le {I : Type*} [Fintype I] [DecidableEq I]
    (ν : Measure E) [IsProbabilityMeasure ν] (K : I → Kernel E Y) [∀ i, IsMarkovKernel (K i)]
    (labels : E → Finset I) (a b : I → E → ℝ) (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (haI : ∀ i, Integrable (a i) ν) (hbI : ∀ i, Integrable (b i) ν)
    (ha₀ : ∀ i, 0 ≤ᵐ[ν] a i) (hb₀ : ∀ i, 0 ≤ᵐ[ν] b i)
    {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hBound : ∀ᵐ x ∂ν, (labels x).card ≤ n ∧ ∀ i, |a i x - b i x| ≤ if i ∈ labels x then ε else 0) :
    let νa (i : I) := ν.withDensity (fun x ↦ ENNReal.ofReal (a i x))
    let νb (i : I) := ν.withDensity (fun x ↦ ENNReal.ofReal (b i x))
    let _ (i : I) : IsFiniteMeasure (νa i) := isFiniteMeasure_deletionIntensity ν (haI i) (ha₀ i)
    let _ (i : I) : IsFiniteMeasure (νb i) := isFiniteMeasure_deletionIntensity ν (hbI i) (hb₀ i)
    ((∑ i, (K i ∘ₘ νa i).toSignedMeasure) - ∑ i, (K i ∘ₘ νb i).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal ((n : ℝ) * ε) := by
  intro νa νb hFina hFinb
  let A (i : I) := (K i ∘ₘ νa i).toSignedMeasure
  let B (i : I) := (K i ∘ₘ νb i).toSignedMeasure
  let e (i : I) := ∫ x, |a i x - b i x| ∂ν
  have hTV (i : I) : (A i - B i).totalVariation univ ≤ ENNReal.ofReal (e i) :=
    warmTransportKernelWeight_totalVariation_le ν (K i) (ha i) (hb i) (haI i) (hbI i) (ha₀ i) (hb₀ i)
  have hIntegrated : (∫ x, ∑ i, |a i x - b i x| ∂ν) ≤ (n : ℝ) * ε := by
    have hPoint : ∀ᵐ x ∂ν, (∑ i, |a i x - b i x|) ≤ (n : ℝ) * ε := by
      filter_upwards [hBound] with x hx
      calc
        _ ≤ ∑ i, if i ∈ labels x then ε else 0 := Finset.sum_le_sum fun i _ ↦ hx.2 i
        _ = ((labels x).card : ℝ) * ε := by rw [← Finset.sum_filter]; simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hx.1) hε
    refine (integral_mono_ae (integrable_finsetSum _ fun i _ ↦ ((haI i).sub (hbI i)).abs)
      (integrable_const _) hPoint).trans_eq ?_
    simp only [integral_const, probReal_univ, one_smul]
  change ((∑ i, A i) - ∑ i, B i).totalVariation univ ≤ _
  calc
    _ ≤ ∑ i, ENNReal.ofReal (e i) := by
      simpa only [one_smul, ENNReal.ofReal_one, one_mul] using
        deletionMixture_totalVariation_le Finset.univ (fun _ ↦ (1 : ℝ)) A B (fun i ↦ ENNReal.ofReal (e i))
          (fun _ _ ↦ zero_le_one) (fun i _ ↦ hTV i)
    _ = ENNReal.ofReal (∫ x, ∑ i, |a i x - b i x| ∂ν) := by
      have hi (i : I) : Integrable (fun x ↦ |a i x - b i x|) ν := ((haI i).sub (hbI i)).abs
      rw [integral_finsetSum (Finset.univ : Finset I) (fun i _ ↦ hi i)]
      have he (i : I) : 0 ≤ e i := integral_nonneg fun _ ↦ abs_nonneg _
      exact (ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ he i)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hIntegrated

end
end BoseEinstein
