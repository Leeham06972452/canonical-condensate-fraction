import BoseEinstein.EndpointAffinity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Terminal-cube deletion weights

The reverse Jensen step applies to a sum of retained arm weights even when
the excluded points differ between the summands. The transport comparison
then gives an affinity bound in terms of the masses and the three errors in
the deletion laws.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

/-- A closed endpoint summand bounded below on its retained set and above
everywhere is controlled by its terminal-cube mean. -/
theorem endpointTerm_le_mean_of_retainedSet {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Integrable f μ)
    (hf₀ : ∀ x, 0 ≤ f x) {G : Set X} (hG : MeasurableSet G)
    {k R δ : ℝ} (hk : 0 ≤ k) (hR : 0 ≤ R) (hδ : δ < 1)
    (hVol : 1 - δ ≤ (μ G).toReal)
    (hFloor : ∀ x ∈ G, k ≤ f x) (hCeil : ∀ x, f x ≤ R * k) (x : X) :
    f x ≤ R / (1 - δ) * ∫ y, f y ∂μ := by
  have hI : Integrable (G.indicator fun _ ↦ k) μ := (integrable_const k).indicator hG
  have hLower : k * (1 - δ) ≤ ∫ y, f y ∂μ := by
    calc
      _ ≤ k * (μ G).toReal := mul_le_mul_of_nonneg_left hVol hk
      _ = ∫ y, G.indicator (fun _ ↦ k) y ∂μ := by
        rw [integral_indicator hG, setIntegral_const, measureReal_def, smul_eq_mul, mul_comm]
      _ ≤ _ := by
        apply integral_mono hI hf
        intro y
        by_cases hy : y ∈ G
        · simpa only [indicator_of_mem hy] using hFloor y hy
        · simpa only [indicator_of_notMem hy] using hf₀ y
  calc
    f x ≤ R * k := hCeil x
    _ ≤ R * ((∫ y, f y ∂μ) / (1 - δ)) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ (sub_pos.mpr hδ)).2 hLower) hR
    _ = _ := by ring

/-- Term-dependent excluded sets with the same volume bound give the same
mean comparison for the full closed endpoint density. -/
theorem endpointSum_le_mean_of_retainedSets {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (s : Finset ι) (f : ι → X → ℝ)
    (G : ι → Set X) (k : ι → ℝ) {R δ : ℝ} (hR : 0 ≤ R) (hδ : δ < 1)
    (hf : ∀ i ∈ s, Integrable (f i) μ) (hf₀ : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hG : ∀ i ∈ s, MeasurableSet (G i)) (hk : ∀ i ∈ s, 0 ≤ k i)
    (hVol : ∀ i ∈ s, 1 - δ ≤ (μ (G i)).toReal)
    (hFloor : ∀ i ∈ s, ∀ x ∈ G i, k i ≤ f i x)
    (hCeil : ∀ i ∈ s, ∀ x, f i x ≤ R * k i) (x : X) :
    (∑ i ∈ s, f i x) ≤ R / (1 - δ) * ∫ y, ∑ i ∈ s, f i y ∂μ := by
  rw [integral_finsetSum s hf, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi ↦
    endpointTerm_le_mean_of_retainedSet (hf i hi) (hf₀ i hi) (hG i hi) (hk i hi) hR hδ
      (hVol i hi) (hFloor i hi) (hCeil i hi) x)

/-- Replacing an observed retained count by its conditional mean incurs
only the additional error of approximating that mean by the deletion mass. -/
theorem integral_abs_terminalDeletionMass_sub_le {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {observed deletionMass : Ω → ℝ} (hObs : Integrable observed μ)
    (hMass : Integrable deletionMass μ) {e ε : ℝ}
    (hApprox : ∀ᵐ x ∂μ, |deletionMass x - μ[observed | m] x| ≤ ε) :
    (∫ x, |deletionMass x - e| ∂μ) ≤ ε + ∫ x, |observed x - e| ∂μ := by
  let C := μ[observed | m]
  have hC : Integrable C μ := integrable_condExp
  have hMassC : Integrable (fun x ↦ |deletionMass x - C x|) μ := (hMass.sub hC).abs
  have hCe : Integrable (fun x ↦ |C x - e|) μ := (hC.sub (integrable_const e)).abs
  have hError : (∫ x, |deletionMass x - C x| ∂μ) ≤ ε := by
    have h := integral_mono_ae hMassC (integrable_const ε) hApprox
    rwa [integral_const, probReal_univ, one_smul] at h
  have hEq : μ[(fun x ↦ observed x - e) | m] =ᵐ[μ] fun x ↦ C x - e := by
    have h := condExp_sub hObs (integrable_const e) m
    rw [condExp_const hm] at h
    exact h
  have hJensen : (∫ x, |C x - e| ∂μ) ≤ ∫ x, |observed x - e| ∂μ := by
    calc
      _ = ∫ x, ‖μ[(fun x ↦ observed x - e) | m] x‖ ∂μ := by
        apply integral_congr_ae
        filter_upwards [hEq] with x hx
        rw [hx, Real.norm_eq_abs]
      _ ≤ _ := by
        simpa only [Real.norm_eq_abs] using
          (integral_norm_condExp_le (μ := μ) (m := m) (fun x ↦ observed x - e))
  calc
    _ ≤ ∫ x, |deletionMass x - C x| + |C x - e| ∂μ := by
      apply integral_mono ((hMass.sub (integrable_const e)).abs) (hMassC.add hCe)
      intro x
      have h := abs_add_le (deletionMass x - C x) (C x - e)
      rwa [sub_add_sub_cancel] at h
    _ = (∫ x, |deletionMass x - C x| ∂μ) + ∫ x, |C x - e| ∂μ := integral_add hMassC hCe
    _ ≤ _ := add_le_add hError hJensen

/-- The common environment weight for transporting a retained deletion. -/
def commonDeletionWeight (e δ a b : ℝ) : ℝ :=
  if δ / 2 ≤ min a b then min e (min a b) else 0

theorem commonDeletionWeight_mem_Icc {e δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e)
    (a b : ℝ) : commonDeletionWeight e δ a b ∈ Icc (0 : ℝ) e := by
  unfold commonDeletionWeight
  split
  · rename_i h
    exact ⟨le_min (hδ₀.trans hδ) ((by positivity : 0 ≤ δ / 2).trans h), min_le_left _ _⟩
  · exact ⟨le_rfl, hδ₀.trans hδ⟩

theorem measurable_commonDeletionWeight {Ω : Type*} [MeasurableSpace Ω] {e δ : ℝ}
    {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x ↦ commonDeletionWeight e δ (a x) (b x)) :=
  (measurable_const.min (ha.min hb)).ite (measurableSet_le measurable_const (ha.min hb)) measurable_const

/-- The cutoff on small endpoint weights costs at most twice their combined
absolute deviation from the target mass. -/
theorem commonDeletionWeight_sub_le (e δ a b : ℝ) (hδ : δ ≤ e) :
    e - commonDeletionWeight e δ a b ≤ 2 * (|a - e| + |b - e|) := by
  by_cases h : δ / 2 ≤ min a b
  · rw [commonDeletionWeight, ite_eq_left h]
    have h₀ := abs_nonneg (a - e)
    have h₁ := abs_nonneg (b - e)
    have hmin : e - 2 * (|a - e| + |b - e|) ≤ min e (min a b) :=
      le_min (by linarith) (le_min (by linarith [neg_abs_le (a - e)])
        (by linarith [neg_abs_le (b - e)]))
    linarith
  · rw [commonDeletionWeight, ite_eq_right h, sub_zero]
    have hlt := lt_of_not_ge h
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab] at hlt
      linarith [neg_abs_le (a - e), abs_nonneg (b - e)]
    · rw [min_eq_right hba] at hlt
      linarith [neg_abs_le (b - e), abs_nonneg (a - e)]

/-- Terminal deletion masses that are close in mean absolute error to (e)
give a common environment mass close to (e). -/
theorem integral_commonDeletionWeight_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a b : Ω → ℝ} {e δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e) (ha : Measurable a) (hb : Measurable b)
    (haI : Integrable a μ) (hbI : Integrable b μ) :
    e - 2 * ((∫ x, |a x - e| ∂μ) + ∫ x, |b x - e| ∂μ) ≤
      ∫ x, commonDeletionWeight e δ (a x) (b x) ∂μ := by
  let M (x : Ω) := commonDeletionWeight e δ (a x) (b x)
  have hM : Measurable M := measurable_commonDeletionWeight ha hb
  have hMI : Integrable M μ := by
    apply (integrable_const e).mono' hM.aestronglyMeasurable
    filter_upwards with x
    have hx := commonDeletionWeight_mem_Icc hδ₀ hδ (a x) (b x)
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2
  have hA : Integrable (fun x ↦ |a x - e|) μ := (haI.sub (integrable_const e)).abs
  have hB : Integrable (fun x ↦ |b x - e|) μ := (hbI.sub (integrable_const e)).abs
  have hErr : Integrable (fun x ↦ 2 * (|a x - e| + |b x - e|)) μ :=
    (hA.add hB).const_mul 2
  have h := integral_mono ((integrable_const e).sub hMI) hErr
    (fun x ↦ commonDeletionWeight_sub_le e δ (a x) (b x) hδ)
  change (∫ x, e - M x ∂μ) ≤ ∫ x, 2 * (|a x - e| + |b x - e|) ∂μ at h
  rw [integral_sub (integrable_const e) hMI, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_add hA hB] at h
  change _ ≤ ∫ x, M x ∂μ
  linarith

/-- The common mass after route acceptance loses at most the target mass
times the mean rejection probability. No independence between acceptance
and the two endpoint weights is needed. -/
theorem integral_commonDeletionWeight_mul_accept_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a b accept : Ω → ℝ} {e δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e) (ha : Measurable a) (hb : Measurable b)
    (haI : Integrable a μ) (hbI : Integrable b μ)
    (hAccept : Measurable accept) (hProb : ∀ᵐ x ∂μ, accept x ∈ Icc (0 : ℝ) 1) :
    e - 2 * ((∫ x, |a x - e| ∂μ) + ∫ x, |b x - e| ∂μ) - e * (∫ x, 1 - accept x ∂μ) ≤
      ∫ x, commonDeletionWeight e δ (a x) (b x) * accept x ∂μ := by
  let M (x : Ω) := commonDeletionWeight e δ (a x) (b x)
  have hM : Measurable M := measurable_commonDeletionWeight ha hb
  have hIcc (x : Ω) : M x ∈ Icc (0 : ℝ) e := commonDeletionWeight_mem_Icc hδ₀ hδ (a x) (b x)
  have hMInt : Integrable M μ := (integrable_const e).mono' hM.aestronglyMeasurable <|
    Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (hIcc x).1).symm ▸ (hIcc x).2
  have hAccInt : Integrable (fun x ↦ M x * accept x) μ := by
    apply (integrable_const e).mono' (hM.mul hAccept).aestronglyMeasurable
    filter_upwards [hProb] with x hx
    change ‖M x * accept x‖ ≤ e
    rw [Real.norm_of_nonneg (mul_nonneg (hIcc x).1 hx.1)]
    exact (mul_le_of_le_one_right (hIcc x).1 hx.2).trans (hIcc x).2
  have hRejectInt : Integrable (fun x ↦ 1 - accept x) μ := by
    apply (integrable_const (1 : ℝ)).mono'
      (measurable_const.sub hAccept).aestronglyMeasurable
    filter_upwards [hProb] with x hx
    change ‖1 - accept x‖ ≤ 1
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hx.2)]
    exact sub_le_self _ hx.1
  have hLossInt : Integrable (fun x ↦ M x * (1 - accept x)) μ := by
    convert hMInt.sub hAccInt using 1
    funext x
    simp only [Pi.sub_apply, mul_sub, mul_one]
  have hLoss : (∫ x, M x * (1 - accept x) ∂μ) ≤ e * ∫ x, 1 - accept x ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae hLossInt (hRejectInt.const_mul _)
    filter_upwards [hProb] with x hx
    exact mul_le_mul_of_nonneg_right (hIcc x).2 (sub_nonneg.mpr hx.2)
  have hSplit : (∫ x, M x * accept x ∂μ) + (∫ x, M x * (1 - accept x) ∂μ) =
      ∫ x, M x ∂μ := by
    rw [← integral_add hAccInt hLossInt]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hLower := integral_commonDeletionWeight_ge hδ₀ hδ ha hb haI hbI
  change _ ≤ ∫ x, M x ∂μ at hLower
  change _ ≤ ∫ x, M x * accept x ∂μ
  linarith only [hLower, hSplit, hLoss]

private theorem min_sub_two_abs_le {a b aRef bRef c d : ℝ} (hc : c ≤ aRef) (hd : d ≤ bRef) :
    min c d - |a - aRef| - |b - bRef| ≤ min a b := by
  apply le_min
  · linarith [min_le_left c d, neg_abs_le (a - aRef), abs_nonneg (b - bRef)]
  · linarith [min_le_right c d, neg_abs_le (b - bRef), abs_nonneg (a - aRef)]

private theorem realMin_eq_half (a b : ℝ) : min a b = (a + b - |a - b|) / 2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem integrable_realMin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ min (f x) (g x)) μ := by
  simp_rw [realMin_eq_half]
  exact ((hf.add hg).sub (hf.sub hg).abs).div_const 2

private theorem integral_realMin_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, min (f x) (g x) ∂μ) =
      ((∫ x, f x ∂μ) + (∫ x, g x ∂μ) - ∫ x, |f x - g x| ∂μ) / 2 := by
  have hSum : Integrable (fun x ↦ f x + g x) μ := hf.add hg
  have hDiff : Integrable (fun x ↦ |f x - g x|) μ := (hf.sub hg).abs
  simp_rw [realMin_eq_half]
  rw [integral_div, integral_sub hSum hDiff, integral_add hf hg]

/-- Transported subdensities controlled in total mass give an affinity
bound for the true deletion densities after the two approximation losses. -/
theorem deletionAffinity_ge_of_transport {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g f' g' fTransport gTransport : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hf' : Integrable f' μ) (hg' : Integrable g' μ)
    (hfT : Integrable fTransport μ) (hgT : Integrable gTransport μ)
    (hf₀ : 0 ≤ᵐ[μ] f) (hg₀ : 0 ≤ᵐ[μ] g)
    (hDomF : fTransport ≤ᵐ[μ] f') (hDomG : gTransport ≤ᵐ[μ] g')
    {m εF εG εT : ℝ}
    (hMassF : m ≤ ∫ x, fTransport x ∂μ) (hMassG : m ≤ ∫ x, gTransport x ∂μ)
    (hErrF : (∫ x, |f x - f' x| ∂μ) ≤ εF)
    (hErrG : (∫ x, |g x - g' x| ∂μ) ≤ εG)
    (hErrT : (∫ x, |fTransport x - gTransport x| ∂μ) ≤ εT) :
    m - εT / 2 - εF - εG ≤ densityAffinity μ f g := by
  let errF (x : Ω) := |f x - f' x|
  let errG (x : Ω) := |g x - g' x|
  have hErrFInt : Integrable errF μ := (hf.sub hf').abs
  have hErrGInt : Integrable errG μ := (hg.sub hg').abs
  have hMinT := integrable_realMin hfT hgT
  have hMin := integrable_realMin hf hg
  have hMassT : m - εT / 2 ≤ ∫ x, min (fTransport x) (gTransport x) ∂μ := by
    rw [integral_realMin_eq hfT hgT]
    linarith
  have hLoss : (∫ x, min (fTransport x) (gTransport x) ∂μ) -
      (∫ x, errF x ∂μ) - (∫ x, errG x ∂μ) ≤ ∫ x, min (f x) (g x) ∂μ := by
    have hDiff : Integrable (fun x ↦ min (fTransport x) (gTransport x) - errF x) μ :=
      hMinT.sub hErrFInt
    calc
      _ = ∫ x, min (fTransport x) (gTransport x) - errF x - errG x ∂μ := by
        rw [integral_sub hDiff hErrGInt, integral_sub hMinT hErrFInt]
      _ ≤ _ := by
        apply integral_mono_ae (hDiff.sub hErrGInt) hMin
        filter_upwards [hDomF, hDomG] with x hx hy
        exact min_sub_two_abs_le hx hy
  have hBound := affinity_ge_of_integrable hf hg hf₀ hg₀
  rw [← integral_realMin_eq hf hg] at hBound
  dsimp only [errF, errG] at hLoss
  linarith

/-- The averaged-kernel inequality for a nonnegative kernel stated using
the extended nonnegative path integral. -/
theorem ofReal_affinity_div_le_lintegral_openKernel {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (common : Measure Ω) [SFinite common] (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Ω → X → ℝ) (g : Ω → Y → ℝ) (K : X × Y → ℝ≥0∞) {D : ℝ} (hD : 0 < D)
    (hf : ∀ ω, Integrable (f ω) μ) (hg : ∀ ω, Integrable (g ω) ν)
    (hf₀ : ∀ ω x, 0 ≤ f ω x) (hg₀ : ∀ ω y, 0 ≤ g ω y)
    (hfB : ∀ ω, ∀ᵐ x ∂μ, f ω x ≤ D * (∫ y, f ω y ∂μ))
    (hgB : ∀ ω, ∀ᵐ y ∂ν, g ω y ≤ D * (∫ x, g ω x ∂ν))
    (hProduct : Integrable (fun p : Ω × (X × Y) ↦ Real.sqrt (f p.1 p.2.1 * g p.1 p.2.2))
      (common.prod (μ.prod ν)))
    (hAffinity : Integrable (fun ω ↦ Real.sqrt ((∫ x, f ω x ∂μ) * (∫ y, g ω y ∂ν))) common)
    (hLower : ∀ᵐ p ∂μ.prod ν, ENNReal.ofReal (∫ ω, Real.sqrt (f ω p.1 * g ω p.2) ∂common)
      ≤ K p) :
    ENNReal.ofReal (densityAffinity common (fun ω ↦ ∫ x, f ω x ∂μ) (fun ω ↦ ∫ y, g ω y ∂ν) / D)
      ≤ ∫⁻ p, K p ∂μ.prod ν := by
  let C (p : X × Y) := ∫ ω, Real.sqrt (f ω p.1 * g ω p.2) ∂common
  have hC : Integrable C (μ.prod ν) := hProduct.integral_prod_right
  have hC₀ (p : X × Y) : 0 ≤ C p := integral_nonneg (fun _ ↦ Real.sqrt_nonneg _)
  have h := affinity_div_le_averaged_openKernel common μ ν f g C hD hf hg hf₀ hg₀
    hfB hgB hProduct hAffinity hC (Eventually.of_forall fun p ↦ le_rfl (a := C p))
  apply (ENNReal.ofReal_le_ofReal h).trans
  rw [ofReal_integral_eq_lintegral_ofReal hC (Eventually.of_forall hC₀)]
  exact lintegral_mono_ae hLower

end
end BoseEinstein
