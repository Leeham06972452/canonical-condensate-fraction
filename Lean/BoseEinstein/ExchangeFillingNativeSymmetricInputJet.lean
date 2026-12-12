import BoseEinstein.ExchangeFillingNativeProductDerivative
import BoseEinstein.ExchangeFillingNativeInputNormalization

/-! The actual normalization of an ordered input acts continuously on its native jet. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped BigOperators ENNReal Topology
noncomputable section

open private waveRelabel waveRelabel_ae measurePreserving_waveRelabel
  from BoseEinstein.ExchangeFillingCoordinateRotationWave
open private orderedSymmetricSum orderedSymmetricNormalization from BoseEinstein.ExchangeFillingNativeInputNormalization
open private exchangeFillingInputDirectionalDerivative_hasDeriv from BoseEinstein.ExchangeFillingNativeRoutingIntegral

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable (b c : Box)

local notation "Labels" => Fin b.particles ⊕ Fin c.particles
local notation "Point" => Torus b.side ⊕ Torus c.side
local notation "pointVolume" => localExchangeSumVolume b.side c.side
local notation "nativeVolume" => Measure.pi fun _ : Labels ↦ pointVolume
local notation "Wave" => Lp ℂ 2 nativeVolume
local notation "JetSpace" => Wave × (Labels × Fin 3 → Wave)
local notation "scale" => (((Real.sqrt (orderedSymmetricNormalization b c))⁻¹ : ℝ) : ℂ)

local instance : IsFiniteMeasure pointVolume := by unfold localExchangeSumVolume; infer_instance

/-- The pointwise normalized bosonic representative on the native torus sum. -/
def exchangeFillingPointwiseOrderedSymmetrize (U : (Labels → Point) → ℂ) (x : Labels → Point) : ℂ :=
  scale * ∑ σ : Equiv.Perm Labels, U (x ∘ σ)

/-- Normalize and symmetrize the wave and transport all its actual
directional components along the same label permutations. -/
def exchangeFillingOrderedSymmetricJet (u : JetSpace) : JetSpace :=
  ((exchangeFillingNativeNormalizedSymmetrize b c u.1).val, fun q ↦
    scale • ∑ σ : Equiv.Perm Labels, waveRelabel σ (u.2 (σ.symm q.1, q.2)))

theorem continuous_exchangeFillingOrderedSymmetricJet : Continuous (exchangeFillingOrderedSymmetricJet b c) := by
  apply Continuous.prodMk
  · change Continuous (fun u : JetSpace ↦ scale • ∑ σ : Equiv.Perm Labels, waveRelabel σ u.1)
    have hC (σ : Equiv.Perm Labels) : Continuous (fun u : JetSpace ↦ waveRelabel σ u.1) :=
      (waveRelabel (μ := pointVolume) σ).continuous.comp continuous_fst
    exact (continuous_finsetSum Finset.univ fun σ _ ↦ hC σ).const_smul scale
  · apply continuous_pi
    intro q
    have hC (σ : Equiv.Perm Labels) : Continuous (fun u : JetSpace ↦ waveRelabel σ (u.2 (σ.symm q.1, q.2))) := by
      have hD : Continuous (fun u : JetSpace ↦ u.2 (σ.symm q.1, q.2)) :=
        (continuous_apply (σ.symm q.1, q.2)).comp continuous_snd
      exact (waveRelabel (μ := pointVolume) σ).continuous.comp hD
    exact (continuous_finsetSum Finset.univ fun σ _ ↦ hC σ).const_smul scale

theorem exchangeFillingPointwiseOrderedSymmetrize_smooth (o : Torus b.side) (p : Torus c.side)
    {U : (Labels → Point) → ℂ} (hU : ExchangeFillingInputSmooth o p U) :
    ExchangeFillingInputSmooth o p (exchangeFillingPointwiseOrderedSymmetrize b c U) := by
  intro s
  change ContDiff ℝ smoothOrder (fun Z : Labels → Fin 3 → ℝ ↦ scale *
    ∑ σ : Equiv.Perm Labels, U ((fun i ↦ exchangeFillingInputProject o p (s i) (Z i)) ∘ σ))
  apply contDiff_const.mul
  apply ContDiff.sum
  intro σ _
  exact (hU (s ∘ σ)).comp (contDiff_pi.2 fun i ↦ contDiff_apply ℝ (Fin 3 → ℝ) (σ i))

theorem exchangeFillingPointwiseOrderedSymmetrize_fixedPhysicalNumber (n : ℕ)
    {U : (Labels → Point) → ℂ}
    (hNum : ∀ x, localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ x) ≠ n → U x = 0)
    (x : Labels → Point) (hx : localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ x) ≠ n) :
    exchangeFillingPointwiseOrderedSymmetrize b c U x = 0 := by
  have hCount (σ : Equiv.Perm Labels) :
      localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ (x ∘ σ)) =
        localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ x) :=
    Equiv.sum_comp σ (fun i ↦ if exchangeFillingInputPhysicalTag (x i) then 0 else 1)
  unfold exchangeFillingPointwiseOrderedSymmetrize
  rw [Finset.sum_eq_zero (fun σ _ ↦ hNum _ (hCount σ ▸ hx)), mul_zero]

private theorem exchangeFillingInputShiftAt_comp (a : Labels) (j : Fin 3) (t : ℝ)
    (x : Labels → Point) (σ : Equiv.Perm Labels) :
    exchangeFillingInputShiftAt a j t x ∘ σ =
      exchangeFillingInputShiftAt (σ.symm a) j t (x ∘ σ) := by
  funext i
  by_cases hi : i = σ.symm a
  · subst i
    simp [exchangeFillingInputShiftAt]
  · have hne : σ i ≠ a := fun h ↦ hi (σ.injective (h.trans (σ.apply_symm_apply a).symm))
    simp [exchangeFillingInputShiftAt, Function.update_of_ne hi, Function.update_of_ne hne]

private theorem exchangeFillingInputDirectionalDerivative_pointwiseOrderedSymmetrize
    (o : Torus b.side) (p : Torus c.side) {U : (Labels → Point) → ℂ} (hU : ExchangeFillingInputSmooth o p U)
    (a : Labels) (j : Fin 3) :
    exchangeFillingInputDirectionalDerivative a j (exchangeFillingPointwiseOrderedSymmetrize b c U) =
      fun x ↦ scale * ∑ σ : Equiv.Perm Labels,
        exchangeFillingInputDirectionalDerivative (σ.symm a) j U (x ∘ σ) := by
  funext x
  have hσ (σ : Equiv.Perm Labels) (_ : σ ∈ Finset.univ) :
      HasDerivAt (fun t ↦ U (exchangeFillingInputShiftAt a j t x ∘ σ))
        (exchangeFillingInputDirectionalDerivative (σ.symm a) j U (x ∘ σ)) 0 := by
    simp_rw [exchangeFillingInputShiftAt_comp]
    exact exchangeFillingInputDirectionalDerivative_hasDeriv o p _ j U hU (x ∘ σ)
  exact ((HasDerivAt.fun_sum hσ).const_mul scale).deriv

private theorem scaledRelabelSum_ae (f : Equiv.Perm Labels → Wave)
    (F : Equiv.Perm Labels → (Labels → Point) → ℂ)
    (hF : ∀ σ, f σ =ᵐ[nativeVolume] F σ) :
    scale • (∑ σ, waveRelabel σ (f σ)) =ᵐ[nativeVolume] fun x ↦ scale * ∑ σ, F σ (x ∘ σ) := by
  let S := ∑ σ, waveRelabel σ (f σ)
  have hRel : ∀ᵐ x ∂nativeVolume, ∀ σ, waveRelabel σ (f σ) x = F σ (x ∘ σ) := by
    apply ae_all_iff.2
    intro σ
    exact (waveRelabel_ae σ (f σ)).trans
      ((measurePreserving_waveRelabel (μ := pointVolume) σ).quasiMeasurePreserving.ae (hF σ))
  filter_upwards [Lp.coeFn_smul scale S, Lp.coeFn_finsetSum Finset.univ (fun σ ↦ waveRelabel σ (f σ)), hRel]
    with x hScale hS hx
  change (scale • S) x = _
  rw [hScale, Pi.smul_apply, smul_eq_mul]
  rw [hS, Finset.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun σ _ ↦ hx σ

set_option maxHeartbeats 1400000 in
/-- On a smooth input, actual bosonic normalization of the native graph
is the graph of the pointwise normalized input representative. -/
theorem exchangeFillingOrderedSymmetricJet_smooth (o : Torus b.side) (p : Torus c.side)
    {U : (Labels → Point) → ℂ} (hU : ExchangeFillingInputSmooth o p U) :
    let h₁ := memLp_exchangeFillingInputSmooth o p hU
    let V := exchangeFillingPointwiseOrderedSymmetrize b c U
    let h₂ := memLp_exchangeFillingInputSmooth o p (exchangeFillingPointwiseOrderedSymmetrize_smooth b c o p hU)
    exchangeFillingOrderedSymmetricJet b c
      (h₁.1.toLp U, fun q : Labels × Fin 3 ↦ (h₁.2 q.1 q.2).toLp
        (exchangeFillingInputDirectionalDerivative q.1 q.2 U)) =
      (h₂.1.toLp V, fun q : Labels × Fin 3 ↦ (h₂.2 q.1 q.2).toLp
        (exchangeFillingInputDirectionalDerivative q.1 q.2 V)) := by
  intro h₁ V h₂
  apply Prod.ext
  · apply Lp.ext
    exact (scaledRelabelSum_ae b c (fun _ ↦ h₁.1.toLp U) (fun _ ↦ U)
      (fun _ ↦ h₁.1.coeFn_toLp)).trans h₂.1.coeFn_toLp.symm
  · funext q
    apply Lp.ext
    refine (scaledRelabelSum_ae b c (fun σ ↦ (h₁.2 (σ.symm q.1) q.2).toLp
      (exchangeFillingInputDirectionalDerivative (σ.symm q.1) q.2 U))
      (fun σ ↦ exchangeFillingInputDirectionalDerivative (σ.symm q.1) q.2 U)
      (fun σ ↦ (h₁.2 (σ.symm q.1) q.2).coeFn_toLp)).trans ?_
    rw [← exchangeFillingInputDirectionalDerivative_pointwiseOrderedSymmetrize b c o p hU]
    exact (h₂.2 q.1 q.2).coeFn_toLp.symm

end
end BoseEinstein
