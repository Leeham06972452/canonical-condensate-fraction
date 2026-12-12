import BoseEinstein.ExchangeFillingNativeManyChartForm
import BoseEinstein.ExchangeFillingNativeManyChartSpecies
import BoseEinstein.ExchangeFillingManyChartKineticReblock

/-! Native directional derivative covariance survives the exact graph closure. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped BigOperators Classical ENNReal Topology
noncomputable section

open private waveRelabel waveRelabel_ae measurePreserving_waveRelabel
  from BoseEinstein.ExchangeFillingCoordinateRotationWave

variable {C : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} {m : ℕ}

local notation "I" => Fin (m + 1)
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "μ₁" => pointVolume C L M
local notation "nativeVolume" => Measure.pi (fun _ : I ↦ μ₁)
local notation "D" => I × Fin 3
local notation "W" => Lp ℂ 2 nativeVolume
local notation "S" => Option (C × Bool)
local notation "Tagged" => (Σ s : S, outputTorus L M s)
local notation "ν" => Measure.pi (fun _ : I ↦ exchangeSpeciesSumMeasure (outputSpeciesVolume L M (C := C)))

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- Relabelling a symmetric output also relabels its differentiated coordinate. -/
theorem directionalDerivative_relabel_of_symmetric (V : (I → Point) → ℂ)
    (hV : ∀ (σ : Equiv.Perm I) z, V (z ∘ σ) = V z) (σ : Equiv.Perm I)
    (a : I) (j : Fin 3) (x : I → Point) :
    directionalDerivative a j V (x ∘ σ) = directionalDerivative (σ a) j V x := by
  have hShift (t : ℝ) : Function.update (x ∘ σ) a (shiftPoint j t (x (σ a))) =
      Function.update x (σ a) (shiftPoint j t (x (σ a))) ∘ σ := by
    funext i
    by_cases hi : i = a
    · subst i
      simp [Function.comp_apply]
    · simp [Function.comp_apply, hi, σ.injective.ne hi]
  unfold directionalDerivative
  simp_rw [Function.comp_apply, hShift, hV]

set_option maxHeartbeats 1400000 in
omit [MeasurableSingletonClass C] in
/-- Every native graph limit of symmetric outputs has an equivariant derivative family. -/
theorem derivative_equivariant_of_mem_outputDirectionalJets_closure
    (A : Set ((I → Point) → ℂ)) (hSym : ∀ V ∈ A, ∀ (σ : Equiv.Perm I) z, V (z ∘ σ) = V z)
    (J : W × (D → W)) (hJ : J ∈ closure (outputDirectionalJets A)) :
    ∀ (σ : Equiv.Perm I) (q : D), ∀ᵐ x ∂nativeVolume, J.2 q (x ∘ σ) = J.2 (σ q.1, q.2) x := by
  let K := {J : W × (D → W) | ∀ (σ : Equiv.Perm I) (q : D),
    waveRelabel (μ := μ₁) σ (J.2 q) = J.2 (σ q.1, q.2)}
  have hClosed : IsClosed K := by
    have hK : K = ⋂ σ : Equiv.Perm I, ⋂ q : D,
        {J : W × (D → W) | waveRelabel (μ := μ₁) σ (J.2 q) = J.2 (σ q.1, q.2)} := by
      ext J
      simp [K]
    rw [hK]
    exact isClosed_iInter fun σ ↦ isClosed_iInter fun q ↦ isClosed_eq
      ((waveRelabel (μ := μ₁) σ).continuous.comp ((continuous_apply q).comp continuous_snd))
      ((continuous_apply (σ q.1, q.2)).comp continuous_snd)
  have hSub : outputDirectionalJets A ⊆ K := by
    rintro Y ⟨V, hA, _, _, hV, hD, rfl⟩ σ q
    let f (q : D) := (hD q).toLp (directionalDerivative q.1 q.2 V)
    apply Lp.ext
    filter_upwards [waveRelabel_ae σ (f q), (measurePreserving_waveRelabel (μ := μ₁) σ).quasiMeasurePreserving.ae
      (hD q).coeFn_toLp, (hD (σ q.1, q.2)).coeFn_toLp] with x hF hx hy
    change waveRelabel (μ := μ₁) σ (f q) x = f (σ q.1, q.2) x
    rw [hF, hx, hy, directionalDerivative_relabel_of_symmetric V (hSym V hA) σ q.1 q.2 x]
  have hCov : J ∈ K := closure_minimal hSub hClosed hJ
  intro σ q
  exact (waveRelabel_ae σ (J.2 q)).symm.trans (by rw [hCov σ q])

set_option maxHeartbeats 1000000 in
omit [MeasurableSingletonClass C] in
/-- Reading the same gradients in the measured tags preserves their exact label covariance. -/
theorem outputTagging_derivative_equivariant (e : D → W)
    (he : ∀ (σ : Equiv.Perm I) (q : D), ∀ᵐ x ∂nativeVolume, e q (x ∘ σ) = e (σ q.1, q.2) x) :
    ∀ (σ : Equiv.Perm I) (q : D), ∀ᵐ z ∂ν, outputTagging (e q) (z ∘ σ) = outputTagging (e (σ q.1, q.2)) z := by
  intro σ q
  let f (z : I → Tagged) := fun a ↦ outputPointOfSpecies L M (z a)
  have hf : MeasurePreserving f ν nativeVolume := measurePreserving_outputPointOfSpecies_pi
  have hP : MeasurePreserving (fun z : I → Tagged ↦ z ∘ σ) ν ν := measurePreserving_waveRelabel σ
  have hq := Lp.coeFn_compMeasurePreserving (e q) hf
  have hq' := Lp.coeFn_compMeasurePreserving (e (σ q.1, q.2)) hf
  filter_upwards [hP.quasiMeasurePreserving.ae hq, hq', hf.quasiMeasurePreserving.ae (he σ q)] with z hz hw hE
  change outputTagging (e q) (z ∘ σ) = e q (f z ∘ σ) at hz
  change outputTagging (e (σ q.1, q.2)) z = e (σ q.1, q.2) (f z) at hw
  exact hz.trans (hE.trans hw.symm)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
