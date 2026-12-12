import BoseEinstein.ExchangeFillingNativeInputNormalization
import BoseEinstein.LocalPhysicalPairComparison

/-! The actual normalized native two-species input carries the physical hard core. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal

open private exchangeFillingOrderedInputProjection measurePreserving_exchangeFillingOrderedInputProjection
  from BoseEinstein.ExchangeFillingNativeProductMeasure
open private exchangeFillingPhysicalConfiguration from BoseEinstein.ExchangeFillingNativeProductInput
open private orderedSymmetricSum orderedSymmetricNormalization from BoseEinstein.ExchangeFillingNativeInputNormalization
open private waveRelabel waveRelabel_ae measurePreserving_waveRelabel from BoseEinstein.ExchangeFillingCoordinateRotationWave
open private notMem_hardSphereDomain_of_torusDistance_le from BoseEinstein.LocalPhysicalPairComparison

noncomputable section

variable (b c : Box)
local notation "Labels" => Fin b.particles ⊕ Fin c.particles
local notation "Point" => Torus b.side ⊕ Torus c.side
local notation "ΣVol" => localExchangeSumVolume b.side c.side
local notation "InputVolume" => Measure.pi fun _ : Labels ↦ ΣVol
local notation "ProductVolume" => Measure.prod (volume : Measure (Configuration b)) (volume : Measure (Configuration c))

local instance : IsFiniteMeasure ΣVol := by unfold localExchangeSumVolume; infer_instance

private theorem exchangeFillingOrderedInputExtend_ae_physicalHardCore
    {a : ℝ} (F : Configuration b × Configuration c → ℂ)
    (hF : ∀ᵐ z ∂ProductVolume, F z = 0 ∨ z.1 ∈ hardSphereDomain b a) :
    ∀ᵐ x ∂InputVolume, exchangeFillingOrderedInputExtend b c F x = 0 ∨
      ∀ i j : Labels, ∀ y z : Torus b.side, i ≠ j → x i = .inl y → x j = .inl z →
        a ≤ torusDistance b.side y z := by
  have hPull := (measurePreserving_exchangeFillingOrderedInputProjection b c).quasiMeasurePreserving.ae hF
  filter_upwards [(ae_restrict_iff' (measurableSet_exchangeFillingOrderedInputBranch b c)).mp hPull] with x hx
  by_cases hBranch : x ∈ exchangeFillingOrderedInputBranch b c
  · rcases hx hBranch with hx | hx
    · left
      rw [exchangeFillingOrderedInputExtend, indicator_of_mem hBranch]
      exact hx
    right
    have hLeft (i : Labels) (y : Torus b.side) (hi : x i = .inl y) :
        ∃ k : Fin b.particles, i = .inl k ∧ (exchangeFillingOrderedInputProjection b c x).1 k = y := by
      cases i with
      | inl k =>
        refine ⟨k, rfl, ?_⟩
        simp [exchangeFillingOrderedInputProjection, exchangeFillingPhysicalConfiguration, hi]
      | inr k =>
        have hTag := hBranch.2 k
        rw [hi] at hTag
        exact (Bool.false_ne_true hTag).elim
    intro i j y z hij hi hj
    obtain ⟨i', hi', hY⟩ := hLeft i y hi
    obtain ⟨j', hj', hZ⟩ := hLeft j z hj
    have hij' : i' ≠ j' := fun he ↦ hij (hi'.trans ((congrArg Sum.inl he).trans hj'.symm))
    by_contra! hDist
    apply notMem_hardSphereDomain_of_torusDistance_le b hij' _ hx
    rw [hY, hZ]
    exact hDist.le
  · left
    rw [exchangeFillingOrderedInputExtend, indicator_of_notMem hBranch]

set_option maxHeartbeats 1700000 in
/-- Embedding and normalizing the product wave preserves the physical hard
core in the actual native labelled input used by the rotation. -/
theorem exchangeFillingNativeNormalizedSymmetrize_ae_physicalHardCore
    {a : ℝ} (U : Lp ℂ 2 ProductVolume)
    (hU : ∀ᵐ z ∂ProductVolume, U z = 0 ∨ z.1 ∈ hardSphereDomain b a) :
    let Ψ := (exchangeFillingNativeNormalizedSymmetrize b c (exchangeFillingOrderedInputIsometry b c U)).val
    ∀ᵐ x ∂InputVolume, Ψ x = 0 ∨
      ∀ i j : Labels, ∀ y z : Torus b.side, i ≠ j → x i = .inl y → x j = .inl z →
        a ≤ torusDistance b.side y z := by
  intro Ψ
  let F := exchangeFillingOrderedInputIsometry b c U
  let S := orderedSymmetricSum b c F
  let r : ℂ := ((Real.sqrt (orderedSymmetricNormalization b c))⁻¹ : ℝ)
  have hBase : ∀ᵐ x ∂InputVolume, F x = 0 ∨
      ∀ i j : Labels, ∀ y z : Torus b.side, i ≠ j → x i = .inl y → x j = .inl z →
        a ≤ torusDistance b.side y z := by
    filter_upwards [exchangeFillingOrderedInputIsometry_ae b c U EventuallyEq.rfl,
      exchangeFillingOrderedInputExtend_ae_physicalHardCore b c U hU] with x hF hCore
    rw [hF]
    exact hCore
  have hRel : ∀ᵐ x ∂InputVolume, ∀ σ : Equiv.Perm Labels, (waveRelabel σ F) x = 0 ∨
      ∀ i j : Labels, ∀ y z : Torus b.side, i ≠ j → x i = .inl y → x j = .inl z →
        a ≤ torusDistance b.side y z := by
    apply ae_all_iff.mpr
    intro σ
    filter_upwards [waveRelabel_ae σ F,
      (measurePreserving_waveRelabel (μ := ΣVol) σ).quasiMeasurePreserving.ae hBase] with x hR hCore
    rw [hR]
    rcases hCore with hZero | hCore
    · exact Or.inl hZero
    right
    intro i j y z hij hi hj
    exact hCore (σ.symm i) (σ.symm j) y z (σ.symm.injective.ne hij)
      (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi)
      (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hj)
  have hSum : ∀ᵐ x ∂InputVolume, S x = (∑ σ : Equiv.Perm Labels, (waveRelabel σ F) x) := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun σ : Equiv.Perm Labels ↦ waveRelabel σ F)] with x hx
    exact hx.trans (Finset.sum_apply _ _ _)
  filter_upwards [hRel, hSum, Lp.coeFn_smul r S] with x hRel hSum hScale
  by_cases hCore : ∀ i j : Labels, ∀ y z : Torus b.side, i ≠ j → x i = .inl y → x j = .inl z →
      a ≤ torusDistance b.side y z
  · exact Or.inr hCore
  left
  have hΨ : Ψ = r • S := by
    simp only [Ψ, exchangeFillingNativeNormalizedSymmetrize, r, S, F]
  rw [hΨ, hScale, Pi.smul_apply, hSum]
  rw [Finset.sum_eq_zero (fun σ _ ↦ (hRel σ).resolve_right hCore), smul_zero]

/-- In particular, the hard-sphere form-domain state tensored with any
auxiliary wave gives the required support on the actual normalized input. -/
theorem exchangeFillingNativeNormalizedProduct_ae_physicalHardCore
    (a : SideLength) (w : Jet b) (hw : w ∈ formDomain b (.hardSphere a))
    (v : ConfigurationL2 c) :
    let F := cutProductL2 w.1 v
    let Ψ := (exchangeFillingNativeNormalizedSymmetrize b c (exchangeFillingOrderedInputIsometry b c F)).val
    ∀ᵐ x ∂InputVolume, Ψ x = 0 ∨
      ∀ i j : Labels, ∀ y z : Torus b.side, i ≠ j → x i = .inl y → x j = .inl z →
        a.val ≤ torusDistance b.side y z := by
  intro F Ψ
  apply exchangeFillingNativeNormalizedSymmetrize_ae_physicalHardCore
  obtain ⟨ψ, hψ⟩ := formDomain_supported_hardSphere b a w hw
  have hZero := (mem_hardSphereSubmodule b a.val ψ.val).1 ψ.property
  filter_upwards [cutProductL2_ae w.1 v, (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure (Configuration b))) (ν := (volume : Measure (Configuration c)))).ae hZero] with z hF hz
  by_cases hs : z.1 ∈ hardSphereDomain b a.val
  · exact Or.inr hs
  · left
    change cutProductL2 w.1 v z = 0
    rw [hF, ← hψ, hz hs, zero_mul]

end
end BoseEinstein
