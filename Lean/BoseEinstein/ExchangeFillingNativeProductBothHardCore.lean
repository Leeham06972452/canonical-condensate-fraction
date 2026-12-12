import BoseEinstein.ExchangeFillingNativeInputHardCore
import BoseEinstein.ExchangeFillingNativeInteraction

/-! Exact two-arm hard-core support of the normalized native product input. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

open private exchangeFillingOrderedInputProjection measurePreserving_exchangeFillingOrderedInputProjection
  from BoseEinstein.ExchangeFillingNativeProductMeasure
open private exchangeFillingPhysicalConfiguration exchangeFillingAuxiliaryConfiguration
  from BoseEinstein.ExchangeFillingNativeProductInput
open private orderedSymmetricSum orderedSymmetricNormalization from BoseEinstein.ExchangeFillingNativeInputNormalization
open private waveRelabel waveRelabel_ae measurePreserving_waveRelabel from BoseEinstein.ExchangeFillingCoordinateRotationWave
open private notMem_hardSphereDomain_of_torusDistance_le from BoseEinstein.LocalPhysicalPairComparison

variable (b c : Box)

local notation "Labels" => Fin b.particles ⊕ Fin c.particles
local notation "Point" => Torus b.side ⊕ Torus c.side
local notation "pointVolume" => localExchangeSumVolume b.side c.side
local notation "inputVolume" => Measure.pi fun _ : Labels ↦ pointVolume
local notation "productVolume" => Measure.prod (volume : Measure (Configuration b)) (volume : Measure (Configuration c))

local instance : IsFiniteMeasure pointVolume := by unfold localExchangeSumVolume; infer_instance

private theorem exchangeFillingOrderedInputExtend_ae_hardCore {d : ℝ} (F : Configuration b × Configuration c → ℂ)
    (hF : ∀ᵐ z ∂productVolume, F z = 0 ∨ z.1 ∈ hardSphereDomain b d ∧ z.2 ∈ hardSphereDomain c d) :
    ∀ᵐ x ∂inputVolume, ∀ i j : Labels, i ≠ j →
      exchangeFillingNativeHardCorePair d (.inl (x i)) (.inl (x j)) ≠ 0 →
      exchangeFillingOrderedInputExtend b c F x = 0 := by
  have hPull := (measurePreserving_exchangeFillingOrderedInputProjection b c).quasiMeasurePreserving.ae hF
  filter_upwards [(ae_restrict_iff' (measurableSet_exchangeFillingOrderedInputBranch b c)).mp hPull] with x hx
  intro i j hij hBad
  by_cases hBranch : x ∈ exchangeFillingOrderedInputBranch b c
  · rw [exchangeFillingOrderedInputExtend, indicator_of_mem hBranch]
    rcases hx hBranch with hx | ⟨hL, hM⟩
    · exact hx
    have hLeft (i : Labels) (y : Torus b.side) (hi : x i = .inl y) :
        ∃ k : Fin b.particles, i = .inl k ∧ (exchangeFillingOrderedInputProjection b c x).1 k = y := by
      cases i with
      | inl k => exact ⟨k, rfl, by simp [exchangeFillingOrderedInputProjection, exchangeFillingPhysicalConfiguration, hi]⟩
      | inr k =>
        have hTag := hBranch.2 k
        rw [hi] at hTag
        exact (Bool.false_ne_true hTag).elim
    have hRight (i : Labels) (y : Torus c.side) (hi : x i = .inr y) :
        ∃ k : Fin c.particles, i = .inr k ∧ (exchangeFillingOrderedInputProjection b c x).2 k = y := by
      cases i with
      | inl k =>
        have hTag := hBranch.1 k
        rw [hi] at hTag
        exact (Bool.false_ne_true hTag.symm).elim
      | inr k => exact ⟨k, rfl, by simp [exchangeFillingOrderedInputProjection, exchangeFillingAuxiliaryConfiguration, hi]⟩
    rcases hi : x i with (y | y) <;> rcases hj : x j with (z | z) <;>
      try exact (hBad (by rw [hi, hj]; rfl)).elim
    · obtain ⟨i', hi', hY⟩ := hLeft i y hi
      obtain ⟨j', hj', hZ⟩ := hLeft j z hj
      have hij' : i' ≠ j' := fun he ↦ hij (hi'.trans ((congrArg Sum.inl he).trans hj'.symm))
      have hDist : torusDistance b.side y z ≤ d := by
        by_contra hNot
        apply hBad
        rw [hi, hj]
        simp [exchangeFillingNativeHardCorePair, exchangeFillingRetainedPairWeight, hNot]
      exact (notMem_hardSphereDomain_of_torusDistance_le b hij' (by rwa [hY, hZ]) hL).elim
    · obtain ⟨i', hi', hY⟩ := hRight i y hi
      obtain ⟨j', hj', hZ⟩ := hRight j z hj
      have hij' : i' ≠ j' := fun he ↦ hij (hi'.trans ((congrArg Sum.inr he).trans hj'.symm))
      have hDist : torusDistance c.side y z ≤ d := by
        by_contra hNot
        apply hBad
        rw [hi, hj]
        simp [exchangeFillingNativeHardCorePair, exchangeFillingRetainedPairWeight, hNot]
      exact (notMem_hardSphereDomain_of_torusDistance_le c hij' (by rwa [hY, hZ]) hM).elim
  · rw [exchangeFillingOrderedInputExtend, indicator_of_notMem hBranch]

set_option maxHeartbeats 1300000 in
/-- Both hard cores are preserved by normalized bosonic embedding,
including the forbidden equality at the hard-core radius. -/
theorem exchangeFillingNativeNormalizedSymmetrize_ae_bothHardCores {d : ℝ}
    (U : Lp ℂ 2 productVolume)
    (hU : ∀ᵐ z ∂productVolume, U z = 0 ∨ z.1 ∈ hardSphereDomain b d ∧ z.2 ∈ hardSphereDomain c d) :
    let Ψ := (exchangeFillingNativeNormalizedSymmetrize b c (exchangeFillingOrderedInputIsometry b c U)).val
    ∀ᵐ x ∂inputVolume, ∀ i j : Labels, i ≠ j →
      exchangeFillingNativeHardCorePair d (.inl (x i)) (.inl (x j)) ≠ 0 → Ψ x = 0 := by
  intro Ψ
  let F := exchangeFillingOrderedInputIsometry b c U
  let S := orderedSymmetricSum b c F
  let r : ℂ := ((Real.sqrt (orderedSymmetricNormalization b c))⁻¹ : ℝ)
  have hBase : ∀ᵐ x ∂inputVolume, ∀ i j : Labels, i ≠ j →
      exchangeFillingNativeHardCorePair d (.inl (x i)) (.inl (x j)) ≠ 0 → F x = 0 := by
    filter_upwards [exchangeFillingOrderedInputIsometry_ae b c U EventuallyEq.rfl,
      exchangeFillingOrderedInputExtend_ae_hardCore b c U hU] with x hF hCore
    rw [hF]
    exact hCore
  have hRel : ∀ᵐ x ∂inputVolume, ∀ σ : Equiv.Perm Labels, ∀ i j : Labels, i ≠ j →
      exchangeFillingNativeHardCorePair d (.inl (x i)) (.inl (x j)) ≠ 0 → (waveRelabel σ F) x = 0 := by
    apply ae_all_iff.mpr
    intro σ
    filter_upwards [waveRelabel_ae σ F,
      (measurePreserving_waveRelabel (μ := pointVolume) σ).quasiMeasurePreserving.ae hBase] with x hR hCore
    intro i j hij hBad
    rw [hR]
    exact hCore (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
      (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hBad)
  have hSum : ∀ᵐ x ∂inputVolume, S x = ∑ σ : Equiv.Perm Labels, (waveRelabel σ F) x := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun σ : Equiv.Perm Labels ↦ waveRelabel σ F)] with x hx
    exact hx.trans (Finset.sum_apply _ _ _)
  filter_upwards [hRel, hSum, Lp.coeFn_smul r S] with x hRel hSum hScale
  intro i j hij hBad
  have hΨ : Ψ = r • S := by
    simp only [Ψ, exchangeFillingNativeNormalizedSymmetrize, r, S, F]
  rw [hΨ, hScale, Pi.smul_apply, hSum, Finset.sum_eq_zero (fun σ _ ↦ hRel σ i j hij hBad), smul_zero]

/-- In particular, two hard-sphere Gibbs form states give exactly the
two-input hard-core condition of the actual canonical lower exchange. -/
theorem exchangeFillingNativeNormalizedProduct_ae_bothHardCores
    (a : SideLength) (f : Jet b) (hf : f ∈ formDomain b (.hardSphere a))
    (g : Jet c) (hg : g ∈ formDomain c (.hardSphere a)) :
    let U := cutProductL2 f.1 g.1
    let Ψ := (exchangeFillingNativeNormalizedSymmetrize b c (exchangeFillingOrderedInputIsometry b c U)).val
    ∀ᵐ x ∂inputVolume, ∀ i j : Labels, i ≠ j →
      exchangeFillingNativeHardCorePair a.val (.inl (x i)) (.inl (x j)) ≠ 0 → Ψ x = 0 := by
  intro U Ψ
  apply exchangeFillingNativeNormalizedSymmetrize_ae_bothHardCores
  obtain ⟨ψ, hψ⟩ := formDomain_supported_hardSphere b a f hf
  obtain ⟨χ, hχ⟩ := formDomain_supported_hardSphere c a g hg
  have hZero₁ := (mem_hardSphereSubmodule b a.val ψ.val).1 ψ.property
  have hZero₂ := (mem_hardSphereSubmodule c a.val χ.val).1 χ.property
  filter_upwards [cutProductL2_ae f.1 g.1,
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Configuration b)))
      (ν := (volume : Measure (Configuration c)))).ae hZero₁,
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Configuration b)))
      (ν := (volume : Measure (Configuration c)))).ae hZero₂] with z hU hz₁ hz₂
  by_cases hs₁ : z.1 ∈ hardSphereDomain b a.val
  · by_cases hs₂ : z.2 ∈ hardSphereDomain c a.val
    · exact Or.inr ⟨hs₁, hs₂⟩
    · left
      change cutProductL2 f.1 g.1 z = 0
      rw [hU, ← hχ, hz₂ hs₂, mul_zero]
  · left
    change cutProductL2 f.1 g.1 z = 0
    rw [hU, ← hψ, hz₁ hs₁, zero_mul]

end
end BoseEinstein
