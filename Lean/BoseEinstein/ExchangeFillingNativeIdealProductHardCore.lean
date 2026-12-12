import BoseEinstein.ExchangeFillingNativeProductPositions
import BoseEinstein.ExchangeFillingNativeUpperHardCore

/-! The hard physical Gibbs factor supplies upper-chart support with ideal auxiliaries. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

open private exchangeFillingOrderedInputProjection measurePreserving_exchangeFillingOrderedInputProjection
  from BoseEinstein.ExchangeFillingNativeProductMeasure
open private exchangeFillingPhysicalConfiguration from BoseEinstein.ExchangeFillingNativeProductInput
open private orderedProductL2 from BoseEinstein.ExchangeFillingNativeBosonicProduct
open private waveRelabel measurePreserving_waveRelabel from BoseEinstein.ExchangeFillingCoordinateRotationWave
open private scaledRelabelSum_ae from BoseEinstein.ExchangeFillingNativeSymmetricInputJet
open private exchangeFillingLabelReindex measurePreserving_exchangeFillingLabelReindex
  from BoseEinstein.ExchangeFillingNativeFockProduct
open private notMem_hardSphereDomain_of_torusDistance_le from BoseEinstein.LocalPhysicalPairComparison

variable (b c : Box)

local notation "Labels" => Fin b.particles ⊕ Fin c.particles
local notation "Count" => b.particles + c.particles
local notation "Point" => Torus b.side ⊕ Torus c.side
local notation "pointVolume" => localExchangeSumVolume b.side c.side
local notation "nativeVolume" => Measure.pi fun _ : Labels ↦ pointVolume
local notation "inputVolume" => Measure.pi fun _ : Fin Count ↦ pointVolume
local notation "productVolume" => Measure.prod (volume : Measure (Configuration b)) (volume : Measure (Configuration c))

local instance : IsFiniteMeasure pointVolume := by unfold localExchangeSumVolume; infer_instance

set_option maxHeartbeats 1400000 in
/-- The physical hard-sphere state tensored with any auxiliary state
has the exact forbidden physical pair support of the upper native exchange. -/
theorem exchangeFillingNativeFockTensor_ae_physicalHardCore
    (a : SideLength) (f : Jet b) (hf : f ∈ formDomain b (.hardSphere a))
    (hfB : IsBosonic b f.1) (g : BosonicL2 c) :
    let u := (exchangeFillingNativeFockTensor b c ⟨f.1, (mem_bosonicSubmodule b _).2 hfB⟩ g Count).val
    ∀ᵐ x ∂inputVolume, ∀ i j : Fin Count, i ≠ j →
      exchangeFillingPhysicalHardCorePair a.val (.inl (x i)) (.inl (x j)) ≠ 0 → u x = 0 := by
  intro u
  let f' : BosonicL2 b := ⟨f.1, (mem_bosonicSubmodule b _).2 hfB⟩
  let F := orderedProductL2 b c f' g
  let P := exchangeFillingOrderedInputExtend b c (cutProductL2 f.1 g.val)
  have hFP : F =ᵐ[nativeVolume] P := exchangeFillingOrderedInputIsometry_ae b c _ EventuallyEq.rfl
  obtain ⟨ψ, hψ⟩ := formDomain_supported_hardSphere b a f hf
  have hZ := (mem_hardSphereSubmodule b a.val ψ.val).1 ψ.property
  have hProd : ∀ᵐ z ∂productVolume, z.1 ∉ hardSphereDomain b a.val → cutProductL2 f.1 g.val z = 0 := by
    filter_upwards [cutProductL2_ae f.1 g.val, (Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure (Configuration b))) (ν := (volume : Measure (Configuration c)))).ae hZ] with z hz hZ
    intro hBad
    rw [hz, ← hψ, hZ hBad, zero_mul]
  have hP := (measurePreserving_exchangeFillingOrderedInputProjection b c).quasiMeasurePreserving.ae hProd
  have hOrdered : ∀ᵐ x ∂nativeVolume, ∀ i j : Labels, i ≠ j →
      exchangeFillingPhysicalHardCorePair a.val (.inl (x i)) (.inl (x j)) ≠ 0 → P x = 0 := by
    filter_upwards [(ae_restrict_iff' (measurableSet_exchangeFillingOrderedInputBranch b c)).mp hP] with x hx
    intro i j hij hBad
    by_cases hBr : x ∈ exchangeFillingOrderedInputBranch b c
    · unfold P exchangeFillingOrderedInputExtend
      rw [indicator_of_mem hBr]
      apply hx hBr
      have hPhys (i : Labels) (y : Torus b.side) (hi : x i = .inl y) :
          ∃ k : Fin b.particles, i = .inl k ∧ (exchangeFillingOrderedInputProjection b c x).1 k = y := by
        cases i with
        | inl k => exact ⟨k, rfl, by simp [exchangeFillingOrderedInputProjection, exchangeFillingPhysicalConfiguration, hi]⟩
        | inr k =>
          have hTag := hBr.2 k
          rw [hi] at hTag
          exact (Bool.false_ne_true hTag).elim
      rcases hi : x i with (y | y) <;> rcases hj : x j with (z | z) <;>
        try exact (hBad (by rw [hi, hj]; rfl)).elim
      obtain ⟨i', hi', hY⟩ := hPhys i y hi
      obtain ⟨j', hj', hZ⟩ := hPhys j z hj
      have hij' : i' ≠ j' := fun he ↦ hij (hi'.trans ((congrArg Sum.inl he).trans hj'.symm))
      have hDist : torusDistance b.side y z ≤ a.val := by
        by_contra hNot
        apply hBad
        rw [hi, hj]
        simp [exchangeFillingPhysicalHardCorePair, exchangeFillingRetainedPairWeight, hNot]
      exact notMem_hardSphereDomain_of_torusDistance_le b hij' (by rwa [hY, hZ])
    · exact indicator_of_notMem hBr _
  let V := (exchangeFillingNativeBosonicTensor b c f' g).val
  have hRep : V =ᵐ[nativeVolume] exchangeFillingPointwiseOrderedSymmetrize b c P :=
    scaledRelabelSum_ae b c (fun _ ↦ F) (fun _ ↦ P) fun _ ↦ hFP
  have hRel : ∀ᵐ x ∂nativeVolume, ∀ σ : Equiv.Perm Labels, ∀ i j : Labels, i ≠ j →
      exchangeFillingPhysicalHardCorePair a.val (.inl (x i)) (.inl (x j)) ≠ 0 → P (x ∘ σ) = 0 := by
    apply ae_all_iff.mpr
    intro σ
    filter_upwards [(measurePreserving_waveRelabel (μ := pointVolume) σ).quasiMeasurePreserving.ae hOrdered] with x hx
    intro i j hij hBad
    exact hx (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
      (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hBad)
  have hV : ∀ᵐ x ∂nativeVolume, ∀ i j : Labels, i ≠ j →
      exchangeFillingPhysicalHardCorePair a.val (.inl (x i)) (.inl (x j)) ≠ 0 → V x = 0 := by
    filter_upwards [hRep, hRel] with x hRx hPx
    intro i j hij hBad
    rw [hRx, exchangeFillingPointwiseOrderedSymmetrize, Finset.sum_eq_zero (fun σ _ ↦ hPx σ i j hij hBad), mul_zero]
  let e : Labels ≃ Fin Count := finSumFinEquiv
  have hE := measurePreserving_exchangeFillingLabelReindex b.side c.side e
  have hRe := Lp.coeFn_compMeasurePreserving V hE
  have heq : u = (exchangeFillingLabelReindex b.side c.side e) V := by
    unfold u exchangeFillingNativeFockTensor
    rw [lp.single_apply_self]
    rfl
  filter_upwards [hRe, hE.quasiMeasurePreserving.ae hV] with x he hx
  intro i j hij hBad
  rw [heq]
  change exchangeFillingLabelReindex b.side c.side e V x = V (x ∘ e) at he
  rw [he]
  exact hx (e.symm i) (e.symm j) (e.symm.injective.ne hij)
    (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hBad)

end
end BoseEinstein
