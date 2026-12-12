import BoseEinstein.ExchangeFillingNativeInputNormalization

/-! Normalized physical–auxiliary product waves in the native bosonic Hilbert space. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace
noncomputable section

open private waveRelabel waveRelabel_ae measurePreserving_waveRelabel
  from BoseEinstein.ExchangeFillingCoordinateRotationWave
open private exchangeFillingPhysicalConfiguration exchangeFillingAuxiliaryConfiguration
  from BoseEinstein.ExchangeFillingNativeProductInput
open private exchangeFillingOrderedInputProjection measurePreserving_exchangeFillingOrderedInputProjection
  from BoseEinstein.ExchangeFillingNativeProductMeasure

variable (b c : Box)

local notation "Labels" => Fin b.particles ⊕ Fin c.particles
local notation "Point" => Torus b.side ⊕ Torus c.side
local notation "pointVolume" => localExchangeSumVolume b.side c.side
local notation "nativeVolume" => Measure.pi fun _ : Labels ↦ pointVolume
local notation "productVolume" => Measure.prod (volume : Measure (Configuration b)) (volume : Measure (Configuration c))
local notation "Branch" => exchangeFillingOrderedInputBranch b c

local instance : IsFiniteMeasure pointVolume := by unfold localExchangeSumVolume; infer_instance

private theorem exists_split_orderedStabilizingPermutation (σ : Equiv.Perm Labels)
    (hσ : exchangeFillingOrderedInputTag b c ∘ σ = exchangeFillingOrderedInputTag b c) :
    ∃ (σL : Equiv.Perm (Fin b.particles)) (σR : Equiv.Perm (Fin c.particles)),
      (∀ i, σ (.inl i) = .inl (σL i)) ∧ ∀ j, σ (.inr j) = .inr (σR j) := by
  have hL (i : Fin b.particles) : ∃ j, σ (.inl i) = .inl j := by
    have h := congrFun hσ (Sum.inl i)
    cases hi : σ (.inl i) with
    | inl j => exact ⟨j, rfl⟩
    | inr j => simp [Function.comp_apply, hi, exchangeFillingOrderedInputTag] at h
  have hR (j : Fin c.particles) : ∃ i, σ (.inr j) = .inr i := by
    have h := congrFun hσ (Sum.inr j)
    cases hj : σ (.inr j) with
    | inl i => simp [Function.comp_apply, hj, exchangeFillingOrderedInputTag] at h
    | inr i => exact ⟨i, rfl⟩
  choose f hf using hL
  choose g hg using hR
  have hFI : Function.Injective f := by
    intro i j hij
    exact Sum.inl_injective (σ.injective ((hf i).trans ((congrArg Sum.inl hij).trans (hf j).symm)))
  have hGI : Function.Injective g := by
    intro i j hij
    exact Sum.inr_injective (σ.injective ((hg i).trans ((congrArg Sum.inr hij).trans (hg j).symm)))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hFI),
    Equiv.ofBijective g (Finite.injective_iff_bijective.mp hGI), hf, hg⟩

private def orderedProductL2 (f : BosonicL2 b) (g : BosonicL2 c) : Lp ℂ 2 nativeVolume :=
  exchangeFillingOrderedInputIsometry b c (cutProductL2 f.val g.val)

private theorem orderedProductL2_ae (f : BosonicL2 b) (g : BosonicL2 c) :
    orderedProductL2 b c f g =ᵐ[nativeVolume] exchangeFillingNativeProductValue b c f.val g.val := by
  refine (exchangeFillingOrderedInputIsometry_ae b c _ (cutProductL2_ae f.val g.val)).trans ?_
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ Branch <;>
    simp [exchangeFillingOrderedInputExtend, exchangeFillingOrderedInputProjection,
      exchangeFillingNativeProductValue, hx]

private theorem orderedProductL2_support (f : BosonicL2 b) (g : BosonicL2 c) :
    ∀ᵐ x ∂nativeVolume, x ∉ Branch → orderedProductL2 b c f g x = 0 := by
  filter_upwards [orderedProductL2_ae b c f g] with x hx hOff
  rw [hx]
  simp [exchangeFillingNativeProductValue, hOff]

set_option maxHeartbeats 1400000 in
private theorem waveRelabel_orderedProductL2 (f : BosonicL2 b) (g : BosonicL2 c) (σ : Equiv.Perm Labels)
    (hσ : exchangeFillingOrderedInputTag b c ∘ σ = exchangeFillingOrderedInputTag b c) :
    waveRelabel σ (orderedProductL2 b c f g) = orderedProductL2 b c f g := by
  obtain ⟨σL, σR, hL, hR⟩ := exists_split_orderedStabilizingPermutation b c σ hσ
  have hFb := (mem_bosonicSubmodule b f.val).1 f.property σL
  have hGb := (mem_bosonicSubmodule c g.val).1 g.property σR
  have hProd : ∀ᵐ z ∂productVolume,
      f.val (z.1 ∘ σL) * g.val (z.2 ∘ σR) = f.val z.1 * g.val z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hFb, Measure.quasiMeasurePreserving_snd.ae hGb]
      with z hz₁ hz₂
    exact congrArg₂ (· * ·) hz₁ hz₂
  have hPull := (measurePreserving_exchangeFillingOrderedInputProjection b c).quasiMeasurePreserving.ae hProd
  have hAE := (ae_restrict_iff' (measurableSet_exchangeFillingOrderedInputBranch b c)).1 hPull
  have hVol := (measurePreserving_waveRelabel (μ := pointVolume) σ).quasiMeasurePreserving
  have hWave := orderedProductL2_ae b c f g
  have hBranch (x : Labels → Point) : x ∘ σ ∈ Branch ↔ x ∈ Branch := by
    rw [mem_exchangeFillingOrderedInputBranch_iff, mem_exchangeFillingOrderedInputBranch_iff]
    constructor
    · intro h
      have hJoin : exchangeFillingInputPhysicalTag ∘ x ∘ σ = exchangeFillingOrderedInputTag b c ∘ σ :=
        h.trans hσ.symm
      funext i
      obtain ⟨j, rfl⟩ := σ.surjective i
      exact congrFun hJoin j
    · intro h
      exact (congrArg (· ∘ σ) h).trans hσ
  have hPhysical (x : Labels → Point) : exchangeFillingPhysicalConfiguration b c (x ∘ σ) =
      exchangeFillingPhysicalConfiguration b c x ∘ σL := by
    funext i
    simp only [exchangeFillingPhysicalConfiguration, Function.comp_apply, hL]
  have hAuxiliary (x : Labels → Point) : exchangeFillingAuxiliaryConfiguration b c (x ∘ σ) =
      exchangeFillingAuxiliaryConfiguration b c x ∘ σR := by
    funext j
    simp only [exchangeFillingAuxiliaryConfiguration, Function.comp_apply, hR]
  apply Lp.ext
  filter_upwards [waveRelabel_ae σ (orderedProductL2 b c f g), hVol.ae hWave, hWave, hAE]
    with x hRot hPerm hOrig hProdX
  rw [hRot, hPerm, hOrig]
  by_cases hx : x ∈ Branch
  · simp only [exchangeFillingNativeProductValue, ite_eq_left hx, ite_eq_left ((hBranch x).2 hx),
      hPhysical, hAuxiliary]
    exact hProdX hx
  · simp only [exchangeFillingNativeProductValue, ite_eq_right hx, ite_eq_right (fun h ↦ hx ((hBranch x).1 h))]

local notation "Bosonic" => exchangeFillingNativeBosonicInput (ι := Labels) b.side c.side

/-- The normalized native tensor of two actual bosonic sector vectors. -/
def exchangeFillingNativeBosonicTensor (f : BosonicL2 b) (g : BosonicL2 c) : Bosonic :=
  exchangeFillingNativeNormalizedSymmetrize b c (orderedProductL2 b c f g)

/-- The native bosonic tensor has exactly the tensor-product inner product. -/
theorem inner_exchangeFillingNativeBosonicTensor (f f' : BosonicL2 b) (g g' : BosonicL2 c) :
    ⟪(exchangeFillingNativeBosonicTensor b c f g).val, (exchangeFillingNativeBosonicTensor b c f' g').val⟫_ℂ =
      ⟪f, f'⟫_ℂ * ⟪g, g'⟫_ℂ := by
  unfold exchangeFillingNativeBosonicTensor
  rw [inner_exchangeFillingNativeNormalizedSymmetrize b c
    (orderedProductL2_support b c f g) (orderedProductL2_support b c f' g') (waveRelabel_orderedProductL2 b c f' g')]
  unfold orderedProductL2
  rw [LinearIsometry.inner_map_map, inner_cutProductL2]
  rfl

end
end BoseEinstein
