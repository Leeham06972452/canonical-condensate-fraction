import BoseEinstein.ExchangeFillingManyChartAuxiliaryProbe
import BoseEinstein.ExchangeFillingManyChartPhysicalOutput

/-! Passage from native tagged spectator coordinates to actual torus Fock probes. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators InnerProductSpace

noncomputable section

private theorem pull_cutProductL2_spectator {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ξ : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ξ]
    (e : Y ≃ᵐ Z) (he : MeasurePreserving e ν ξ) (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ξ) :
    Lp.compMeasurePreservingₗᵢ ℂ (MeasurableEquiv.refl X |>.prodCongr e)
      ((MeasurePreserving.id μ).prod he) (cutProductL2 u v) =
        cutProductL2 u (Lp.compMeasurePreservingₗᵢ ℂ e he v) := by
  let E := (MeasurableEquiv.refl X).prodCongr e
  let hE := (MeasurePreserving.id μ).prod he
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (cutProductL2 u v) hE,
    hE.quasiMeasurePreserving.ae (cutProductL2_ae u v), cutProductL2_ae u (Lp.compMeasurePreservingₗᵢ ℂ e he v),
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_compMeasurePreserving v he)] with p h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans (h₃.trans (congrArg (u p.1 * ·) h₄)).symm)

private theorem pull_spectator_partialInnerProduct {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ξ : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ξ]
    (e : Y ≃ᵐ Z) (he : MeasurePreserving e ν ξ) (u : Lp ℂ 2 μ) (f : Lp ℂ 2 (μ.prod ξ)) :
    ‖partialInnerProductL u (Lp.compMeasurePreservingₗᵢ ℂ ((MeasurableEquiv.refl X).prodCongr e)
      ((MeasurePreserving.id μ).prod he) f)‖ = ‖partialInnerProductL u f‖ := by
  let E := (MeasurableEquiv.refl X).prodCongr e
  let hE := (MeasurePreserving.id μ).prod he
  let ToY : Lp ℂ 2 ξ →ₗᵢ[ℂ] Lp ℂ 2 ν := Lp.compMeasurePreservingₗᵢ ℂ e he
  let ToZ : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ξ := Lp.compMeasurePreservingₗᵢ ℂ e.symm (he.symm e)
  let ToProdY : Lp ℂ 2 (μ.prod ξ) →ₗᵢ[ℂ] Lp ℂ 2 (μ.prod ν) := Lp.compMeasurePreservingₗᵢ ℂ E hE
  have hEq : partialInnerProductL u (ToProdY f) = ToY (partialInnerProductL u f) := by
    apply ext_inner_left ℂ
    intro v
    have hYZ : ToY (ToZ v) = v := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving (ToZ v) he,
        he.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving v (he.symm e))] with y h₁ h₂
      exact h₁.trans (h₂.trans (congrArg v (e.symm_apply_apply y)))
    rw [← cutProductL2_partialInnerProductL]
    calc
      _ = ⟪ToProdY (cutProductL2 u (ToZ v)), ToProdY f⟫_ℂ := by
        rw [pull_cutProductL2_spectator e he u (ToZ v), hYZ]
      _ = ⟪ToZ v, partialInnerProductL u f⟫_ℂ := by
        rw [LinearIsometry.inner_map_map, cutProductL2_partialInnerProductL]
      _ = ⟪v, ToY (partialInnerProductL u f)⟫_ℂ := by
        rw [← LinearIsometry.inner_map_map ToY, hYZ]
  rw [hEq, LinearIsometry.norm_map]

variable {C : Type} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)
local notation "η" => fun s : S ↦ (volume : Measure (Torus (outputSpeciesSide L M s)))

private def auxiliarySpectatorEquiv (k : S → ℕ) (s : S) :
    ExchangeSectorSpectators (X := outputTorus L M) k s ≃ᵐ
      ExchangeSectorSpectators (X := fun s ↦ Torus (outputSpeciesSide L M s)) k s :=
  MeasurableEquiv.piCongrRight (fun t ↦ MeasurableEquiv.piCongrRight (fun _ : Fin (k t.val) ↦ outputSpeciesTorusEquiv t.val))

private theorem measurePreserving_auxiliarySpectatorEquiv (k : S → ℕ) (s : S) :
    MeasurePreserving (auxiliarySpectatorEquiv (L := L) (M := M) k s)
      (exchangeSectorSpectatorMeasure μ k s) (exchangeSectorSpectatorMeasure η k s) := by
  let : DecidableEq S := Classical.decEq S
  exact measurePreserving_pi _ _ (fun t ↦ measurePreserving_pi _ _ (fun _ ↦ measurePreserving_outputSpeciesTorusEquiv t.val))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The actual retained-arm probe is invariant under changing the tagged
spectator coordinates to their physical torus representation. -/
theorem auxiliaryArmRankOneProbe_eq_physicalOutputSectorWave (c : C) (d : Bool) (k : S → ℕ)
    (W : ExchangeSectorL2 μ k) (u : ConfigurationL2 ⟨k (some (c, d)), M⟩) :
    auxiliaryArmRankOneProbe c d k (k (some (c, d))) rfl W u =
      ‖partialInnerProductL u (exchangeSectorArmWave η k (some (c, d)) (physicalOutputSectorWave k W))‖ ^ 2 := by
  let s : S := some (c, d)
  let X := Configuration ⟨k s, M⟩
  let e := auxiliarySpectatorEquiv (L := L) (M := M) k s
  let E := (MeasurableEquiv.refl X).prodCongr e
  let he := measurePreserving_auxiliarySpectatorEquiv (L := L) (M := M) k s
  let hE := (MeasurePreserving.id (volume : Measure X)).prod he
  let e₀ := exchangeSectorArmSplit (X := outputTorus L M) k s
  let e₁ := exchangeSectorArmSplit (X := fun s ↦ Torus (outputSpeciesSide L M s)) k s
  let T := physicalOutputSectorEquiv (L := L) (M := M) k
  let h₁ := (measurePreserving_exchangeSectorArmSplit η k s).symm e₁
  let hT := measurePreserving_physicalOutputSectorEquiv (L := L) (M := M) k
  let f := exchangeSectorArmWave η k s (physicalOutputSectorWave k W)
  have hForward (x : ExchangeSectorPositions (outputTorus L M) k) : e₁ (T x) = E (e₀ x) := rfl
  have hInverse (z : X × ExchangeSectorSpectators (X := outputTorus L M) k s) : T.symm (e₁.symm (E z)) = e₀.symm z := by
    apply (T.trans e₁).injective
    change e₁ (T (T.symm (e₁.symm (E z)))) = e₁ (T (e₀.symm z))
    rw [T.apply_symm_apply, e₁.apply_symm_apply, hForward, e₀.apply_symm_apply]
  have hWave : auxiliaryArmWave c d k (k s) rfl W = Lp.compMeasurePreservingₗᵢ ℂ E hE f := by
    apply Lp.ext
    have hOut := (Lp.coeFn_compMeasurePreserving W (hT.symm T))
    filter_upwards [exchangeSectorArmWave_ae μ k s W, Lp.coeFn_compMeasurePreserving f hE,
      hE.quasiMeasurePreserving.ae (exchangeSectorArmWave_ae η k s (physicalOutputSectorWave k W)),
      hE.quasiMeasurePreserving.ae (h₁.quasiMeasurePreserving.ae hOut)] with z h₀ hz hf hPhys
    exact h₀.trans ((congrArg W (hInverse z).symm).trans (hPhys.symm.trans (hf.symm.trans hz.symm)))
  unfold auxiliaryArmRankOneProbe
  rw [hWave, pull_spectator_partialInnerProduct e he u f]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
