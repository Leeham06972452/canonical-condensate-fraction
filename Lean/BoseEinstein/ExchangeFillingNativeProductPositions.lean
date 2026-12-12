import BoseEinstein.ExchangeFillingNativeProductGraph
import BoseEinstein.ExchangeFillingNativeProductBothHardCore

/-! Position representatives of the actual native Fock tensor. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

open private exchangeFillingPhysicalConfiguration exchangeFillingAuxiliaryConfiguration
  from BoseEinstein.ExchangeFillingNativeProductInput
open private orderedProductL2 orderedProductL2_ae from BoseEinstein.ExchangeFillingNativeBosonicProduct
open private exchangeFillingLabelReindex measurePreserving_exchangeFillingLabelReindex
  from BoseEinstein.ExchangeFillingNativeFockProduct
open private scaledRelabelSum_ae from BoseEinstein.ExchangeFillingNativeSymmetricInputJet

variable (b c : Box)

local notation "Labels" => Fin b.particles ⊕ Fin c.particles
local notation "Count" => b.particles + c.particles
local notation "Point" => Torus b.side ⊕ Torus c.side
local notation "inputVolume" => Measure.pi fun _ : Fin Count ↦ localExchangeSumVolume b.side c.side

private theorem measurable_exchangeFillingNativeProductSmoothValue (f : Configuration b → ℂ)
    (g : Configuration c → ℂ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (exchangeFillingNativeProductSmoothValue b c f g) := by
  classical
  let e : Labels ≃ Fin Count := finSumFinEquiv
  have hL : Measurable (exchangeFillingPhysicalConfiguration b c) := Measurable.of_eval fun i ↦
    (measurable_id.sumElim measurable_const).comp (measurable_pi_apply (.inl i : Labels))
  have hM : Measurable (exchangeFillingAuxiliaryConfiguration b c) := Measurable.of_eval fun i ↦
    (measurable_const.sumElim measurable_id).comp (measurable_pi_apply (.inr i : Labels))
  have hFG : Measurable (exchangeFillingNativeProductValue b c f g) :=
    Measurable.ite (measurableSet_exchangeFillingOrderedInputBranch b c)
      ((hf.comp hL).mul (hg.comp hM)) measurable_const
  unfold exchangeFillingNativeProductSmoothValue exchangeFillingPointwiseOrderedSymmetrize
  apply measurable_const.mul
  apply Finset.measurable_sum _
  intro σ _
  have hE : Measurable (fun x : Fin Count → Point ↦ fun i : Labels ↦ x (e (σ i))) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (e (σ i))
  exact hFG.comp hE

set_option maxHeartbeats 1200000 in
/-- The actual native product Fock tensor has a measurable fixed-physical-
number representative on its total-number sector. -/
theorem exists_exchangeFillingNativeFockTensor_positionRepresentative (f : BosonicL2 b) (g : BosonicL2 c) :
    let u := (exchangeFillingNativeFockTensor b c f g Count).val
    ∃ U : (Fin Count → Point) → ℂ, Measurable U ∧ u =ᵐ[inputVolume] U ∧
      ∀ x, localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ x) ≠ b.particles → U x = 0 := by
  intro u
  let e : Labels ≃ Fin Count := finSumFinEquiv
  let F := orderedProductL2 b c f g
  let T := exchangeFillingNativeProductValue b c f.val g.val
  let U := exchangeFillingNativeProductSmoothValue b c f.val g.val
  have hU := measurable_exchangeFillingNativeProductSmoothValue b c f.val g.val
    (Lp.stronglyMeasurable f.val).measurable (Lp.stronglyMeasurable g.val).measurable
  refine ⟨U, hU, ?_, exchangeFillingNativeProductSmoothValue_fixedPhysicalNumber b c f.val g.val⟩
  have hBos : (exchangeFillingNativeBosonicTensor b c f g).val =ᵐ[_]
      exchangeFillingPointwiseOrderedSymmetrize b c T :=
    scaledRelabelSum_ae b c (fun _ ↦ F) (fun _ ↦ T) (fun _ ↦ orderedProductL2_ae b c f g)
  have hE := measurePreserving_exchangeFillingLabelReindex b.side c.side e
  have hRe := Lp.coeFn_compMeasurePreserving (exchangeFillingNativeBosonicTensor b c f g).val hE
  have heq : u = (exchangeFillingLabelReindex b.side c.side e) (exchangeFillingNativeBosonicTensor b c f g).val := by
    unfold u exchangeFillingNativeFockTensor
    rw [lp.single_apply_self]
    rfl
  rw [heq]
  exact hRe.trans (hE.quasiMeasurePreserving.ae hBos)

set_option maxHeartbeats 1200000 in
/-- The original hard-core exclusion holds for both species in the
actual total-number Fock tensor sector. -/
theorem exchangeFillingNativeFockTensor_ae_bothHardCores
    (a : SideLength) (f : Jet b) (hf : f ∈ formDomain b (.hardSphere a))
    (g : Jet c) (hg : g ∈ formDomain c (.hardSphere a)) (hfB : IsBosonic b f.1) (hgB : IsBosonic c g.1) :
    let u := (exchangeFillingNativeFockTensor b c ⟨f.1, (mem_bosonicSubmodule b _).2 hfB⟩
      ⟨g.1, (mem_bosonicSubmodule c _).2 hgB⟩ Count).val
    ∀ᵐ x ∂inputVolume, ∀ i j : Fin Count, i ≠ j →
      exchangeFillingNativeHardCorePair a.val (.inl (x i)) (.inl (x j)) ≠ 0 → u x = 0 := by
  intro u
  let e : Labels ≃ Fin Count := finSumFinEquiv
  let f' : BosonicL2 b := ⟨f.1, (mem_bosonicSubmodule b _).2 hfB⟩
  let g' : BosonicL2 c := ⟨g.1, (mem_bosonicSubmodule c _).2 hgB⟩
  let V := (exchangeFillingNativeBosonicTensor b c f' g').val
  have hE := measurePreserving_exchangeFillingLabelReindex b.side c.side e
  have hRe := Lp.coeFn_compMeasurePreserving V hE
  have hCore := exchangeFillingNativeNormalizedProduct_ae_bothHardCores b c a f hf g hg
  have heq : u = (exchangeFillingLabelReindex b.side c.side e) V := by
    unfold u exchangeFillingNativeFockTensor
    rw [lp.single_apply_self]
    rfl
  filter_upwards [hRe, hE.quasiMeasurePreserving.ae hCore] with x he hx
  intro i j hij hBad
  rw [heq]
  change exchangeFillingLabelReindex b.side c.side e V x = V (x ∘ e) at he
  rw [he]
  exact hx (e.symm i) (e.symm j) (e.symm.injective.ne hij)
    (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hBad)

end
end BoseEinstein
