import BoseEinstein.OpenArmSubperiodEndpointPrior
import BoseEinstein.OpenArmSubperiodOpenRootLaw

/-! # The split open root in independent pinned arm coordinates -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The midpoint and the common bath configuration of a split-root sample. -/
abbrev SubperiodOpenRootEndpointData (b : Box) (root : Fin b.particles) :=
  Configuration b × BathConfiguration b root

/-- Restore one of the two separately fixed root positions on its own branch. -/
def subperiodOpenRootPins (b : Box) (root : Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    (x : Torus b.side) (z : SubperiodOpenRootEndpointData b root) : LabelledEndpoints b :=
  (z.1, relabelConfiguration b σ ((splitRootConfiguration b root).symm (x, z.2)))

theorem measurable_subperiodOpenRootPins (b : Box) (root : Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (x : Torus b.side) :
    Measurable (subperiodOpenRootPins b root σ x) :=
  measurable_fst.prodMk ((relabelConfiguration b σ).measurable.comp
    ((splitRootConfiguration b root).symm.measurable.comp (measurable_const.prodMk measurable_snd)))

/-- Read the exterior path from the chosen side of the open-root record. -/
def subperiodOpenRootExterior (b : Box) (root : Fin b.particles)
    (z : SubperiodEndpointRecord b (SubperiodOpenRootEndpointData b root)) (d : Fin 2) :
    ConfigurationPath b.particles b.side := (subperiodHalfAt z.2 d).2

theorem measurable_subperiodOpenRootExterior (b : Box) (root : Fin b.particles) :
    Measurable (subperiodOpenRootExterior b root) :=
  Measurable.of_eval fun d ↦ (measurable_subperiodHalfAt d).snd.comp measurable_snd

/-- The open-root labelled canonical mass on the full record and independent
singleton arm array, with the physical heat and interaction weights. -/
def subperiodOpenRootPinnedArrayMeasure (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
    (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles))
    (assign : Fin 2 → Equiv.Perm (Fin b.particles)) (x y : Torus b.side) :
    Measure (SubperiodEndpointRecord b (SubperiodOpenRootEndpointData b root) ×
      ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side)) :=
  let e₁ := subperiodOpenRootPins b root τ x
  let e₂ := subperiodOpenRootPins b root σ y
  let he₁ := measurable_subperiodOpenRootPins b root τ x
  let he₂ := measurable_subperiodOpenRootPins b root σ y
  let ν := (volume : Measure (Configuration b)).prod (volume : Measure (BathConfiguration b root))
  (subperiodEndpointRecordLaw b e₁ e₂ he₁ he₂ ν l ⊗ₘ
    subperiodEndpointArmArrayKernel b e₁ e₂ he₁ he₂ hr assign).withDensity
      (fun p ↦ subperiodEndpointHeat b e₁ e₂ l r p.1 *
        OpenArmFreezeContext.subperiodFreezeWeight assign (fun _ _ a ↦ a) (subperiodOpenRootExterior b root) v l r p)

private theorem lintegral_subperiodTwoHalfWeight_eq_singleton (b : Box) (v : Interaction) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (e₁ e₂ : LabelledEndpoints b) (assign : Fin 2 → Equiv.Perm (Fin b.particles)) :
    (∫⁻ q, subperiodTwoHalfWeight b v l r q
        ∂subperiodTwoHalfRecordLaw b l r e₁ e₂ ⊗ₘ subperiodTwoHalfArmKernel b r e₁ e₂) =
      ∫⁻ q, OpenArmFreezeContext.subperiodFreezeWeight assign (fun _ _ a ↦ a)
          (fun z d ↦ (subperiodHalfAt z d).2) v l r q
        ∂subperiodTwoHalfRecordLaw b l r e₁ e₂ ⊗ₘ subperiodPinnedArmArrayKernel b hr e₁ e₂ assign := by
  let μ := subperiodTwoHalfRecordLaw b l r e₁ e₂
  let η := subperiodTwoHalfArmKernel b r e₁ e₂
  let κ := subperiodPinnedArmArrayKernel b hr e₁ e₂ assign
  let A := subperiodPinnedArmArray b assign
  let exterior (z : SubperiodTwoHalfRecord b) (d : Fin 2) := (subperiodHalfAt z d).2
  let W := OpenArmFreezeContext.subperiodFreezeWeight assign (fun _ _ a ↦ a) exterior v l r
  have hμ₁ : IsFiniteMeasure (subperiodHalfRecordLaw b l e₁) := subperiodHalfRecordLaw_isFinite b hl e₁
  have hμ₂ : IsFiniteMeasure (subperiodHalfRecordLaw b l e₂) := subperiodHalfRecordLaw_isFinite b hl e₂
  have hμ : SFinite μ := by unfold μ subperiodTwoHalfRecordLaw; exact Measure.prod.instSFinite
  have hη₁ := subperiodHalfArmKernel_isMarkov b hr e₁
  have hη₂ := subperiodHalfArmKernel_isMarkov b hr e₂
  have hη : IsMarkovKernel η := by unfold η subperiodTwoHalfArmKernel; infer_instance
  have hExterior : Measurable exterior := Measurable.of_eval fun d ↦ (measurable_subperiodHalfAt d).snd
  have hW : Measurable W := OpenArmFreezeContext.measurable_subperiodFreezeWeight assign (fun _ _ a ↦ a)
    exterior v l r (fun _ ↦ measurable_snd) hExterior
  have hA := measurable_subperiodPinnedArmArray b assign
  have hMap : (μ ⊗ₘ η).map (Prod.map id A) = μ ⊗ₘ κ := by
    rw [← Measure.compProd_map hA, map_subperiodTwoHalfArmKernel_pinnedArmArray b hr]
  change _ = ∫⁻ q, W q ∂μ ⊗ₘ κ
  rw [← hMap, lintegral_map hW (measurable_id.prodMap hA)]
  exact lintegral_congr (subperiodTwoHalfWeight_eq_subperiodFreezeWeight b v l r assign)

/-- The split-root canonical scalar is the total mass of the exact subperiod
freezing prior, with distinct terminal pins for the two roots. -/
theorem openRootDensityTwoCuts_eq_subperiodPinnedArrayMass (b : Box) (v : Interaction) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (root : Fin b.particles) (τ σ : Equiv.Perm (Fin b.particles))
    (assign : Fin 2 → Equiv.Perm (Fin b.particles)) (x y : Torus b.side) :
    openRootDensityTwoCuts b v (l + r) root τ σ x y =
      subperiodOpenRootPinnedArrayMeasure b v l hr root τ σ assign x y univ := by
  let Y := SubperiodOpenRootEndpointData b root
  let Z := SubperiodEndpointRecord b Y
  let A := (Fin b.particles × Fin 2) → ConfigurationPath 1 b.side
  let e₁ := subperiodOpenRootPins b root τ x
  let e₂ := subperiodOpenRootPins b root σ y
  let he₁ := measurable_subperiodOpenRootPins b root τ x
  let he₂ := measurable_subperiodOpenRootPins b root σ y
  let ν := (volume : Measure (Configuration b)).prod (volume : Measure (BathConfiguration b root))
  let K := subperiodEndpointRecordKernel b e₁ e₂ he₁ he₂ l
  let η := subperiodEndpointArmArrayKernel b e₁ e₂ he₁ he₂ hr assign
  let H := subperiodEndpointHeat b e₁ e₂ l r
  let W := OpenArmFreezeContext.subperiodFreezeWeight assign (fun _ _ a ↦ a) (subperiodOpenRootExterior b root) v l r
  let F (a : Y) := ∫⁻ q : SubperiodTwoHalfRecord b × A, W ((a, q.1), q.2)
    ∂subperiodTwoHalfRecordLaw b l r (e₁ a) (e₂ a) ⊗ₘ subperiodPinnedArmArrayKernel b hr (e₁ a) (e₂ a) assign
  have hW : Measurable W := OpenArmFreezeContext.measurable_subperiodFreezeWeight assign (fun _ _ a ↦ a)
    (subperiodOpenRootExterior b root) v l r (fun _ ↦ measurable_snd) (measurable_subperiodOpenRootExterior b root)
  have hH : Measurable H := measurable_subperiodEndpointHeat b e₁ e₂ he₁ he₂ l r
  have hη : IsMarkovKernel η := subperiodEndpointArmArrayKernel_isMarkov b e₁ e₂ he₁ he₂ hr assign
  have hK : IsFiniteKernel K := subperiodEndpointRecordKernel_isFinite b e₁ e₂ he₁ he₂ hl
  have hMass : subperiodOpenRootPinnedArrayMeasure b v l hr root τ σ assign x y univ = ∫⁻ a, F a ∂ν := by
    have h := lintegral_subperiodEndpointPinnedPrior b e₁ e₂ he₁ he₂ ν hl hr assign hW
      (measurable_const : Measurable (fun _ : Z × A ↦ (1 : ℝ≥0∞)))
    change ((subperiodEndpointRecordLaw b e₁ e₂ he₁ he₂ ν l ⊗ₘ η).withDensity (fun p ↦ H p.1 * W p)) univ = _
    simpa only [lintegral_const, one_mul, mul_one, F, H, η] using h
  let G (z : Z) := H z * ∫⁻ a, W (z, a) ∂η z
  have hG : Measurable G := hH.mul (hW.lintegral_kernel_prod_right' (κ := η))
  have hEqual (a : Y) : F a = ∫⁻ z, G (a, z) ∂K a := by
    let μ := K a
    let κ := subperiodPinnedArmArrayKernel b hr (e₁ a) (e₂ a) assign
    let Wₐ (q : SubperiodTwoHalfRecord b × A) := W ((a, q.1), q.2)
    have hκ : IsMarkovKernel κ := subperiodPinnedArmArrayKernel_isMarkov b hr (e₁ a) (e₂ a) assign
    have hμ : IsFiniteMeasure μ := hK.isFiniteMeasure a
    have hWₐ : Measurable Wₐ := hW.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hHa : Measurable (fun z : SubperiodTwoHalfRecord b ↦ H (a, z)) := hH.comp measurable_prodMk_left
    have hHeat : subperiodTwoHalfRecordLaw b l r (e₁ a) (e₂ a) = μ.withDensity (fun z ↦ H (a, z)) :=
      subperiodTwoHalfRecordLaw_eq_withDensity_endpoint b e₁ e₂ he₁ he₂ hl r a
    change (∫⁻ q, Wₐ q ∂subperiodTwoHalfRecordLaw b l r (e₁ a) (e₂ a) ⊗ₘ κ) = ∫⁻ z, G (a, z) ∂μ
    rw [hHeat, Measure.lintegral_compProd hWₐ,
      lintegral_withDensity_eq_lintegral_mul _ hHa (hWₐ.lintegral_kernel_prod_right' (κ := κ))]
    apply lintegral_congr
    intro z
    change H (a, z) * (∫⁻ t, W ((a, z), t) ∂κ z) = H (a, z) * (∫⁻ t, W ((a, z), t) ∂η (a, z))
    rw [subperiodEndpointArmArrayKernel_apply b e₁ e₂ he₁ he₂ hr assign a z]
  have hF : Measurable F := by
    have hG' : Measurable (fun a : Y ↦ ∫⁻ z, G (a, z) ∂K a) := hG.lintegral_kernel_prod_right'
    rw [show F = _ from funext hEqual]
    exact hG'
  rw [openRootDensityTwoCuts_eq_subperiodTwoHalfMass b v hl hr root τ σ x y, hMass]
  change _ = ∫⁻ a, F a ∂(volume : Measure (Configuration b)).prod (volume : Measure (BathConfiguration b root))
  rw [lintegral_prod F hF.aemeasurable]
  apply lintegral_congr
  intro Z₀
  apply lintegral_congr
  intro U
  exact lintegral_subperiodTwoHalfWeight_eq_singleton b v hl hr (e₁ (Z₀, U)) (e₂ (Z₀, U)) assign

end
end BoseEinstein
