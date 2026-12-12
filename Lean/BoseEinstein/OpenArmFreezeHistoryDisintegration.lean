import BoseEinstein.OpenArmFreezeExposePaths
import BoseEinstein.OpenArmFreezeRecordedKernel

/-! # Disintegration over random frozen records and endpoints -/

namespace BoseEinstein.OpenArmFreezeContext

open Classical Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {I A Ω : Type*} [Fintype I] [DecidableEq I]
  [MeasurableSpace A] [MeasurableSpace Ω]

/-- Disintegrate a branch given its valid-record test and individual arm tests. -/
theorem map_restrict_eq_compProd_of_sections {F : Finset I}
    (ν : Measure Ω) [SFinite ν] (κ : (I × Fin 2) → Kernel Ω A) [∀ j, IsMarkovKernel (κ j)]
    (valid : Set (Ω × (FrozenArm F → A))) (allowed : (Ω × (FrozenArm F → A)) → RemainingArm F → Set A)
    (event : Set (Ω × ((I × Fin 2) → A))) (hValid : MeasurableSet valid)
    (hAllowed : ∀ j, MeasurableSet {p : (Ω × (FrozenArm F → A)) × A | p.2 ∈ allowed p.1 j})
    (w : RemainingArm F → ((Ω × (FrozenArm F → A)) × A) → ℝ≥0∞)
    (hw : ∀ j, Measurable (w j)) (hBound : ∀ j p, w j p ≤ 1)
    (hSection : event = exposeFrozenArmArray F ⁻¹'
      {p | p.1 ∈ valid ∧ p.2 ∈ univ.pi (allowed p.1)}) :
    let expose := exposeFrozenArmArray (Ω := Ω) (A := A) F
    let original := ν ⊗ₘ openArmProductKernel κ
    let recorded := ν ⊗ₘ openArmProductKernel (fun j : FrozenArm F ↦ κ j.val)
    let live := (openArmProductKernel (fun j : RemainingArm F ↦ κ j.val)).comap Prod.fst measurable_fst
    let pass : Set ((Ω × (FrozenArm F → A)) × (RemainingArm F → A)) :=
      {p | p.2 ∈ univ.pi (allowed p.1)}
    let g (p : (Ω × (FrozenArm F → A)) × (RemainingArm F → A)) := ∏ j, w j (p.1, p.2 j)
    let survivor := live.withDensity (fun z y ↦ pass.indicator g (z, y))
    (((original.restrict event).withDensity (g ∘ expose)).map expose =
      (recorded.restrict valid) ⊗ₘ survivor) ∧
    (∀ z, survivor z = Measure.pi (fun j ↦ ((κ j.val z.1).withDensity (fun a ↦ w j (z, a))).restrict
      (allowed z j))) ∧
    (∀ {W : (Ω × ((I × Fin 2) → A)) → ℝ≥0∞} {B : (Ω × (FrozenArm F → A)) → ℝ≥0∞}
      {J : ((Ω × (FrozenArm F → A)) × (RemainingArm F → A)) → ℝ≥0∞},
      Measurable B → Measurable J →
      (∀ p ∈ event, W p = g (expose p) * (B (expose p).1 * J (expose p))) →
      (((original.withDensity W).restrict event).map expose) =
        (((recorded.restrict valid).withDensity B) ⊗ₘ survivor).withDensity J) := by
  intro expose original recorded live pass g survivor
  have hExpose : MeasurePreserving expose original (recorded ⊗ₘ live) :=
    ⟨expose.measurable, map_compProd_exposeFrozenArmArray F ν κ⟩
  have hPass : MeasurableSet pass := by
    have hEq : pass = ⋂ j, (fun p : (Ω × (FrozenArm F → A)) × (RemainingArm F → A) ↦ (p.1, p.2 j)) ⁻¹'
        {p | p.2 ∈ allowed p.1 j} := by
      ext p
      simp only [pass, mem_univ_pi, mem_ofPred_eq, mem_iInter, mem_preimage]
    rw [hEq]
    exact MeasurableSet.iInter fun j ↦ (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
      (hAllowed j)
  have hg : Measurable g := Finset.measurable_prod _ fun j _ ↦
    (hw j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have hd : Measurable (Function.uncurry (fun z y ↦ pass.indicator g (z, y))) := hg.indicator hPass
  have hFin : IsFiniteKernel survivor := by
    apply Kernel.isFiniteKernel_withDensity_of_bounded _ ENNReal.one_ne_top
    intro z y
    exact (indicator_le_self' (fun _ _ ↦ bot_le) (z, y)).trans
      (Finset.prod_le_one fun j _ ↦ hBound j (z, y j))
  let test := (valid ×ˢ univ) ∩ pass
  have hTest : MeasurableSet test := (hValid.prod MeasurableSet.univ).inter hPass
  have hPre : event = expose ⁻¹' test := by
    rw [hSection]
    ext p
    simp only [expose, test, pass, mem_preimage, mem_inter_iff, mem_prod, mem_univ, and_true, mem_ofPred_eq]
  have hRestrict : MeasurePreserving expose (original.restrict event) ((recorded ⊗ₘ live).restrict test) := by
    refine ⟨expose.measurable, ?_⟩
    rw [hPre, ← Measure.restrict_map expose.measurable hTest, hExpose.map_eq]
  have hStage : ((original.restrict event).withDensity (g ∘ expose)).map expose =
      (recorded.restrict valid) ⊗ₘ survivor := by
    rw [map_withDensity_comp_of_preserving hRestrict hg, ← withDensity_indicator hTest,
      ← withDensity_indicator_one hValid]
    change (recorded ⊗ₘ live).withDensity (test.indicator g) =
      (recorded.withDensity (valid.indicator 1)) ⊗ₘ live.withDensity (fun z y ↦ pass.indicator g (z, y))
    have hV : Measurable (valid.indicator (1 : (Ω × (FrozenArm F → A)) → ℝ≥0∞)) :=
      measurable_const.indicator hValid
    rw [Measure.withDensity_compProd_withDensity (μ := recorded) (κ := live) hV hd]
    congr 1
    funext p
    by_cases hp : p.1 ∈ valid
    · have hI : p ∈ valid ×ˢ (univ : Set (RemainingArm F → A)) := ⟨hp, mem_univ _⟩
      rw [show test.indicator g = (valid ×ˢ univ).indicator (pass.indicator g) by rw [indicator_indicator],
        indicator_of_mem hI, indicator_of_mem hp, Pi.one_apply, one_mul]
    · have hI : p ∉ test := fun h ↦ hp h.1.1
      rw [indicator_of_notMem hI, indicator_of_notMem hp, zero_mul]
  refine ⟨hStage, ?_, ?_⟩
  · intro z
    have hAllowed' (j : RemainingArm F) : MeasurableSet (allowed z j) := by
      change MeasurableSet (Prod.mk z ⁻¹' {p | p.2 ∈ allowed p.1 j})
      exact measurable_prodMk_left (hAllowed j)
    have hW (j : RemainingArm F) : Measurable (fun a ↦ w j (z, a)) :=
      (hw j).comp measurable_prodMk_left
    have (j : RemainingArm F) : IsFiniteMeasure ((κ j.val z.1).withDensity (fun a ↦ w j (z, a))) := by
      refine isFiniteMeasure_of_le (κ j.val z.1) ?_
      calc
        _ ≤ (κ j.val z.1).withDensity 1 := withDensity_mono (Eventually.of_forall fun a ↦ hBound j (z, a))
        _ = _ := withDensity_one
    change live.withDensity (fun z y ↦ pass.indicator g (z, y)) z = _
    rw [Kernel.withDensity_apply _ hd, ← Measure.restrict_pi_pi]
    exact (openArm_restrictProduct_withDensity (fun j : RemainingArm F ↦ κ j.val z.1)
      _ hW _ (MeasurableSet.univ_pi hAllowed')).symm
  · intro W B J hB hJ hFactor
    let l (p : (Ω × (FrozenArm F → A)) × (RemainingArm F → A)) := B p.1 * J p
    have hl : Measurable l := (hB.comp measurable_fst).mul hJ
    have hEvent : MeasurableSet event := hPre.symm ▸ expose.measurable hTest
    have hAE : W =ᵐ[original.restrict event] (g ∘ expose) * (l ∘ expose) :=
      (ae_restrict_mem hEvent).mono (fun p hp ↦ hFactor p hp)
    have hStageMP : MeasurePreserving expose ((original.restrict event).withDensity (g ∘ expose))
        ((recorded.restrict valid) ⊗ₘ survivor) := ⟨expose.measurable, hStage⟩
    rw [restrict_withDensity hEvent, withDensity_congr_ae hAE,
      withDensity_mul _ (hg.comp expose.measurable) (hl.comp expose.measurable),
      map_withDensity_comp_of_preserving hStageMP hl,
      Measure.withDensity_compProd hB]
    exact withDensity_mul _ (hB.comp measurable_fst) hJ


variable {X P V : Type*} [DecidableEq P] [DecidableEq V]

/-- Freeze a sampled product of pinned paths with the endpoints and exterior
data still random. On each terminal set, valid revealed records are composed
with the separately tested and weighted surviving paths. A factor depending
only on the record weights its marginal, while the mutual interaction weights
the resulting joint law. -/
theorem map_restrict_final_eq_compProd (C : Ω → OpenArmFreezeContext I A X P V)
    {S F : Finset I} (hFS : F ⊆ S) (ends : Ω → I → Fin 2 → X) (fill : A)
    (ν : Measure Ω) [SFinite ν] (κ : (I × Fin 2) → Kernel Ω A) [∀ j, IsMarkovKernel (κ j)]
    (hValid : MeasurableSet {z : Ω × (FrozenArm F → A) |
      z.2 ∈ (C z.1).recordedSectionValid S F (ends z.1) fill})
    (hAllowed : ∀ j, MeasurableSet {p : (Ω × (FrozenArm F → A)) × A |
      p.2 ∈ (C p.1.1).recordedSectionArmAllowed S F (ends p.1.1) fill p.1.2 j})
    (w : RemainingArm F → ((Ω × (FrozenArm F → A)) × A) → ℝ≥0∞)
    (hw : ∀ j, Measurable (w j)) (hBound : ∀ j p, w j p ≤ 1) :
    let expose := exposeFrozenArmArray (Ω := Ω) (A := A) F
    let original := ν ⊗ₘ openArmProductKernel κ
    let recorded := ν ⊗ₘ openArmProductKernel (fun j : FrozenArm F ↦ κ j.val)
    let live := (openArmProductKernel (fun j : RemainingArm F ↦ κ j.val)).comap Prod.fst measurable_fst
    let valid : Set (Ω × (FrozenArm F → A)) := {z | z.2 ∈ (C z.1).recordedSectionValid S F (ends z.1) fill}
    let allowed (z : Ω × (FrozenArm F → A)) := (C z.1).recordedSectionArmAllowed S F (ends z.1) fill z.2
    let pass : Set ((Ω × (FrozenArm F → A)) × (RemainingArm F → A)) :=
      {p | p.2 ∈ univ.pi (allowed p.1)}
    let g (p : (Ω × (FrozenArm F → A)) × (RemainingArm F → A)) := ∏ j, w j (p.1, p.2 j)
    let survivor := live.withDensity (fun z y ↦ pass.indicator g (z, y))
    let event : Set (Ω × ((I × Fin 2) → A)) :=
      {p | (C p.1).rules.final S (fun i s ↦ (p.2 (i, s), ends p.1 i s)) = F}
    (((original.restrict event).withDensity (g ∘ expose)).map expose =
      (recorded.restrict valid) ⊗ₘ survivor) ∧
    (∀ z, survivor z = Measure.pi (fun j ↦ ((κ j.val z.1).withDensity (fun a ↦ w j (z, a))).restrict
      (allowed z j))) ∧
    (∀ {W : (Ω × ((I × Fin 2) → A)) → ℝ≥0∞} {B : (Ω × (FrozenArm F → A)) → ℝ≥0∞}
      {J : ((Ω × (FrozenArm F → A)) × (RemainingArm F → A)) → ℝ≥0∞},
      Measurable B → Measurable J →
      (∀ p ∈ event, W p = g (expose p) * (B (expose p).1 * J (expose p))) →
      (((original.withDensity W).restrict event).map expose) =
        (((recorded.restrict valid).withDensity B) ⊗ₘ survivor).withDensity J) := by
  let valid : Set (Ω × (FrozenArm F → A)) := {z | z.2 ∈ (C z.1).recordedSectionValid S F (ends z.1) fill}
  let allowed (z : Ω × (FrozenArm F → A)) := (C z.1).recordedSectionArmAllowed S F (ends z.1) fill z.2
  let event : Set (Ω × ((I × Fin 2) → A)) :=
    {p | (C p.1).rules.final S (fun i s ↦ (p.2 (i, s), ends p.1 i s)) = F}
  apply map_restrict_eq_compProd_of_sections ν κ valid allowed event hValid hAllowed w hw hBound
  ext p
  let b := splitArmArray (A := A) F p.2
  change (C p.1).rules.final S (fun i s ↦ (p.2 (i, s), ends p.1 i s)) = F ↔
    b.1 ∈ (C p.1).recordedSectionValid S F (ends p.1) fill ∧
      b.2 ∈ univ.pi ((C p.1).recordedSectionArmAllowed S F (ends p.1) fill b.1)
  rw [← splitArmRecord_splitArmArray F (ends p.1) p.2]
  exact (C p.1).final_splitArmRecord_iff hFS (ends p.1) fill b.1 b.2

end
end BoseEinstein.OpenArmFreezeContext
