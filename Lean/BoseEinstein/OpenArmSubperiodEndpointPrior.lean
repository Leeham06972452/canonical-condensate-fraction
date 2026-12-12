import BoseEinstein.OpenArmSubperiodOuterPinnedLaw

/-! # The subperiod prior over measurable endpoint data -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

variable {Y : Type*} [MeasurableSpace Y]
variable (b : Box) (e₁ e₂ : Y → LabelledEndpoints b) (he₁ : Measurable e₁) (he₂ : Measurable e₂)

/-- Endpoint data together with both exterior records. -/
abbrev SubperiodEndpointRecord (b : Box) (Y : Type*) := Y × SubperiodTwoHalfRecord b

/-- Draw both exterior records at the endpoints specified by the parameter. -/
def subperiodEndpointRecordKernel (l : ℝ) : Kernel Y (SubperiodTwoHalfRecord b) :=
  ((subperiodOuterHalfRecordKernel b l).comap e₁ he₁).prod ((subperiodOuterHalfRecordKernel b l).comap e₂ he₂)

theorem subperiodEndpointRecordKernel_isFinite {l : ℝ} (hl : 0 < l) :
    IsFiniteKernel (subperiodEndpointRecordKernel b e₁ e₂ he₁ he₂ l) := by
  have h := subperiodOuterHalfRecordKernel_isFinite b hl
  unfold subperiodEndpointRecordKernel
  infer_instance

theorem subperiodEndpointRecordKernel_apply {l : ℝ} (hl : 0 < l) (y : Y) :
    subperiodEndpointRecordKernel b e₁ e₂ he₁ he₂ l y =
      (subperiodHalfRecordLaw b l (e₁ y)).prod (subperiodHalfRecordLaw b l (e₂ y)) := by
  have h := subperiodOuterHalfRecordKernel_isFinite b hl
  rw [subperiodEndpointRecordKernel, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply,
    subperiodOuterHalfRecordKernel_apply b hl, subperiodOuterHalfRecordKernel_apply b hl]

def subperiodEndpointRecordLaw (ν : Measure Y) (l : ℝ) : Measure (SubperiodEndpointRecord b Y) :=
  ν ⊗ₘ subperiodEndpointRecordKernel b e₁ e₂ he₁ he₂ l

/-- The two exterior and two arm heat factors on the endpoint record alone. -/
def subperiodEndpointHeat (l r : ℝ) (z : SubperiodEndpointRecord b Y) : ℝ≥0∞ :=
  subperiodHalfHeat b l r (e₁ z.1) z.2.1 * subperiodHalfHeat b l r (e₂ z.1) z.2.2

include he₁ he₂ in
theorem measurable_subperiodEndpointHeat (l r : ℝ) : Measurable (subperiodEndpointHeat b e₁ e₂ l r) := by
  let first (p : LabelledEndpoints b × SubperiodHalfRecord b) : LabelledEndpoints b := (p.1.1, p.2.1)
  let last (p : LabelledEndpoints b × SubperiodHalfRecord b) : LabelledEndpoints b := (p.2.1, p.1.2)
  have hFirst : Measurable first := measurable_fst.fst.prodMk measurable_snd.fst
  have hLast : Measurable last := measurable_snd.fst.prodMk measurable_fst.snd
  let heat (p : LabelledEndpoints b × SubperiodHalfRecord b) := subperiodHalfHeat b l r p.1 p.2
  have h : Measurable heat :=
    ((measurable_bridgeEndpointKernel b l measurable_const).comp hFirst).mul
      ((measurable_bridgeEndpointKernel b r measurable_const).comp hLast)
  let side₁ (z : SubperiodEndpointRecord b Y) := (e₁ z.1, z.2.1)
  let side₂ (z : SubperiodEndpointRecord b Y) := (e₂ z.1, z.2.2)
  have hSide₁ : Measurable side₁ := (he₁.comp measurable_fst).prodMk measurable_snd.fst
  have hSide₂ : Measurable side₂ := (he₂.comp measurable_fst).prodMk measurable_snd.snd
  have hEq : subperiodEndpointHeat b e₁ e₂ l r = (heat ∘ side₁) * (heat ∘ side₂) := by
    funext z
    rfl
  rw [hEq]
  exact (h.comp hSide₁).mul (h.comp hSide₂)

theorem subperiodTwoHalfRecordLaw_eq_withDensity_endpoint {l : ℝ} (hl : 0 < l) (r : ℝ) (y : Y) :
    subperiodTwoHalfRecordLaw b l r (e₁ y) (e₂ y) =
      (subperiodEndpointRecordKernel b e₁ e₂ he₁ he₂ l y).withDensity
        (fun z ↦ subperiodEndpointHeat b e₁ e₂ l r (y, z)) := by
  have h₂ : IsFiniteMeasure (subperiodHalfRecordLaw b l (e₂ y)) := subperiodHalfRecordLaw_isFinite b hl (e₂ y)
  rw [subperiodEndpointRecordKernel_apply b e₁ e₂ he₁ he₂ hl, subperiodTwoHalfRecordLaw,
    prod_withDensity (measurable_subperiodHalfHeat b l r (e₁ y)) (measurable_subperiodHalfHeat b l r (e₂ y))]
  rfl

/-- The singleton pin pair for each marked arm at its own side's endpoints. -/
def subperiodEndpointArmPins (assign : Fin 2 → Equiv.Perm (Fin b.particles))
    (j : Fin b.particles × Fin 2) (z : SubperiodEndpointRecord b Y) : LabelledEndpoints ⟨1, b.side⟩ :=
  openArmSingletonEndpoints b ((subperiodHalfAt z.2 j.2).1, (subperiodHalfAt (e₁ z.1, e₂ z.1) j.2).2)
    ((assign j.2).symm j.1)

include he₁ he₂ in
theorem measurable_subperiodEndpointArmPins (assign : Fin 2 → Equiv.Perm (Fin b.particles))
    (j : Fin b.particles × Fin 2) : Measurable (subperiodEndpointArmPins b e₁ e₂ assign j) := by
  let i := (assign j.2).symm j.1
  have hFirst : Measurable (fun z : SubperiodEndpointRecord b Y ↦ (subperiodHalfAt z.2 j.2).1 i) :=
    (measurable_pi_apply i).comp ((measurable_subperiodHalfAt j.2).fst.comp measurable_snd)
  have hEnds : Measurable (fun z : SubperiodEndpointRecord b Y ↦ (e₁ z.1, e₂ z.1)) :=
    (he₁.prodMk he₂).comp measurable_fst
  have hLast := (measurable_pi_apply i).comp ((measurable_subperiodHalfAt j.2).snd.comp hEnds)
  exact (Measurable.of_eval fun _ ↦ hFirst).prodMk (Measurable.of_eval fun _ ↦ hLast)

def subperiodEndpointIndividualArmKernel (r : ℝ) (assign : Fin 2 → Equiv.Perm (Fin b.particles))
    (j : Fin b.particles × Fin 2) : Kernel (SubperiodEndpointRecord b Y) (ConfigurationPath 1 b.side) :=
  (freePinnedPathKernel ⟨1, b.side⟩ r).comap (subperiodEndpointArmPins b e₁ e₂ assign j)
    (measurable_subperiodEndpointArmPins b e₁ e₂ he₁ he₂ assign j)

theorem subperiodEndpointIndividualArmKernel_isMarkov {r : ℝ} (hr : 0 < r)
    (assign : Fin 2 → Equiv.Perm (Fin b.particles)) (j : Fin b.particles × Fin 2) :
    IsMarkovKernel (subperiodEndpointIndividualArmKernel b e₁ e₂ he₁ he₂ r assign j) :=
  ⟨fun z ↦ isProbabilityMeasure_freePinnedPathLaw ⟨1, b.side⟩ hr (subperiodEndpointArmPins b e₁ e₂ assign j z)⟩

/-- Conditional independence of the pinned singleton arms on the endpoint record. -/
def subperiodEndpointArmArrayKernel {r : ℝ} (hr : 0 < r) (assign : Fin 2 → Equiv.Perm (Fin b.particles)) :
    Kernel (SubperiodEndpointRecord b Y) ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side) := by
  have : ∀ j, IsMarkovKernel (subperiodEndpointIndividualArmKernel b e₁ e₂ he₁ he₂ r assign j) :=
    subperiodEndpointIndividualArmKernel_isMarkov b e₁ e₂ he₁ he₂ hr assign
  exact openArmProductKernel (subperiodEndpointIndividualArmKernel b e₁ e₂ he₁ he₂ r assign)

theorem subperiodEndpointArmArrayKernel_isMarkov {r : ℝ} (hr : 0 < r)
    (assign : Fin 2 → Equiv.Perm (Fin b.particles)) :
    IsMarkovKernel (subperiodEndpointArmArrayKernel b e₁ e₂ he₁ he₂ hr assign) := by
  have : ∀ j, IsMarkovKernel (subperiodEndpointIndividualArmKernel b e₁ e₂ he₁ he₂ r assign j) :=
    subperiodEndpointIndividualArmKernel_isMarkov b e₁ e₂ he₁ he₂ hr assign
  exact inferInstanceAs (IsMarkovKernel
    (openArmProductKernel (subperiodEndpointIndividualArmKernel b e₁ e₂ he₁ he₂ r assign)))

theorem subperiodEndpointArmArrayKernel_apply {r : ℝ} (hr : 0 < r)
    (assign : Fin 2 → Equiv.Perm (Fin b.particles)) (y : Y) (z : SubperiodTwoHalfRecord b) :
    subperiodEndpointArmArrayKernel b e₁ e₂ he₁ he₂ hr assign (y, z) =
      subperiodPinnedArmArrayKernel b hr (e₁ y) (e₂ y) assign z := rfl

/-- Integrate any measurable weight and test under the assembled prior.
The endpoint maps can use distinct positions at a split distinguished mark. -/
theorem lintegral_subperiodEndpointPinnedPrior (ν : Measure Y) [SFinite ν] {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (assign : Fin 2 → Equiv.Perm (Fin b.particles))
    {w f : SubperiodEndpointRecord b Y × ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side) → ℝ≥0∞}
    (hw : Measurable w) (hf : Measurable f) :
    (∫⁻ p, f p ∂(subperiodEndpointRecordLaw b e₁ e₂ he₁ he₂ ν l ⊗ₘ
        subperiodEndpointArmArrayKernel b e₁ e₂ he₁ he₂ hr assign).withDensity
          (fun p ↦ subperiodEndpointHeat b e₁ e₂ l r p.1 * w p)) =
      ∫⁻ y, ∫⁻ q, w ((y, q.1), q.2) * f ((y, q.1), q.2)
        ∂subperiodTwoHalfRecordLaw b l r (e₁ y) (e₂ y) ⊗ₘ subperiodPinnedArmArrayKernel b hr (e₁ y) (e₂ y) assign
        ∂ν := by
  let Ω := SubperiodEndpointRecord b Y
  let A := (Fin b.particles × Fin 2) → ConfigurationPath 1 b.side
  let K := subperiodEndpointArmArrayKernel b e₁ e₂ he₁ he₂ hr assign
  let H := subperiodEndpointHeat b e₁ e₂ l r
  let T (p : Ω × A) := H p.1 * w p
  let D (p : Ω × A) := T p * f p
  have hκ := subperiodEndpointRecordKernel_isFinite b e₁ e₂ he₁ he₂ hl
  have hν : SFinite (subperiodEndpointRecordLaw b e₁ e₂ he₁ he₂ ν l) := by
    unfold subperiodEndpointRecordLaw
    infer_instance
  have hK : IsMarkovKernel K := subperiodEndpointArmArrayKernel_isMarkov b e₁ e₂ he₁ he₂ hr assign
  have hH : Measurable H := measurable_subperiodEndpointHeat b e₁ e₂ he₁ he₂ l r
  have hT : Measurable T := (hH.comp measurable_fst).mul hw
  have hD : Measurable D := hT.mul hf
  have hInner : Measurable (fun z : Ω ↦ ∫⁻ a, D (z, a) ∂K z) := hD.lintegral_kernel_prod_right'
  change (∫⁻ p, f p ∂(subperiodEndpointRecordLaw b e₁ e₂ he₁ he₂ ν l ⊗ₘ K).withDensity T) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hT hf]
  change (∫⁻ p, D p ∂subperiodEndpointRecordLaw b e₁ e₂ he₁ he₂ ν l ⊗ₘ K) = _
  rw [Measure.lintegral_compProd hD, subperiodEndpointRecordLaw, Measure.lintegral_compProd hInner]
  apply lintegral_congr
  intro y
  let μ := subperiodEndpointRecordKernel b e₁ e₂ he₁ he₂ l y
  let η := subperiodPinnedArmArrayKernel b hr (e₁ y) (e₂ y) assign
  let G (q : SubperiodTwoHalfRecord b × A) := w ((y, q.1), q.2) * f ((y, q.1), q.2)
  have hG : Measurable G := (hw.mul hf).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hη : IsMarkovKernel η := subperiodPinnedArmArrayKernel_isMarkov b hr (e₁ y) (e₂ y) assign
  have hJoint : Measurable (fun z : SubperiodTwoHalfRecord b ↦ H (y, z)) := hH.comp measurable_prodMk_left
  have hμ : IsFiniteMeasure μ := hκ.isFiniteMeasure y
  have hHeat : subperiodTwoHalfRecordLaw b l r (e₁ y) (e₂ y) = μ.withDensity (fun z ↦ H (y, z)) :=
    subperiodTwoHalfRecordLaw_eq_withDensity_endpoint b e₁ e₂ he₁ he₂ hl r y
  change (∫⁻ z, ∫⁻ a, D ((y, z), a) ∂K (y, z) ∂μ) =
    ∫⁻ q, G q ∂subperiodTwoHalfRecordLaw b l r (e₁ y) (e₂ y) ⊗ₘ η
  rw [hHeat, Measure.lintegral_compProd hG,
    lintegral_withDensity_eq_lintegral_mul _ hJoint (hG.lintegral_kernel_prod_right' (κ := η))]
  apply lintegral_congr
  intro z
  change (∫⁻ a, D ((y, z), a) ∂K (y, z)) = H (y, z) * ∫⁻ a, G (z, a) ∂η z
  rw [subperiodEndpointArmArrayKernel_apply b e₁ e₂ he₁ he₂ hr assign y z]
  have hGz : Measurable (fun a : A ↦ G (z, a)) := hG.comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∫⁻ a, H (y, z) * G (z, a) ∂η z := lintegral_congr (fun _ ↦ mul_assoc _ _ _)
    _ = _ := lintegral_const_mul _ hGz

end
end BoseEinstein
