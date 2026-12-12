import BoseEinstein.OpenArmSubperiodPinnedArmArray

/-! # The canonical subperiod prior including the outer endpoints -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Both outer endpoint configurations and both exterior records. -/
abbrev SubperiodOuterRecord (b : Box) := LabelledEndpoints b × SubperiodTwoHalfRecord b

/-- At a specified joint, the exterior bridge uses the common outer starting position. -/
def subperiodOuterExteriorPathKernel (b : Box) (l : ℝ) :
    Kernel (LabelledEndpoints b × Configuration b) (ConfigurationPath b.particles b.side) :=
  (freePinnedPathKernel b l).comap (fun q ↦ (q.1.1, q.2)) (measurable_fst.fst.prodMk measurable_snd)

theorem subperiodOuterExteriorPathKernel_isMarkov (b : Box) {l : ℝ} (hl : 0 < l) :
    IsMarkovKernel (subperiodOuterExteriorPathKernel b l) :=
  ⟨fun q ↦ isProbabilityMeasure_freePinnedPathLaw b hl (q.1.1, q.2)⟩

/-- Draw the joint from torus volume and then draw its normalized exterior bridge. -/
def subperiodOuterHalfRecordKernel (b : Box) (l : ℝ) : Kernel (LabelledEndpoints b) (SubperiodHalfRecord b) :=
  (Kernel.const _ (volume : Measure (Configuration b))) ⊗ₖ subperiodOuterExteriorPathKernel b l

theorem subperiodOuterHalfRecordKernel_isFinite (b : Box) {l : ℝ} (hl : 0 < l) :
    IsFiniteKernel (subperiodOuterHalfRecordKernel b l) := by
  have h := subperiodOuterExteriorPathKernel_isMarkov b hl
  unfold subperiodOuterHalfRecordKernel
  infer_instance

theorem subperiodOuterHalfRecordKernel_apply (b : Box) {l : ℝ} (hl : 0 < l) (e : LabelledEndpoints b) :
    subperiodOuterHalfRecordKernel b l e = subperiodHalfRecordLaw b l e := by
  have h := subperiodOuterExteriorPathKernel_isMarkov b hl
  unfold subperiodOuterHalfRecordKernel
  rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.const_apply]
  congr 1

/-- The two exterior records are independent and have the same starting position. -/
def subperiodOuterRecordKernel (b : Box) (l : ℝ) : Kernel (LabelledEndpoints b) (SubperiodTwoHalfRecord b) :=
  (subperiodOuterHalfRecordKernel b l).prod (subperiodOuterHalfRecordKernel b l)

theorem subperiodOuterRecordKernel_isFinite (b : Box) {l : ℝ} (hl : 0 < l) :
    IsFiniteKernel (subperiodOuterRecordKernel b l) := by
  have h := subperiodOuterHalfRecordKernel_isFinite b hl
  unfold subperiodOuterRecordKernel
  infer_instance

theorem subperiodOuterRecordKernel_apply (b : Box) {l : ℝ} (hl : 0 < l) (e : LabelledEndpoints b) :
    subperiodOuterRecordKernel b l e = (subperiodHalfRecordLaw b l e).prod (subperiodHalfRecordLaw b l e) := by
  have h := subperiodOuterHalfRecordKernel_isFinite b hl
  rw [subperiodOuterRecordKernel, Kernel.prod_apply, subperiodOuterHalfRecordKernel_apply b hl]

/-- The unweighted measure on the outer endpoint and exterior variables. -/
def subperiodOuterRecordLaw (b : Box) (l : ℝ) : Measure (SubperiodOuterRecord b) :=
  EndpointVolume b ⊗ₘ subperiodOuterRecordKernel b l

theorem subperiodOuterRecordLaw_isFinite (b : Box) {l : ℝ} (hl : 0 < l) :
    IsFiniteMeasure (subperiodOuterRecordLaw b l) := by
  have h := subperiodOuterRecordKernel_isFinite b hl
  unfold subperiodOuterRecordLaw
  infer_instance

/-- Put the terminal configuration in the physical order of one original half-branch. -/
def subperiodOuterBranchEndpoints (b : Box) (σ : Equiv.Perm (Fin b.particles)) (e : LabelledEndpoints b) :
    LabelledEndpoints b := (e.1, relabelConfiguration b σ e.2)

theorem measurable_subperiodOuterBranchEndpoints (b : Box) (σ : Equiv.Perm (Fin b.particles)) :
    Measurable (subperiodOuterBranchEndpoints b σ) :=
  measurable_fst.prodMk ((relabelConfiguration b σ).measurable.comp measurable_snd)

/-- The four heat factors of the subperiod prior depend only on the records and outer endpoints. -/
def subperiodOuterHeat (b : Box) (l r : ℝ) (τ σ : Equiv.Perm (Fin b.particles)) (z : SubperiodOuterRecord b) :
    ℝ≥0∞ :=
  subperiodHalfHeat b l r (subperiodOuterBranchEndpoints b τ z.1) z.2.1 *
    subperiodHalfHeat b l r (subperiodOuterBranchEndpoints b σ z.1) z.2.2

theorem measurable_subperiodOuterHeat (b : Box) (l r : ℝ) (τ σ : Equiv.Perm (Fin b.particles)) :
    Measurable (subperiodOuterHeat b l r τ σ) := by
  let first (p : LabelledEndpoints b × SubperiodHalfRecord b) : LabelledEndpoints b := (p.1.1, p.2.1)
  let last (p : LabelledEndpoints b × SubperiodHalfRecord b) : LabelledEndpoints b := (p.2.1, p.1.2)
  have hFirst : Measurable first := measurable_fst.fst.prodMk measurable_snd.fst
  have hLast : Measurable last := measurable_snd.fst.prodMk measurable_fst.snd
  let heat (p : LabelledEndpoints b × SubperiodHalfRecord b) := subperiodHalfHeat b l r p.1 p.2
  have h : Measurable heat :=
    ((measurable_bridgeEndpointKernel b l measurable_const).comp hFirst).mul
      ((measurable_bridgeEndpointKernel b r measurable_const).comp hLast)
  let side₁ (z : SubperiodOuterRecord b) := (subperiodOuterBranchEndpoints b τ z.1, z.2.1)
  let side₂ (z : SubperiodOuterRecord b) := (subperiodOuterBranchEndpoints b σ z.1, z.2.2)
  have hτ : Measurable side₁ :=
    ((measurable_subperiodOuterBranchEndpoints b τ).comp measurable_fst).prodMk measurable_snd.fst
  have hσ : Measurable side₂ :=
    ((measurable_subperiodOuterBranchEndpoints b σ).comp measurable_fst).prodMk measurable_snd.snd
  have hEq : subperiodOuterHeat b l r τ σ = (heat ∘ side₁) * (heat ∘ side₂) := by
    funext z
    rfl
  rw [hEq]
  exact (h.comp hτ).mul (h.comp hσ)

theorem subperiodTwoHalfRecordLaw_eq_withDensity_outer (b : Box) {l : ℝ} (hl : 0 < l) (r : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (e : LabelledEndpoints b) :
    subperiodTwoHalfRecordLaw b l r (subperiodOuterBranchEndpoints b τ e) (subperiodOuterBranchEndpoints b σ e) =
      (subperiodOuterRecordKernel b l e).withDensity (fun z ↦ subperiodOuterHeat b l r τ σ (e, z)) := by
  let e₁ := subperiodOuterBranchEndpoints b τ e
  let e₂ := subperiodOuterBranchEndpoints b σ e
  have h₂ : IsFiniteMeasure (subperiodHalfRecordLaw b l e₂) := subperiodHalfRecordLaw_isFinite b hl e₂
  have h₁ := measurable_subperiodHalfHeat b l r e₁
  have hHeat₂ := measurable_subperiodHalfHeat b l r e₂
  rw [subperiodOuterRecordKernel_apply b hl, subperiodTwoHalfRecordLaw, prod_withDensity h₁ hHeat₂]
  rfl

/-- The singleton endpoint pair of a marked arm, with the cut joint and terminal
position taken from its own side and its original physical label. -/
def subperiodOuterArmEndpoint (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    (assign : Fin 2 → Equiv.Perm (Fin b.particles)) (j : Fin b.particles × Fin 2)
    (z : SubperiodOuterRecord b) : LabelledEndpoints ⟨1, b.side⟩ :=
  openArmSingletonEndpoints b
    ((subperiodHalfAt z.2 j.2).1,
      (subperiodHalfAt (subperiodOuterBranchEndpoints b τ z.1, subperiodOuterBranchEndpoints b σ z.1) j.2).2)
    ((assign j.2).symm j.1)

theorem measurable_subperiodOuterArmEndpoint (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    (assign : Fin 2 → Equiv.Perm (Fin b.particles)) (j : Fin b.particles × Fin 2) :
    Measurable (subperiodOuterArmEndpoint b τ σ assign j) := by
  let i := (assign j.2).symm j.1
  have hFirst : Measurable (fun z : SubperiodOuterRecord b ↦ (subperiodHalfAt z.2 j.2).1 i) :=
    (measurable_pi_apply i).comp ((measurable_subperiodHalfAt j.2).fst.comp measurable_snd)
  have hEnds : Measurable (fun z : SubperiodOuterRecord b ↦
      (subperiodOuterBranchEndpoints b τ z.1, subperiodOuterBranchEndpoints b σ z.1)) :=
    (((measurable_subperiodOuterBranchEndpoints b τ).prodMk
      (measurable_subperiodOuterBranchEndpoints b σ)).comp measurable_fst)
  have hLast := (measurable_pi_apply i).comp ((measurable_subperiodHalfAt j.2).snd.comp hEnds)
  exact (Measurable.of_eval fun _ ↦ hFirst).prodMk (Measurable.of_eval fun _ ↦ hLast)

/-- Individually pinned arm kernels on the full outer record. -/
def subperiodOuterIndividualArmKernel (b : Box) (r : ℝ) (τ σ : Equiv.Perm (Fin b.particles))
    (assign : Fin 2 → Equiv.Perm (Fin b.particles)) (j : Fin b.particles × Fin 2) :
    Kernel (SubperiodOuterRecord b) (ConfigurationPath 1 b.side) :=
  (freePinnedPathKernel ⟨1, b.side⟩ r).comap (subperiodOuterArmEndpoint b τ σ assign j)
    (measurable_subperiodOuterArmEndpoint b τ σ assign j)

theorem subperiodOuterIndividualArmKernel_isMarkov (b : Box) {r : ℝ} (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (assign : Fin 2 → Equiv.Perm (Fin b.particles))
    (j : Fin b.particles × Fin 2) : IsMarkovKernel (subperiodOuterIndividualArmKernel b r τ σ assign j) :=
  ⟨fun z ↦ isProbabilityMeasure_freePinnedPathLaw ⟨1, b.side⟩ hr (subperiodOuterArmEndpoint b τ σ assign j z)⟩

/-- The product of the singleton pinned laws on the full outer record. -/
def subperiodOuterArmArrayKernel (b : Box) {r : ℝ} (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles))
    (assign : Fin 2 → Equiv.Perm (Fin b.particles)) :
    Kernel (SubperiodOuterRecord b) ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side) := by
  have : ∀ j, IsMarkovKernel (subperiodOuterIndividualArmKernel b r τ σ assign j) :=
    subperiodOuterIndividualArmKernel_isMarkov b hr τ σ assign
  exact openArmProductKernel (subperiodOuterIndividualArmKernel b r τ σ assign)

theorem subperiodOuterArmArrayKernel_isMarkov (b : Box) {r : ℝ} (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (assign : Fin 2 → Equiv.Perm (Fin b.particles)) :
    IsMarkovKernel (subperiodOuterArmArrayKernel b hr τ σ assign) := by
  have : ∀ j, IsMarkovKernel (subperiodOuterIndividualArmKernel b r τ σ assign j) :=
    subperiodOuterIndividualArmKernel_isMarkov b hr τ σ assign
  exact inferInstanceAs (IsMarkovKernel (openArmProductKernel (subperiodOuterIndividualArmKernel b r τ σ assign)))

theorem subperiodOuterArmArrayKernel_apply (b : Box) {r : ℝ} (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (assign : Fin 2 → Equiv.Perm (Fin b.particles))
    (e : LabelledEndpoints b) (z : SubperiodTwoHalfRecord b) :
    subperiodOuterArmArrayKernel b hr τ σ assign (e, z) = subperiodPinnedArmArrayKernel b hr
      (subperiodOuterBranchEndpoints b τ e) (subperiodOuterBranchEndpoints b σ e) assign z := rfl

/-- The exterior trajectory on one side of the full record. -/
def subperiodOuterExterior (b : Box) (z : SubperiodOuterRecord b) (d : Fin 2) :
    ConfigurationPath b.particles b.side := (subperiodHalfAt z.2 d).2

theorem measurable_subperiodOuterExterior (b : Box) : Measurable (subperiodOuterExterior b) :=
  Measurable.of_eval fun d ↦ (measurable_subperiodHalfAt d).snd.comp measurable_snd

/-- The actual fixed-two-cut canonical arm array is the outer record
measure followed by the independent arm kernels, with the original heat
and freezing interaction factors as its density. -/
theorem map_fixedTwoCutLoopMeasure_subperiodOuterPinnedArmArray (b : Box) (v : Interaction) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles))
    (assign : Fin 2 → Equiv.Perm (Fin b.particles)) :
    (fixedTwoCutLoopMeasure b v (l + r) τ σ).map (fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ assign) =
      (subperiodOuterRecordLaw b l ⊗ₘ subperiodOuterArmArrayKernel b hr τ σ assign).withDensity
        (fun p ↦ subperiodOuterHeat b l r τ σ p.1 *
          OpenArmFreezeContext.subperiodFreezeWeight assign (fun _ _ a ↦ a) (subperiodOuterExterior b) v l r p) := by
  let Ω := SubperiodOuterRecord b
  let A := (Fin b.particles × Fin 2) → ConfigurationPath 1 b.side
  let K := subperiodOuterArmArrayKernel b hr τ σ assign
  let W := OpenArmFreezeContext.subperiodFreezeWeight assign (fun _ _ a ↦ a) (subperiodOuterExterior b) v l r
  let H := subperiodOuterHeat b l r τ σ
  have hν := subperiodOuterRecordLaw_isFinite b hl
  have hκ := subperiodOuterRecordKernel_isFinite b hl
  have hK : IsMarkovKernel K := subperiodOuterArmArrayKernel_isMarkov b hr τ σ assign
  have hW : Measurable W := OpenArmFreezeContext.measurable_subperiodFreezeWeight assign (fun _ _ a ↦ a)
    (subperiodOuterExterior b) v l r (fun _ ↦ measurable_snd) (measurable_subperiodOuterExterior b)
  have hH : Measurable H := measurable_subperiodOuterHeat b l r τ σ
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  let T (p : Ω × A) := H p.1 * W p
  let D (p : Ω × A) := T p * f p
  have hT : Measurable T := (hH.comp measurable_fst).mul hW
  have hD : Measurable D := hT.mul hf
  have hInner : Measurable (fun z : Ω ↦ ∫⁻ a, D (z, a) ∂K z) := hD.lintegral_kernel_prod_right'
  rw [lintegral_map hf (measurable_fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ assign),
    lintegral_fixedTwoCutLoopMeasure_subperiodPinnedArmArray b v hl hr τ σ assign hf]
  change _ = ∫⁻ p, f p ∂(subperiodOuterRecordLaw b l ⊗ₘ K).withDensity T
  rw [lintegral_withDensity_eq_lintegral_mul _ hT hf]
  change _ = ∫⁻ p, D p ∂subperiodOuterRecordLaw b l ⊗ₘ K
  rw [Measure.lintegral_compProd hD, subperiodOuterRecordLaw, Measure.lintegral_compProd hInner]
  apply lintegral_congr
  intro e
  let e₁ := subperiodOuterBranchEndpoints b τ e
  let e₂ := subperiodOuterBranchEndpoints b σ e
  let μ := subperiodOuterRecordKernel b l e
  let η := subperiodPinnedArmArrayKernel b hr e₁ e₂ assign
  let G (q : SubperiodTwoHalfRecord b × A) := W ((e, q.1), q.2) * f ((e, q.1), q.2)
  have hG : Measurable G := (hW.mul hf).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hη : IsMarkovKernel η := subperiodPinnedArmArrayKernel_isMarkov b hr e₁ e₂ assign
  have hJoint : Measurable (fun z : SubperiodTwoHalfRecord b ↦ H (e, z)) := hH.comp measurable_prodMk_left
  have hμ : IsFiniteMeasure μ := hκ.isFiniteMeasure e
  have hHeat : subperiodTwoHalfRecordLaw b l r e₁ e₂ = μ.withDensity (fun z ↦ H (e, z)) :=
    subperiodTwoHalfRecordLaw_eq_withDensity_outer b hl r τ σ e
  change (∫⁻ q, G q ∂subperiodTwoHalfRecordLaw b l r e₁ e₂ ⊗ₘ η) =
    ∫⁻ z, ∫⁻ a, D ((e, z), a) ∂K (e, z) ∂μ
  rw [hHeat, Measure.lintegral_compProd hG,
    lintegral_withDensity_eq_lintegral_mul _ hJoint (hG.lintegral_kernel_prod_right' (κ := η))]
  apply lintegral_congr
  intro z
  change H (e, z) * (∫⁻ a, G (z, a) ∂η z) = ∫⁻ a, D ((e, z), a) ∂K (e, z)
  rw [subperiodOuterArmArrayKernel_apply b hr τ σ assign e z]
  have hGz : Measurable (fun a : A ↦ G (z, a)) := hG.comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∫⁻ a, H (e, z) * G (z, a) ∂η z := (lintegral_const_mul _ hGz).symm
    _ = _ := lintegral_congr (fun _ ↦ (mul_assoc _ _ _).symm)

end
end BoseEinstein
