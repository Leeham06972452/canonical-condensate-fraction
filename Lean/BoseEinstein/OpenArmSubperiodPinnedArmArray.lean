import BoseEinstein.OpenArmSubperiodPinnedPrior
import BoseEinstein.OpenArmSubperiodFreezeLaw

/-! # The independently pinned marked subperiod arm array -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Read either side of a pair in the `Fin 2` side convention of the freezing law. -/
def subperiodHalfAt {X : Type*} (p : X × X) (d : Fin 2) : X :=
  Fin.cases p.1 (fun _ : Fin 1 ↦ p.2) d

theorem measurable_subperiodHalfAt {X : Type*} [MeasurableSpace X] (d : Fin 2) :
    Measurable (fun p : X × X ↦ subperiodHalfAt p d) := by
  fin_cases d
  · exact measurable_fst
  · exact measurable_snd

/-- Store each physical singleton arm by its assigned mark name and side. -/
def subperiodPinnedArmArray (b : Box) (assign : Fin 2 → Equiv.Perm (Fin b.particles))
    (p : ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side)
    (j : Fin b.particles × Fin 2) : ConfigurationPath 1 b.side :=
  openArmSingletonPathEquiv b (subperiodHalfAt p j.2) ((assign j.2).symm j.1)

theorem measurable_subperiodPinnedArmArray (b : Box) (assign : Fin 2 → Equiv.Perm (Fin b.particles)) :
    Measurable (subperiodPinnedArmArray b assign) :=
  Measurable.of_eval fun j ↦ (measurable_pi_apply ((assign j.2).symm j.1)).comp
    ((openArmSingletonPathEquiv b).measurable.comp (measurable_subperiodHalfAt j.2))

/-- The individual marked arm kernel uses just the joint on its side and its assigned mark endpoint. -/
def subperiodIndividualArmKernel (b : Box) (r : ℝ) (e₁ e₂ : LabelledEndpoints b)
    (assign : Fin 2 → Equiv.Perm (Fin b.particles)) (j : Fin b.particles × Fin 2) :
    Kernel (SubperiodTwoHalfRecord b) (ConfigurationPath 1 b.side) :=
  let i := (assign j.2).symm j.1
  (freePinnedPathKernel ⟨1, b.side⟩ r).comap
    (fun z ↦ openArmSingletonEndpoints b ((subperiodHalfAt z j.2).1, (subperiodHalfAt (e₁, e₂) j.2).2) i)
    ((Measurable.of_eval fun _ ↦ (measurable_pi_apply i).comp (measurable_subperiodHalfAt j.2).fst).prodMk
      (Measurable.of_eval fun _ ↦ measurable_const))

theorem subperiodIndividualArmKernel_isMarkov (b : Box) {r : ℝ} (hr : 0 < r) (e₁ e₂ : LabelledEndpoints b)
    (assign : Fin 2 → Equiv.Perm (Fin b.particles)) (j : Fin b.particles × Fin 2) :
    IsMarkovKernel (subperiodIndividualArmKernel b r e₁ e₂ assign j) := by
  refine ⟨fun z ↦ ?_⟩
  exact isProbabilityMeasure_freePinnedPathLaw ⟨1, b.side⟩ hr
    (openArmSingletonEndpoints b ((subperiodHalfAt z j.2).1, (subperiodHalfAt (e₁, e₂) j.2).2)
      ((assign j.2).symm j.1))

/-- Independent pinned trajectories indexed by mark names and arm sides. -/
def subperiodPinnedArmArrayKernel (b : Box) {r : ℝ} (hr : 0 < r) (e₁ e₂ : LabelledEndpoints b)
    (assign : Fin 2 → Equiv.Perm (Fin b.particles)) :
    Kernel (SubperiodTwoHalfRecord b) ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side) := by
  have : ∀ j, IsMarkovKernel (subperiodIndividualArmKernel b r e₁ e₂ assign j) := fun j ↦
    subperiodIndividualArmKernel_isMarkov b hr e₁ e₂ assign j
  exact openArmProductKernel (subperiodIndividualArmKernel b r e₁ e₂ assign)

theorem subperiodPinnedArmArrayKernel_isMarkov (b : Box) {r : ℝ} (hr : 0 < r) (e₁ e₂ : LabelledEndpoints b)
    (assign : Fin 2 → Equiv.Perm (Fin b.particles)) :
    IsMarkovKernel (subperiodPinnedArmArrayKernel b hr e₁ e₂ assign) := by
  have : ∀ j, IsMarkovKernel (subperiodIndividualArmKernel b r e₁ e₂ assign j) := fun j ↦
    subperiodIndividualArmKernel_isMarkov b hr e₁ e₂ assign j
  exact inferInstanceAs (IsMarkovKernel (openArmProductKernel (subperiodIndividualArmKernel b r e₁ e₂ assign)))

private def subperiodAssignedArmIndex {ι : Type*} (assign : Fin 2 → Equiv.Perm ι) : (ι × Fin 2) ≃ (ι ⊕ ι) where
  toFun j := Fin.cases (Sum.inl ((assign 0).symm j.1)) (fun _ : Fin 1 ↦ Sum.inr ((assign 1).symm j.1)) j.2
  invFun := Sum.elim (fun i ↦ (assign 0 i, 0)) (fun i ↦ (assign 1 i, 1))
  left_inv := by
    rintro ⟨i, d⟩
    fin_cases d
    · change (assign 0 ((assign 0).symm i), 0) = (i, 0)
      rw [Equiv.apply_symm_apply]
    · change (assign 1 ((assign 1).symm i), 1) = (i, 1)
      rw [Equiv.apply_symm_apply]
  right_inv := by
    rintro (i | i)
    · change Sum.inl ((assign 0).symm (assign 0 i)) = Sum.inl i
      rw [Equiv.symm_apply_apply]
    · change Sum.inr ((assign 1).symm (assign 1 i)) = Sum.inr i
      rw [Equiv.symm_apply_apply]

/-- The labelled arm pair becomes exactly the independent singleton arm kernel after
reindexing by the two assignment permutations. -/
theorem map_subperiodTwoHalfArmKernel_pinnedArmArray (b : Box) {r : ℝ} (hr : 0 < r)
    (e₁ e₂ : LabelledEndpoints b) (assign : Fin 2 → Equiv.Perm (Fin b.particles)) :
    (subperiodTwoHalfArmKernel b r e₁ e₂).map (subperiodPinnedArmArray b assign) =
      subperiodPinnedArmArrayKernel b hr e₁ e₂ assign := by
  let Single := ConfigurationPath 1 b.side
  let I := Fin b.particles
  let E := subperiodAssignedArmIndex assign
  let R := MeasurableEquiv.piCongrLeft (fun _ : I ⊕ I ↦ Single) E
  let J := (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ I ↦ Single)).symm
  let S := openArmSingletonPathEquiv b
  have hForm : subperiodPinnedArmArray b assign = (R.symm ∘ J) ∘ Prod.map S S := by
    funext p j
    rcases j with ⟨i, d⟩
    fin_cases d <;> rfl
  have hκ₁ := subperiodHalfArmKernel_isMarkov b hr e₁
  have hκ₂ := subperiodHalfArmKernel_isMarkov b hr e₂
  ext z : 1
  rw [Kernel.map_apply _ (measurable_subperiodPinnedArmArray b assign), subperiodTwoHalfArmKernel,
    Kernel.parallelComp_apply, hForm]
  let a := (z.1.1, e₁.2)
  let c := (z.2.1, e₂.2)
  let μ : I ⊕ I → Measure Single := Sum.elim
    (fun i ↦ freePinnedPathLaw ⟨1, b.side⟩ r (openArmSingletonEndpoints b a i))
    (fun i ↦ freePinnedPathLaw ⟨1, b.side⟩ r (openArmSingletonEndpoints b c i))
  have hμ : ∀ i, SigmaFinite (μ i) := by
    rintro (i | i)
    · have := isProbabilityMeasure_freePinnedPathLaw ⟨1, b.side⟩ hr (openArmSingletonEndpoints b a i)
      exact inferInstanceAs (SigmaFinite (freePinnedPathLaw ⟨1, b.side⟩ r (openArmSingletonEndpoints b a i)))
    · have := isProbabilityMeasure_freePinnedPathLaw ⟨1, b.side⟩ hr (openArmSingletonEndpoints b c i)
      exact inferInstanceAs (SigmaFinite (freePinnedPathLaw ⟨1, b.side⟩ r (openArmSingletonEndpoints b c i)))
  have hA := isProbabilityMeasure_freePinnedPathLaw b hr a
  have hB := isProbabilityMeasure_freePinnedPathLaw b hr c
  have hTarget : (subperiodPinnedArmArrayKernel b hr e₁ e₂ assign) z = Measure.pi (fun j ↦ μ (E j)) := by
    change Measure.pi _ = _
    congr 1
    funext j
    rcases j with ⟨i, d⟩
    fin_cases d <;> rfl
  change ((freePinnedPathLaw b r a).prod (freePinnedPathLaw b r c)).map
    ((R.symm ∘ J) ∘ Prod.map S S) = _
  rw [← Measure.map_map (R.symm.measurable.comp J.measurable) (S.measurable.prodMap S.measurable),
    ← Measure.map_prod_map _ _ S.measurable S.measurable,
    map_freePinnedPathLaw_openArmSingletonPathEquiv b hr a,
    map_freePinnedPathLaw_openArmSingletonPathEquiv b hr c, hTarget]
  exact (((measurePreserving_piCongrLeft (α := fun _ : I ⊕ I ↦ Single) μ E).symm R).comp
    (measurePreserving_sumPiEquivProdPi_symm μ)).map_eq

/-- The density on the reindexed arm array is the physical subperiod freezing density. -/
theorem subperiodTwoHalfWeight_eq_subperiodFreezeWeight (b : Box) (v : Interaction) (l r : ℝ)
    (assign : Fin 2 → Equiv.Perm (Fin b.particles)) (q : SubperiodTwoHalfSample b) :
    subperiodTwoHalfWeight b v l r q =
      OpenArmFreezeContext.subperiodFreezeWeight assign (fun _ _ a ↦ a)
        (fun z d ↦ (subperiodHalfAt z d).2) v l r (q.1, subperiodPinnedArmArray b assign q.2) := by
  have hArm (d : Fin 2) : OpenArmFreezeContext.subperiodArmConfiguration d (assign d) (fun _ _ a ↦ a)
      (q.1, subperiodPinnedArmArray b assign q.2) = subperiodHalfAt q.2 d := by
    unfold OpenArmFreezeContext.subperiodArmConfiguration subperiodPinnedArmArray
    simp only [Equiv.symm_apply_apply, MeasurableEquiv.symm_apply_apply]
  rw [OpenArmFreezeContext.subperiodFreezeWeight, hArm, hArm]
  rfl

/-- Extract the outer endpoints, both exterior records, and the paths indexed by mark and side. -/
def fixedTwoCutSubperiodPinnedArmArray (b : Box) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (assign : Fin 2 → Equiv.Perm (Fin b.particles))
    (p : LoopPathSample b) : (LabelledEndpoints b × SubperiodTwoHalfRecord b) ×
      ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side) :=
  let q := fixedTwoCutSubperiodHalfCut b hl hr τ σ p
  ((q.1, q.2.1), subperiodPinnedArmArray b assign q.2.2)

theorem measurable_fixedTwoCutSubperiodPinnedArmArray (b : Box) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (assign : Fin 2 → Equiv.Perm (Fin b.particles)) :
    Measurable (fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ assign) :=
  (measurable_fst.prodMk measurable_snd.fst).prodMk
    ((measurable_subperiodPinnedArmArray b assign).comp measurable_snd.snd) |>.comp
      (measurable_fixedTwoCutSubperiodHalfCut b hl hr τ σ)

private theorem subperiodTwoHalfRecordLaw_sfinite (b : Box) {l : ℝ} (hl : 0 < l) (r : ℝ)
    (e₁ e₂ : LabelledEndpoints b) : SFinite (subperiodTwoHalfRecordLaw b l r e₁ e₂) := by
  have h₁ : IsFiniteMeasure (subperiodHalfRecordLaw b l e₁) := subperiodHalfRecordLaw_isFinite b hl e₁
  have h₂ : IsFiniteMeasure (subperiodHalfRecordLaw b l e₂) := subperiodHalfRecordLaw_isFinite b hl e₂
  unfold subperiodTwoHalfRecordLaw
  exact Measure.prod.instSFinite

/-- The actual fixed two-cut law in singleton arm coordinates is the independent pinned prior
tilted by the physical density used in the freezing law. -/
theorem lintegral_fixedTwoCutLoopMeasure_subperiodPinnedArmArray (b : Box) (v : Interaction) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles))
    (assign : Fin 2 → Equiv.Perm (Fin b.particles))
    {f : (LabelledEndpoints b × SubperiodTwoHalfRecord b) ×
      ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side) → ℝ≥0∞} (hf : Measurable f) :
    let e₁ (e : LabelledEndpoints b) := (e.1, relabelConfiguration b τ e.2)
    let e₂ (e : LabelledEndpoints b) := (e.1, relabelConfiguration b σ e.2)
    (∫⁻ p, f (fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ assign p)
      ∂fixedTwoCutLoopMeasure b v (l + r) τ σ) =
      ∫⁻ e, ∫⁻ q, OpenArmFreezeContext.subperiodFreezeWeight assign (fun _ _ a ↦ a)
          (fun z d ↦ (subperiodHalfAt z d).2) v l r q * f ((e, q.1), q.2)
        ∂subperiodTwoHalfRecordLaw b l r (e₁ e) (e₂ e) ⊗ₘ subperiodPinnedArmArrayKernel b hr (e₁ e) (e₂ e) assign
        ∂EndpointVolume b := by
  intro e₁ e₂
  let A := subperiodPinnedArmArray b assign
  let D (q : LabelledEndpoints b × SubperiodTwoHalfSample b) := ((q.1, q.2.1), A q.2.2)
  have hA := measurable_subperiodPinnedArmArray b assign
  have hD : Measurable D := (measurable_fst.prodMk measurable_snd.fst).prodMk (hA.comp measurable_snd.snd)
  refine (lintegral_fixedTwoCutLoopMeasure_subperiodHalves b v hl hr τ σ (hf.comp hD)).trans ?_
  apply lintegral_congr
  intro e
  let μ := subperiodTwoHalfRecordLaw b l r (e₁ e) (e₂ e)
  let η := subperiodTwoHalfArmKernel b r (e₁ e) (e₂ e)
  let κ := subperiodPinnedArmArrayKernel b hr (e₁ e) (e₂ e) assign
  have hμ : SFinite μ := subperiodTwoHalfRecordLaw_sfinite b hl r (e₁ e) (e₂ e)
  have hη₁ := subperiodHalfArmKernel_isMarkov b hr (e₁ e)
  have hη₂ := subperiodHalfArmKernel_isMarkov b hr (e₂ e)
  have hη : IsMarkovKernel η := by unfold η subperiodTwoHalfArmKernel; infer_instance
  have hMap : (μ ⊗ₘ η).map (Prod.map id A) = μ ⊗ₘ κ := by
    rw [← Measure.compProd_map hA, map_subperiodTwoHalfArmKernel_pinnedArmArray b hr]
  let exterior (z : SubperiodTwoHalfRecord b) (d : Fin 2) := (subperiodHalfAt z d).2
  let W := OpenArmFreezeContext.subperiodFreezeWeight assign (fun _ _ a ↦ a) exterior v l r
  let F (q : SubperiodTwoHalfRecord b × ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side)) :=
    W q * f ((e, q.1), q.2)
  have hExterior : Measurable exterior := Measurable.of_eval fun d ↦ (measurable_subperiodHalfAt d).snd
  have hW : Measurable W := OpenArmFreezeContext.measurable_subperiodFreezeWeight assign (fun _ _ a ↦ a)
    exterior v l r (fun _ ↦ measurable_snd) hExterior
  have hF : Measurable F := hW.mul (hf.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  change _ = ∫⁻ q, F q ∂μ ⊗ₘ κ
  rw [← hMap, lintegral_map hF (measurable_id.prodMap hA)]
  apply lintegral_congr
  intro q
  change subperiodTwoHalfWeight b v l r q * f ((e, q.1), A q.2) = W (q.1, A q.2) * f ((e, q.1), A q.2)
  rw [subperiodTwoHalfWeight_eq_subperiodFreezeWeight b v l r assign]

end
end BoseEinstein
