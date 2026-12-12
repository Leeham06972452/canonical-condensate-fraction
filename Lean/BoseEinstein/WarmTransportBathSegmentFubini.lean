import BoseEinstein.WarmTransportBathSegmentCoordinates

/-! The exposed bath of one proper segment is the one-particle open canonical bath. -/

namespace BoseEinstein.MarkedSegment.WholePeriodOpenSegment

open Set MeasureTheory
open scoped Classical ENNReal

noncomputable section

open private ofReal_interactionKernel from BoseEinstein.OpenCycleBathBound
open private measurable_wholePeriodBathEndpointKernel from BoseEinstein.CanonicalWholePeriodRemovedSegmentFubini

variable {N m : ℕ} (p : WholePeriodOpenSegment N m) (hm : 0 < m)

local notation "C" => p.collection hm

private theorem bathKernel_relabel (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (τ : Equiv.Perm (Fin b.particles)) (X Y : Configuration b) :
    wholePeriodBathEndpointKernel b v t (relabelConfiguration b τ X) (relabelConfiguration b τ Y) =
      wholePeriodBathEndpointKernel b v t X Y := by
  unfold wholePeriodBathEndpointKernel
  rw [← (measurePreserving_relabelConfiguration b τ).lintegral_comp_emb (relabelConfiguration b τ).measurableEmbedding]
  apply lintegral_congr
  intro Z
  simp only [← ofReal_interactionKernel b v ht, interactionKernel_relabel]

private def exposedConfiguration (L : SideLength) {n : ℕ} (e : p.Bath ≃ Fin n) :
    (C).ExposedArray L ≃ᵐ Torus L × Configuration ⟨n, L⟩ :=
  let j := (Equiv.sumCongr (Equiv.refl Unit) e.symm).trans (p.exposedEquiv hm)
  (splitPi j).trans ((MeasurableEquiv.funUnique Unit (Torus L)).prodCongr (MeasurableEquiv.refl _))

private theorem measurePreserving_exposedConfiguration (L : SideLength) {n : ℕ} (e : p.Bath ≃ Fin n) :
    MeasurePreserving (p.exposedConfiguration hm L e)
      (Measure.pi (fun _ ↦ (volume : Measure (Torus L))))
      ((volume : Measure (Torus L)).prod (volume : Measure (Configuration ⟨n, L⟩))) := by
  let μ : Measure (Torus L) := volume
  let j := (Equiv.sumCongr (Equiv.refl Unit) e.symm).trans (p.exposedEquiv hm)
  exact ((measurePreserving_funUnique μ Unit).prod (MeasurePreserving.id _)).comp
    (measurePreserving_splitPi μ j)

private theorem exposedConfiguration_start (L : SideLength) {n : ℕ} (e : p.Bath ≃ Fin n)
    (z : (C).ExposedArray L) :
    (p.exposedConfiguration hm L e z).1 = z (p.exposedEquiv hm (.inl ())) := by
  let j := (Equiv.sumCongr (Equiv.refl Unit) e.symm).trans (p.exposedEquiv hm)
  change ((splitPi j) z).1 () = _
  rw [splitPi_fst_apply]
  rfl

private theorem exposedConfiguration_bath (L : SideLength) {n : ℕ} (e : p.Bath ≃ Fin n)
    (z : (C).ExposedArray L) (j : p.Bath) :
    (p.exposedConfiguration hm L e z).2 (e j) = z (p.exposedEquiv hm (.inr j)) := by
  let J := (Equiv.sumCongr (Equiv.refl Unit) e.symm).trans (p.exposedEquiv hm)
  change ((splitPi J) z).2 (e j) = _
  rw [splitPi_snd_apply]
  simp [J]

set_option maxHeartbeats 1000000 in
/-- Split the exposed volume and contract the marked string. After deleting
its legs the untouched interacting kernel has one coordinate open, from the
segment's terminal pin back to its start pin. -/
theorem lintegral_bathEndpoint_mul_segment_eq_openRoot (L : SideLength) (v : Interaction) {t : ℝ}
    (ht : 0 < t) (n : ℕ) (hn : n = N - (C).starts.card * m) (e : p.Bath ≃ Fin n)
    {g : Torus L → Torus L → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    let B : Box := ⟨n, L⟩
    let j := e p.root
    let τ := e.permCongr (p.bathPerm hm)
    (∫⁻ z : (C).ExposedArray L,
      wholePeriodBathEndpointKernel ⟨N - (C).starts.card * m, L⟩ v t
        ((C).bathEndpoints z).1 ((C).bathEndpoints z).2 *
          g (((C).segmentEndpoints z (p.startLabel hm)).1 0) (((C).segmentEndpoints z (p.startLabel hm)).2 0)
      ∂Measure.pi (fun _ ↦ (volume : Measure (Torus L)))) =
      ∫⁻ x : Torus L, ∫⁻ y : Torus L, openRootDensity B v t j τ y x * g x y := by
  subst n
  intro B j τ
  let a := p.exposedConfiguration hm L e
  let rel := (p.rawBathEquiv hm).trans e
  let J := splitRootConfiguration B j
  let f (z : (C).ExposedArray L) :=
    wholePeriodBathEndpointKernel B v t ((C).bathEndpoints z).1 ((C).bathEndpoints z).2 *
      g (((C).segmentEndpoints z (p.startLabel hm)).1 0) (((C).segmentEndpoints z (p.startLabel hm)).2 0)
  let H (A : Torus L × Configuration B) :=
    let w := J A.2
    wholePeriodBathEndpointKernel B v t A.2 (relabelConfiguration B τ (J.symm (A.1, w.2))) * g A.1 w.1
  have hH : Measurable H :=
    ((measurable_wholePeriodBathEndpointKernel B v t).comp (measurable_snd.prodMk
      ((relabelConfiguration B τ).measurable.comp (J.symm.measurable.comp
        (measurable_fst.prodMk (J.measurable.snd.comp measurable_snd)))))).mul
      (hg.comp (measurable_fst.prodMk (J.measurable.fst.comp measurable_snd)))
  change (∫⁻ z, f z ∂Measure.pi (fun _ ↦ (volume : Measure (Torus L)))) = _
  have hStart (z : (C).ExposedArray L) : ((C).segmentEndpoints z (p.startLabel hm)).1 0 = (a z).1 := by
    rw [p.exposedConfiguration_start hm L e z]
    rfl
  have hEnd (z : (C).ExposedArray L) : ((C).segmentEndpoints z (p.startLabel hm)).2 0 = (J (a z).2).1 := by
    change z ⟨Sum.inl p.root.val, _⟩ = (a z).2 (e p.root)
    rw [p.exposedConfiguration_bath hm L e z p.root]
    rfl
  have hBath₁ (z : (C).ExposedArray L) : ((C).bathEndpoints z).1 = relabelConfiguration B rel (a z).2 := by
    funext i
    simp only [relabelConfiguration_apply]
    change z ⟨Sum.inl ((C).labelSplit (.inl i)), _⟩ = (a z).2 (e (p.rawBathEquiv hm i))
    rw [p.exposedConfiguration_bath hm L e]
    rfl
  have hBath₂ (z : (C).ExposedArray L) : ((C).bathEndpoints z).2 =
      relabelConfiguration B rel (relabelConfiguration B τ (J.symm ((a z).1, (J (a z).2).2))) := by
    funext i
    let u := p.rawBathEquiv hm i
    let u' := p.bathPerm hm u
    change z ⟨Sum.inl (p.closing u.val), _⟩ = _
    have hRel : τ (rel i) = e u' := by simp [rel, τ, u, u']
    simp only [relabelConfiguration_apply, hRel]
    by_cases hk : u' = p.root
    · have hPin : p.closing u.val = p.start := by rw [p.closing_bath_apply hm]; simp [u', hk]
      have hIdx : (⟨Sum.inl (p.closing u.val), (C).bathTerminal_exposed i⟩ : (C).Exposed) =
          p.exposedEquiv hm (.inl ()) := Subtype.ext (congrArg Sum.inl hPin)
      rw [hIdx, hk]
      exact (p.exposedConfiguration_start hm L e z).symm.trans (mergeRootConfiguration_root B j _ _).symm
    · have hPin : p.closing u.val = u'.val := by rw [p.closing_bath_apply hm]; simp [u', hk]
      have hIdx : (⟨Sum.inl (p.closing u.val), (C).bathTerminal_exposed i⟩ : (C).Exposed) =
          p.exposedEquiv hm (.inr u') := Subtype.ext (congrArg Sum.inl hPin)
      have hk' : e u' ≠ j := fun hh ↦ hk (e.injective hh)
      rw [hIdx, ← p.exposedConfiguration_bath hm L e z u']
      simpa only [J, splitRootConfiguration_snd_apply] using
        (mergeRootConfiguration_bath B j (a z).1 (J (a z).2).2 ⟨e u', hk'⟩).symm
  have hF (z : (C).ExposedArray L) : f z = H (a z) := by
    unfold f H
    rw [hStart z, hEnd z, hBath₁ z, hBath₂ z, bathKernel_relabel B v ht]
  calc
    _ = ∫⁻ z, H (a z) ∂Measure.pi (fun _ ↦ (volume : Measure (Torus L))) := lintegral_congr hF
    _ = ∫⁻ A, H A ∂(volume : Measure (Torus L)).prod (volume : Measure (Configuration B)) :=
      (p.measurePreserving_exposedConfiguration hm L e).lintegral_comp hH
    _ = ∫⁻ x : Torus L, ∫⁻ y : Torus L, openRootDensity B v t j τ y x * g x y := by
      rw [lintegral_prod H hH.aemeasurable]
      apply lintegral_congr
      intro x
      rw [← (measurePreserving_splitRootConfiguration B j).symm J |>.lintegral_comp_emb J.symm.measurableEmbedding]
      let F (u : Torus L × BathConfiguration B j) := H (x, J.symm u)
      have hF' : Measurable F := hH.comp (measurable_const.prodMk J.symm.measurable)
      change (∫⁻ u, F u ∂(volume : Measure (Torus L)).prod (volume : Measure (BathConfiguration B j))) = _
      rw [lintegral_prod F hF'.aemeasurable]
      apply lintegral_congr
      intro y
      let W (w : Configuration B × BathConfiguration B j) := ENNReal.ofReal (openRootPair B v t j τ w.1 w.2 y x)
      have hW : Measurable W := by
        unfold W openRootPair
        exact (((measurable_interactionKernel B v t).comp (measurable_fst.prodMk
          (J.symm.measurable.comp (measurable_const.prodMk measurable_snd)))).mul
          ((measurable_interactionKernel B v t).comp (measurable_fst.prodMk
          ((relabelConfiguration B τ).measurable.comp
            (J.symm.measurable.comp (measurable_const.prodMk measurable_snd)))))).ennreal_ofReal
      have hPoint (Y : BathConfiguration B j) : F (y, Y) =
          (∫⁻ X, W (X, Y)) * g x y := by
        unfold F H
        rw [MeasurableEquiv.apply_symm_apply]
        change wholePeriodBathEndpointKernel B v t (J.symm (y, Y))
          (relabelConfiguration B τ (J.symm (x, Y))) * g x y = _
        congr 1
        unfold wholePeriodBathEndpointKernel
        apply lintegral_congr
        intro X
        change _ = ENNReal.ofReal (interactionKernel B v t (X, J.symm (y, Y)) *
          interactionKernel B v t (X, relabelConfiguration B τ (J.symm (x, Y))))
        rw [ENNReal.ofReal_mul (interactionKernel_nonneg B v t _), ofReal_interactionKernel B v ht,
          ofReal_interactionKernel B v ht]
      simp_rw [hPoint]
      have hMeas : Measurable (fun Y : BathConfiguration B j ↦ ∫⁻ X : Configuration B, W (X, Y)) := hW.lintegral_prod_left'
      have hSwap : Measurable (fun q : BathConfiguration B j × Configuration B ↦ W (q.2, q.1)) :=
        hW.comp measurable_swap
      rw [lintegral_mul_const _ hMeas, lintegral_lintegral_swap hSwap.aemeasurable]
      rfl

end
end BoseEinstein.MarkedSegment.WholePeriodOpenSegment
