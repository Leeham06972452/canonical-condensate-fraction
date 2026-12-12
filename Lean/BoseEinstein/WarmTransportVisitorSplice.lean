import BoseEinstein.WarmTransportVisitorLegKernel
import BoseEinstein.WarmTransportBathKernelSum
import BoseEinstein.SparseFieldWholePeriodRemoval

/-! The open and closed baths after excising an elementary leg. -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private wholePeriodSplicePermutation_inl wholePeriodSplicePermutation_inr
  from BoseEinstein.SparseFieldWholePeriodRemoval
open private ofReal_interactionKernel from BoseEinstein.OpenCycleBathBound

noncomputable section

private theorem identification_singleTorus (L : SideLength) :
    MeasurePreserving (fun x : Torus L ↦ fun _ : Fin 1 ↦ x) volume (volume : Measure (Configuration ⟨1, L⟩)) :=
  (volume_preserving_funUnique (Fin 1) (Torus L)).symm (MeasurableEquiv.funUnique (Fin 1) (Torus L))

private theorem lintegral_bathEndpointKernel_openRoot (A : Box) (v : Interaction) {t : ℝ}
    (ht : 0 < t) (root : Fin A.particles) (τ : Equiv.Perm (Fin A.particles)) (x y : Torus A.side) :
    let J := splitRootConfiguration A root
    (∫⁻ Y : BathConfiguration A root, wholePeriodBathEndpointKernel A v t (J.symm (y, Y))
      (relabelConfiguration A τ (J.symm (x, Y)))) = openRootDensity A v t root τ y x := by
  intro J
  let W (w : Configuration A × BathConfiguration A root) :=
    ENNReal.ofReal (openRootPair A v t root τ w.1 w.2 y x)
  have hW : Measurable W := by
    unfold W openRootPair
    exact (((measurable_interactionKernel A v t).comp (measurable_fst.prodMk
      (J.symm.measurable.comp (measurable_const.prodMk measurable_snd)))).mul
      ((measurable_interactionKernel A v t).comp (measurable_fst.prodMk
        ((relabelConfiguration A τ).measurable.comp
          (J.symm.measurable.comp (measurable_const.prodMk measurable_snd)))))).ennreal_ofReal
  have hSwap : Measurable (fun q : BathConfiguration A root × Configuration A ↦ W (q.2, q.1)) :=
    hW.comp measurable_swap
  calc
    _ = ∫⁻ Y : BathConfiguration A root, ∫⁻ X : Configuration A, W (X, Y) := by
      apply lintegral_congr
      intro Y
      unfold wholePeriodBathEndpointKernel
      apply lintegral_congr
      intro X
      change _ = ENNReal.ofReal (interactionKernel A v t (X, J.symm (y, Y)) *
        interactionKernel A v t (X, relabelConfiguration A τ (J.symm (x, Y))))
      rw [ENNReal.ofReal_mul (interactionKernel_nonneg A v t _), ofReal_interactionKernel A v ht,
        ofReal_interactionKernel A v ht]
    _ = _ := lintegral_lintegral_swap hSwap.aemeasurable

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Deleting a proper leg leaves one open bath coordinate. -/
theorem lintegral_warmVisitorLeg_splice_eq_openRoot
    (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t) {m : ℕ} (e : Fin m ⊕ Fin 1 ≃ Fin b.particles)
    (τ : Equiv.Perm (Fin m)) (root : Fin m) {g : Torus b.side → Torus b.side → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    let A := b.withParticles m
    let E := splitCycleConfiguration b e
    let i := e (.inr 0)
    let σ := wholePeriodSplicePermutation (k := 0) e τ root
    (∫⁻ Y : Configuration b, wholePeriodBathEndpointKernel A v t (E Y).1 (E (relabelConfiguration b σ Y)).1 *
      g (Y i) (Y (σ i))) =
      ∫⁻ x : Torus b.side, ∫⁻ y : Torus b.side, openRootDensity A v t root τ y x * g x y := by
  intro A E i σ
  let D := b.withParticles 1
  let J := splitRootConfiguration A root
  let K := wholePeriodBathEndpointKernel A v t
  let F (q : Configuration A × Configuration D) :=
    K q.1 (relabelConfiguration A τ (J.symm (q.2 0, (J q.1).2))) * g (q.2 0) ((J q.1).1)
  have hE := measurePreserving_splitCycleConfiguration b e
  have hRel (Y : Configuration b) :
      (E (relabelConfiguration b σ Y)).1 = relabelConfiguration A τ (J.symm ((E Y).2 0, (J (E Y).1).2)) := by
    funext j
    simp only [E, splitCycleConfiguration_fst, restrictConfiguration, Function.comp_apply, relabelConfiguration_apply]
    rw [show σ (e (.inl j)) = if τ j = root then i else e (.inl (τ j)) from
      wholePeriodSplicePermutation_inl e τ root j]
    split_ifs with h
    · rw [h, mergeRootConfiguration_root]
      simp only [splitCycleConfiguration_snd, restrictConfiguration, Function.comp_apply, i]
    · let Z : Configuration A := fun a ↦ Y (e (.inl a))
      change Z (τ j) = (splitRootConfiguration A root).symm
        ((E Y).2 0, (splitRootConfiguration A root Z).2) (τ j)
      exact (mergeRootConfiguration_bath A root ((E Y).2 0)
        (splitRootConfiguration A root Z).2 ⟨τ j, h⟩).symm
  have hi : σ i = e (.inl root) := by
    rw [show σ i = if finRotate 1 0 = 0 then e (.inl root) else e (.inr (finRotate 1 0)) from
      wholePeriodSplicePermutation_inr e τ root 0, ite_eq_left (Subsingleton.elim _ _)]
  have hF0 (Y : Configuration b) :
      K (E Y).1 (E (relabelConfiguration b σ Y)).1 * g (Y i) (Y (σ i)) = F (E Y) := by
    rw [hRel, hi]
    simp only [F, E, J, splitRootConfiguration_fst, splitCycleConfiguration_fst, splitCycleConfiguration_snd,
      restrictConfiguration, Function.comp_apply, i]
  let H (q : Torus b.side × Configuration A) :=
    K q.2 (relabelConfiguration A τ (J.symm (q.1, (J q.2).2))) * g q.1 ((J q.2).1)
  have hK : Measurable (Function.uncurry K) := by
    let F₀ := bridgeEndpointKernel A t (interactionPathWeight A v t)
    have hF₀ : Measurable F₀ := measurable_bridgeEndpointKernel A t (measurable_interactionPathWeight A v t)
    exact ((hF₀.comp (measurable_snd.prodMk measurable_fst.fst)).mul
      (hF₀.comp (measurable_snd.prodMk measurable_fst.snd))).lintegral_prod_right'
  have hH : Measurable H :=
    (hK.comp (measurable_snd.prodMk ((relabelConfiguration A τ).measurable.comp
      (J.symm.measurable.comp (measurable_fst.prodMk (J.measurable.snd.comp measurable_snd)))))).mul
      (hg.comp (measurable_fst.prodMk (J.measurable.fst.comp measurable_snd)))
  let f (q : Configuration A × Configuration D) := (q.2 0, q.1)
  have hMP : MeasurePreserving f (volume.prod volume) (volume.prod volume) :=
    ((volume_preserving_funUnique (Fin 1) (Torus b.side)).prod (MeasurePreserving.id _)).comp
      Measure.measurePreserving_swap
  calc
    _ = ∫⁻ Y : Configuration b, F (E Y) := lintegral_congr hF0
    _ = ∫⁻ q, F q ∂(volume : Measure (Configuration A)).prod (volume : Measure (Configuration D)) :=
      hE.lintegral_comp_emb E.measurableEmbedding F
    _ = ∫⁻ q, H q ∂(volume : Measure (Torus b.side)).prod (volume : Measure (Configuration A)) :=
      hMP.lintegral_comp hH
    _ = _ := by
      rw [lintegral_prod H hH.aemeasurable]
      apply lintegral_congr
      intro x
      let R (q : Torus b.side × BathConfiguration A root) := H (x, J.symm q)
      have hR : Measurable R := hH.comp (measurable_const.prodMk J.symm.measurable)
      change (∫⁻ q : Configuration A, H (x, q)) = _
      rw [show (∫⁻ q : Configuration A, H (x, q)) =
        ∫⁻ q, R q ∂(volume : Measure (Torus b.side)).prod (volume : Measure (BathConfiguration A root))
        from (measurePreserving_splitRootConfiguration A root).symm.lintegral_comp
          (hH.comp measurable_prodMk_left) |>.symm, lintegral_prod R hR.aemeasurable]
      apply lintegral_congr
      intro y
      have hPt (U : BathConfiguration A root) :
          R (y, U) = K (J.symm (y, U)) (relabelConfiguration A τ (J.symm (x, U))) * g x y := by
        unfold R H
        rw [J.apply_symm_apply]
      simp_rw [hPt]
      let V (U : BathConfiguration A root) :=
        (J.symm (y, U), relabelConfiguration A τ (J.symm (x, U)))
      have hV : Measurable V :=
        (J.symm.measurable.comp (measurable_const.prodMk measurable_id)).prodMk
          ((relabelConfiguration A τ).measurable.comp
            (J.symm.measurable.comp (measurable_const.prodMk measurable_id)))
      have hSect : Measurable (Function.uncurry K ∘ V) := hK.comp hV
      change (∫⁻ U, (Function.uncurry K ∘ V) U * g x y) = _
      rw [lintegral_mul_const _ hSect]
      exact congrArg (fun z ↦ z * g x y) (lintegral_bathEndpointKernel_openRoot A v ht root τ x y)

set_option maxHeartbeats 1450000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a fixed-point leg, deletion leaves the exact closed bath mass and
the free leg kernel evaluated at its identical outer endpoints. -/
theorem lintegral_warmVisitorLeg_fixed_eq_closed
    (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t) {m : ℕ} (e : Fin m ⊕ Fin 1 ≃ Fin b.particles)
    (τ : Equiv.Perm (Fin m)) {g : Torus b.side → Torus b.side → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    let A := b.withParticles m
    let E := splitCycleConfiguration b e
    let i := e (.inr 0)
    let σ := loopPermutationOfBlocks e τ 1
    (∫⁻ Y : Configuration b, wholePeriodBathEndpointKernel A v t (E Y).1 (E (relabelConfiguration b σ Y)).1 *
      g (Y i) (Y (σ i))) =
      fixedPermutationLoopMeasure A v t τ univ * ∫⁻ x : Torus b.side, g x x := by
  intro A E i σ
  let D := b.withParticles 1
  let K (Y : Configuration A) := wholePeriodBathEndpointKernel A v t Y (relabelConfiguration A τ Y)
  let G (X : Configuration D) := g (X 0) (X 0)
  have hE := measurePreserving_splitCycleConfiguration b e
  have hRel (Y : Configuration b) :
      (E (relabelConfiguration b σ Y)).1 = relabelConfiguration A τ (E Y).1 := by
    funext j
    simp only [E, splitCycleConfiguration_fst, restrictConfiguration, Function.comp_apply, relabelConfiguration_apply]
    rw [loopPermutationOfBlocks_apply_inl]
  have hi : σ i = i := loopPermutationOfBlocks_apply_inr e τ 1 0
  have hPins : Measurable (fun X : Configuration D ↦ (X 0, X 0)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 0)
  have hG : Measurable G := hg.comp hPins
  let H := bridgeEndpointKernel A t (interactionPathWeight A v t)
  let W (p : LabelledEndpoints A) := H p * H (p.1, relabelConfiguration A τ p.2)
  have hH : Measurable H := measurable_bridgeEndpointKernel A t (measurable_interactionPathWeight A v t)
  have hW : Measurable W := hH.mul (hH.comp (measurable_fst.prodMk ((relabelConfiguration A τ).measurable.comp measurable_snd)))
  have hK : Measurable K := (hW.comp measurable_swap).lintegral_prod_right'
  have hBath : (∫⁻ Y, K Y) = fixedPermutationLoopMeasure A v t τ univ := by
    rw [fixedPermutationLoopMeasure_univ A v ht τ,
      ofReal_integral_eq_lintegral_ofReal (integrable_permutationLoopPair A v ht τ)
        (ae_of_all _ fun p ↦ mul_nonneg (interactionKernel_nonneg A v t _) (interactionKernel_nonneg A v t _))]
    have hEq (p : LabelledEndpoints A) : ENNReal.ofReal (permutationLoopPair A v t τ p) = W p := by
      unfold W permutationLoopPair H
      rw [ENNReal.ofReal_mul (interactionKernel_nonneg A v t _), ofReal_interactionKernel A v ht,
        ofReal_interactionKernel A v ht]
    simp_rw [hEq]
    exact (lintegral_prod_symm' W hW).symm
  calc
    _ = ∫⁻ Y, K (E Y).1 * G (E Y).2 := by
      apply lintegral_congr
      intro Y
      rw [hRel, hi]
      simp only [K, G, E, splitCycleConfiguration_snd, restrictConfiguration, Function.comp_apply, i]
    _ = ∫⁻ q : Configuration A × Configuration D, K q.1 * G q.2 ∂volume.prod volume :=
      hE.lintegral_comp_emb E.measurableEmbedding (fun q ↦ K q.1 * G q.2)
    _ = _ := by
      rw [lintegral_prod_mul hK.aemeasurable hG.aemeasurable, hBath]
      exact congrArg (fun a ↦ fixedPermutationLoopMeasure A v t τ univ * a)
        ((identification_singleTorus b.side).lintegral_comp hG).symm

end
end BoseEinstein
