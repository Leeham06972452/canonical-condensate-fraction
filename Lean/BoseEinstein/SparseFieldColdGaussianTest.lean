import BoseEinstein.SparseFieldColdOneBodyCut

/-! # Free Gaussian tests of the centered marked cut -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal

open private measurable_wholePeriodInteractingFieldKernel from BoseEinstein.SparseFieldTiltedStationarity

noncomputable section

set_option maxHeartbeats 1500000 in
/-- Replace both one-particle field bridges by free heat kernels with
the same Kato factor. -/
theorem staticFieldCenteredFreeTest_singleton_le_heat (L : SideLength) {l : ℝ}
    {w : Torus L → ℝ} (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hHeat : ∀ x y, wholePeriodOneParticleFieldKernel L l w (x, y) ≤ c * freeTorusHeatKernel L l x y)
    (f : Torus L → ℝ≥0∞) (e : LabelledEndpoints ⟨1, L⟩) :
    staticFieldCenteredFreeTest ⟨1, L⟩ l w (fun Q ↦ f (Q 0)) e ≤
      (c * c) * ∫⁻ x : Torus L, f x * freeTorusHeatKernel L l (e.1 0) x * freeTorusHeatKernel L l x (e.2 0) := by
  let g := freeTorusHeatKernel L l
  let K := wholePeriodOneParticleFieldKernel L l w
  let H (x : Torus L) := f x * K (e.1 0, x) * K (x, e.2 0)
  let G (x : Torus L) := f x * g (e.1 0) x * g x (e.2 0)
  have hSingle (p : LabelledEndpoints ⟨1, L⟩) :
      wholePeriodFreeFieldKernel ⟨1, L⟩ l w p = K (p.1 0, p.2 0) := by
    change wholePeriodFreeFieldKernel ⟨1, L⟩ l w p =
      wholePeriodFreeFieldKernel ⟨1, L⟩ l w (fun _ ↦ p.1 0, fun _ ↦ p.2 0)
    congr 1
    exact Prod.ext (funext fun i ↦ congrArg p.1 (Subsingleton.elim i 0))
      (funext fun i ↦ congrArg p.2 (Subsingleton.elim i 0))
  calc
    _ = ∫⁻ Q : Configuration ⟨1, L⟩, H (Q 0) := by
      unfold staticFieldCenteredFreeTest
      apply lintegral_congr
      intro Q
      rw [hSingle (e.1, Q), hSingle (Q, e.2)]
    _ = ∫⁻ x, H x := (measurePreserving_singletonConfiguration_apply ⟨1, L⟩).lintegral_comp_emb
      (MeasurableEquiv.funUnique (Fin 1) (Torus L)).measurableEmbedding H
    _ ≤ ∫⁻ x, (c * c) * G x := by
      apply lintegral_mono
      intro x
      exact (mul_le_mul' (mul_le_mul' le_rfl (hHeat (e.1 0) x)) (hHeat x (e.2 0))).trans_eq
        (by dsimp only [G, g]; ac_rfl)
    _ = _ := lintegral_const_mul' _ G (ENNReal.mul_ne_top hc hc)

/-- The mixed bath/full pairing tested by the free one-body Gaussian at
the center of the marked subperiod, averaged over physical permutations. -/
def staticFieldColdOneBodyPairing (b : Box) (v : Interaction) (T : Temperature)
    {m : ℕ} (split : Fin m ⊕ Fin 1 ≃ Fin b.particles) (l : ℝ) (w : Torus b.side → ℝ)
    (x : Torus b.side) : ℝ≥0∞ :=
  let j := split (.inr 0)
  let E := splitLoopEndpoints b split
  ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) *
    ∑ σ : Equiv.Perm (Fin b.particles), ∫⁻ e,
      wholePeriodInteractingFieldKernel (b.withParticles m) v (l + l) w (E e).1 *
        freeTorusHeatKernel b.side l (e.1 j) x * freeTorusHeatKernel b.side l x (e.2 j) *
        wholePeriodInteractingFieldKernel b v (T.val⁻¹ - 2 * l) w
          (e.1, relabelConfiguration b σ e.2) ∂EndpointVolume b

set_option maxHeartbeats 1500000 in
private theorem measurable_staticFieldColdOneBodyPairing_integrand
    (b : Box) (v : Interaction) (T : Temperature) {m : ℕ}
    (split : Fin m ⊕ Fin 1 ≃ Fin b.particles) (l : ℝ) {w : Torus b.side → ℝ} (hw : Measurable w)
    (σ : Equiv.Perm (Fin b.particles)) :
    Measurable (fun p : Torus b.side × LabelledEndpoints b ↦
      wholePeriodInteractingFieldKernel (b.withParticles m) v (l + l) w (splitLoopEndpoints b split p.2).1 *
        freeTorusHeatKernel b.side l (p.2.1 (split (.inr 0))) p.1 *
        freeTorusHeatKernel b.side l p.1 (p.2.2 (split (.inr 0))) *
        wholePeriodInteractingFieldKernel b v (T.val⁻¹ - 2 * l) w
          (p.2.1, relabelConfiguration b σ p.2.2)) := by
  have hg := measurable_freeTorusHeatKernel b.side l
  have h₁ := measurable_wholePeriodInteractingFieldKernel (b.withParticles m) v hw (l + l)
  have h₂ := measurable_wholePeriodInteractingFieldKernel b v hw (T.val⁻¹ - 2 * l)
  let Z := Torus b.side × LabelledEndpoints b
  let E := splitLoopEndpoints b split
  let j := split (.inr 0)
  have hBath : Measurable (fun p : Z ↦ (E p.2).1) :=
    measurable_fst.comp (E.measurable.comp measurable_snd)
  have hLeft : Measurable (fun p : Z ↦ (p.2.1 j, p.1)) :=
    ((measurable_pi_apply j).comp measurable_snd.fst).prodMk measurable_fst
  have hRight : Measurable (fun p : Z ↦ (p.1, p.2.2 j)) :=
    measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd.snd)
  have hFull : Measurable (fun p : Z ↦ (p.2.1, relabelConfiguration b σ p.2.2)) :=
    measurable_snd.fst.prodMk ((relabelConfiguration b σ).measurable.comp measurable_snd.snd)
  exact ((((h₁.comp hBath).mul (hg.comp hLeft)).mul (hg.comp hRight)).mul (h₂.comp hFull))

theorem measurable_staticFieldColdOneBodyPairing (b : Box) (v : Interaction) (T : Temperature)
    {m : ℕ} (split : Fin m ⊕ Fin 1 ≃ Fin b.particles) (l : ℝ)
    {w : Torus b.side → ℝ} (hw : Measurable w) :
    Measurable (staticFieldColdOneBodyPairing b v T split l w) := by
  unfold staticFieldColdOneBodyPairing
  exact (Finset.measurable_fun_sum _ fun σ _ ↦
    (measurable_staticFieldColdOneBodyPairing_integrand b v T split l hw σ).lintegral_prod_right').const_mul _

private theorem lintegral_weightedGaussian_swap {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    (ν : Measure X) (μ : Measure E) [SigmaFinite ν] [SigmaFinite μ]
    {f : X → ℝ≥0∞} (hf : Measurable f) {J : X → E → ℝ≥0∞}
    (hJ : Measurable (Function.uncurry J)) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    (∫⁻ e, c * (∫⁻ x, f x * J x e ∂ν) ∂μ) = c * ∫⁻ x, f x * (∫⁻ e, J x e ∂μ) ∂ν := by
  rw [lintegral_const_mul' _ _ hc]
  congr 1
  have hF : Measurable (fun p : E × X ↦ f p.2 * J p.2 p.1) :=
    (hf.comp measurable_snd).mul (hJ.comp measurable_swap)
  rw [lintegral_lintegral_swap hF.aemeasurable]
  exact lintegral_congr (fun x ↦ lintegral_const_mul _ (hJ.comp measurable_prodMk_left))

set_option maxHeartbeats 2200000 in
theorem lintegral_canonicalStaticFieldCutOneBodyDensity_le_coldPairing
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {m : ℕ} (split : Fin m ⊕ Fin 1 ≃ Fin b.particles)
    {l : ℝ} (hl : 0 < l) (hShort : l < T.val⁻¹ / 2) {w : Torus b.side → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hHeat : ∀ x y, wholePeriodOneParticleFieldKernel b.side l w (x, y) ≤
      c * freeTorusHeatKernel b.side l x y) {f : Torus b.side → ℝ≥0∞} (hf : Measurable f) :
    let Y := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    (∫⁻ x, f x * canonicalStaticFieldCutOneBodyDensity b v T w (-1) x) ≤
      ∫⁻ x, f x * ((b.particles : ℝ≥0∞) * Y⁻¹ * (c * c) *
        staticFieldColdOneBodyPairing b v T split l w x) := by
  intro Y
  let A := b.withParticles m
  let B : Box := ⟨1, b.side⟩
  let E := splitLoopEndpoints b split
  let j := split (.inr 0)
  let μ := EndpointVolume b
  let g := freeTorusHeatKernel b.side l
  let a := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
  let P := Equiv.Perm (Fin b.particles)
  let K (e : LabelledEndpoints b) := wholePeriodInteractingFieldKernel A v (l + l) w (E e).1
  let D (σ : P) (e : LabelledEndpoints b) := wholePeriodInteractingFieldKernel b v (T.val⁻¹ - 2 * l) w
    (e.1, relabelConfiguration b σ e.2)
  let J (σ : P) (x : Torus b.side) (e : LabelledEndpoints b) :=
    K e * g (e.1 j) x * g x (e.2 j) * D σ e
  have hJ (σ : P) : Measurable (Function.uncurry (J σ)) :=
    measurable_staticFieldColdOneBodyPairing_integrand b v T split l hw σ
  have hJ' (σ : P) : Measurable (fun x ↦ f x * ∫⁻ e, J σ x e ∂μ) := by
    have h := hf.mul ((hJ σ).lintegral_prod_right' (ν := μ))
    convert h using 1
    funext x
    rfl
  have hg := measurable_freeTorusHeatKernel b.side l
  let s (Q : Configuration B) := f (Q 0)
  have hs : Measurable s := hf.comp (measurable_pi_apply (0 : Fin 1))
  have hRemove := lintegral_canonicalStaticFieldTiltedCut_le_markedSubperiod b v T hZ split hl hShort hw hC hs
  simp only [s, splitCycleConfiguration_snd, restrictConfiguration] at hRemove
  change (∫⁻ p, f (p.2.1.1 j) ∂canonicalStaticFieldTiltedLaw b v T w (-1)) ≤
    (Y⁻¹ * a) * ∑ σ : P, ∫⁻ e, K e * staticFieldCenteredFreeTest B l w s (E e).2 * D σ e ∂μ at hRemove
  rw [lintegral_canonicalStaticFieldTiltedCut_oneBody_eq_mul_root b v T hZ hw hC j hf]
  calc
    _ ≤ (b.particles : ℝ≥0∞) * ((Y⁻¹ * a) *
        ∑ σ : P, ∫⁻ e, K e * staticFieldCenteredFreeTest B l w s (E e).2 * D σ e ∂μ) :=
      mul_le_mul' le_rfl hRemove
    _ ≤ (b.particles : ℝ≥0∞) * ((Y⁻¹ * a) *
        ∑ σ : P, (c * c) * ∫⁻ x, f x * (∫⁻ e, J σ x e ∂μ)) := by
      apply mul_le_mul' le_rfl (mul_le_mul' le_rfl _)
      apply Finset.sum_le_sum
      intro σ _
      let G (e : LabelledEndpoints b) (x : Torus b.side) := f x * J σ x e
      calc
        _ ≤ ∫⁻ e, (c * c) * (∫⁻ x, G e x) ∂μ := by
          apply lintegral_mono
          intro e
          let H (x : Torus b.side) := f x * g (e.1 j) x * g x (e.2 j)
          have hLeft : Measurable (fun x : Torus b.side ↦ (e.1 j, x)) :=
            measurable_const.prodMk measurable_id
          have hRight : Measurable (fun x : Torus b.side ↦ (x, e.2 j)) :=
            measurable_id.prodMk measurable_const
          have hH : Measurable H := by
            have h := (hf.mul (hg.comp hLeft)).mul (hg.comp hRight)
            convert h using 1
            funext x
            rfl
          have h := staticFieldCenteredFreeTest_singleton_le_heat b.side c hc hHeat f (E e).2
          have h₁ : (E e).2.1 0 = e.1 j := by
            simp only [E, splitLoopEndpoints_snd, restrictEndpoints, restrictConfiguration, Function.comp_apply, j]
          have h₂ : (E e).2.2 0 = e.2 j := by
            simp only [E, splitLoopEndpoints_snd, restrictEndpoints, restrictConfiguration, Function.comp_apply, j]
          rw [h₁, h₂] at h
          have hBound : staticFieldCenteredFreeTest B l w s (E e).2 ≤ (c * c) * ∫⁻ x, H x := h
          refine (mul_le_mul' (mul_le_mul' le_rfl hBound) le_rfl).trans_eq ?_
          have hStep : (∫⁻ x, G e x) = (K e * D σ e) * ∫⁻ x, H x := by
            rw [← lintegral_const_mul _ hH]
            apply lintegral_congr
            intro x
            dsimp only [G, J, H]
            ac_rfl
          change K e * ((c * c) * ∫⁻ x, H x) * D σ e = (c * c) * ∫⁻ x, G e x
          rw [hStep]
          ac_rfl
        _ = _ := lintegral_weightedGaussian_swap volume μ hf (hJ σ) (ENNReal.mul_ne_top hc hc)
    _ = _ := by
      rw [← Finset.mul_sum, ← lintegral_finsetSum _ (fun σ _ ↦ hJ' σ)]
      let M : ℝ≥0∞ := (b.particles : ℝ≥0∞) * Y⁻¹ * (c * c) * a
      have hM : (∫⁻ x, f x * ((b.particles : ℝ≥0∞) * Y⁻¹ * (c * c) *
          staticFieldColdOneBodyPairing b v T split l w x)) =
          M * ∫⁻ x, ∑ σ : P, f x * ∫⁻ e, J σ x e ∂μ := by
        rw [← lintegral_const_mul M (Finset.measurable_fun_sum _ (fun σ _ ↦ hJ' σ))]
        apply lintegral_congr
        intro x
        unfold staticFieldColdOneBodyPairing
        rw [← Finset.mul_sum]
        dsimp only [M, a, P, J, j, K, D, E, A, g]
        ac_rfl
      rw [hM]
      dsimp only [M]
      ac_rfl

end
end BoseEinstein
