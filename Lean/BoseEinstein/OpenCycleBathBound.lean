import BoseEinstein.CanonicalLoopLaw
import BoseEinstein.FreeOpenCycleMeasure
import BoseEinstein.OpenCycleMagnitude
import BoseEinstein.OpenRootCoordinates

/-!
# Removing the open cycle from the permutation trace

The bath preserves its interaction weight when the cycle is removed.
The discarded cycle is bounded by an open free chain, whose mass is the
volume. This leaves the closed bath integral with its inherited permutation.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem ofReal_interactionKernel (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (p : LabelledEndpoints b) :
    ENNReal.ofReal (interactionKernel b v t p) =
      bridgeEndpointKernel b t (interactionPathWeight b v t) p := by
  obtain ⟨C, hC, h⟩ := bridgeEndpointKernel_bounded b ht (interactionPathWeight_le_one b v ht.le)
  exact ENNReal.ofReal_toReal ((h p).trans_lt hC.lt_top).ne

set_option maxHeartbeats 450000 in
theorem openRootPair_le_splitCycle (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (root : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) {m n : ℕ}
    (e : Fin m ⊕ Fin (n + 1) ≃ Fin b.particles) (hr : e (.inr 0) = root)
    (τ : Equiv.Perm (Fin m))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i)))
    (hc : ∀ i, σ (e (.inr i)) = e (.inr (finRotate (n + 1) i)))
    (X : Configuration b) (Y : BathConfiguration b root) (x y : Torus b.side) :
    let p := (splitCycleConfiguration b e X, splitOpenCycleConfiguration b root e hr Y)
    ENNReal.ofReal (openRootPair b v t root σ X Y x y) ≤
      ENNReal.ofReal (permutationLoopPair (b.withParticles m) v t τ (p.1.1, p.2.1)) *
        freeOpenCycleWeight b.side t n p.1.2 p.2.2 x y := by
  let A := b.withParticles m
  let B := b.withParticles (n + 1)
  let M := splitCycleConfiguration b e X
  let N := splitOpenCycleConfiguration b root e hr Y
  let a₁ (i : Fin m) := e (.inl i)
  let a₂ (i : Fin (n + 1)) := e (.inr i)
  let U (z : Torus b.side) := (splitRootConfiguration b root).symm (z, Y)
  let K (b₀ : Box) := bridgeEndpointKernel b₀ t (interactionPathWeight b₀ v t)
  let C (z : Torus b.side) := Fin.cons (α := fun _ : Fin (n + 1) ↦ Torus b.side) z N.2
  have hL (z : Torus b.side) : restrictConfiguration b a₁ (U z) = N.1 :=
    restrictConfiguration_mergeRoot_inl b root e hr Y z
  have hR (z : Torus b.side) : restrictConfiguration b a₂ (U z) = C z :=
    restrictConfiguration_mergeRoot_inr b root e hr Y z
  have h₁ := bridgeEndpointKernel_interaction_le_bath_mul_free b e v ht.le (X, U x)
  have h₂ := bridgeEndpointKernel_interaction_le_bath_mul_free b e v ht.le (X, relabelConfiguration b σ (U y))
  change K b (X, U x) ≤ K A (restrictConfiguration b a₁ X, restrictConfiguration b a₁ (U x)) *
    freeEndpointKernel B t (restrictConfiguration b a₂ X, restrictConfiguration b a₂ (U x)) at h₁
  change K b (X, relabelConfiguration b σ (U y)) ≤
    K A (restrictConfiguration b a₁ X, restrictConfiguration b a₁ (relabelConfiguration b σ (U y))) *
      freeEndpointKernel B t (restrictConfiguration b a₂ X,
        restrictConfiguration b a₂ (relabelConfiguration b σ (U y))) at h₂
  have hM₁ : M.1 = restrictConfiguration b a₁ X := splitCycleConfiguration_fst b e X
  have hM₂ : M.2 = restrictConfiguration b a₂ X := splitCycleConfiguration_snd b e X
  rw [← hM₁, ← hM₂, hL, hR] at h₁
  rw [← hM₁, ← hM₂, restrictConfiguration_relabel b a₁ σ τ hb,
    restrictConfiguration_relabel b a₂ σ (finRotate (n + 1)) hc, hL, hR] at h₂
  change ENNReal.ofReal (openRootPair b v t root σ X Y x y) ≤
    ENNReal.ofReal (permutationLoopPair A v t τ (M.1, N.1)) * freeOpenCycleWeight b.side t n M.2 N.2 x y
  calc
    _ = K b (X, U x) * K b (X, relabelConfiguration b σ (U y)) := by
      rw [openRootPair, ENNReal.ofReal_mul (interactionKernel_nonneg b v t _),
        ofReal_interactionKernel b v ht, ofReal_interactionKernel b v ht]
    _ ≤ (K A (M.1, N.1) * freeEndpointKernel B t (M.2, C x)) *
        (K A (M.1, relabelConfiguration A τ N.1) *
          freeEndpointKernel B t (M.2, relabelConfiguration B (finRotate (n + 1)) (C y))) :=
      mul_le_mul' h₁ h₂
    _ = _ := by
      rw [mul_mul_mul_comm, freeEndpointKernel, freeEndpointKernel,
        bridgeEndpointKernel_const_one_eq_prod, bridgeEndpointKernel_const_one_eq_prod,
        ← Finset.prod_mul_distrib, permutationLoopPair,
        ENNReal.ofReal_mul (interactionKernel_nonneg A v t _),
        ofReal_interactionKernel A v ht, ofReal_interactionKernel A v ht]
      congr 1
      refine Finset.prod_congr rfl (fun (i : Fin (n + 1)) _ ↦ ?_)
      change freeTorusHeatKernel b.side t (M.2 i) (C x i) *
          freeTorusHeatKernel b.side t (M.2 i) (relabelConfiguration B (finRotate (n + 1)) (C y) i) =
        freeTorusHeatKernel b.side t (M.2 i) (C x i) *
          freeTorusHeatKernel b.side t (M.2 i) (C y (finRotate (n + 1) i))
      rw [relabelConfiguration_apply]

private theorem lintegral_split_pair {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μA : Measure A) (μB : Measure B) (μC : Measure C) (μD : Measure D)
    [SFinite μA] [SFinite μB] [SFinite μC] [SFinite μD]
    {F : A × C → ℝ≥0∞} {G : B × D → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ p : A × B, ∫⁻ q : C × D, F (p.1, q.1) * G (p.2, q.2) ∂μC.prod μD ∂μA.prod μB) =
      (∫⁻ p, F p ∂μA.prod μC) * (∫⁻ q, G q ∂μB.prod μD) := by
  have h₁ : Measurable (fun a ↦ ∫⁻ c, F (a, c) ∂μC) := hF.lintegral_prod_right'
  have h₂ : Measurable (fun b ↦ ∫⁻ d, G (b, d) ∂μD) := hG.lintegral_prod_right'
  calc
    _ = ∫⁻ p : A × B, (∫⁻ c, F (p.1, c) ∂μC) * (∫⁻ d, G (p.2, d) ∂μD) ∂μA.prod μB := by
      apply lintegral_congr
      intro p
      have hf : Measurable (fun c ↦ F (p.1, c)) := hF.comp (measurable_const.prodMk measurable_id)
      have hg : Measurable (fun d ↦ G (p.2, d)) := hG.comp (measurable_const.prodMk measurable_id)
      exact lintegral_prod_mul hf.aemeasurable hg.aemeasurable
    _ = _ := by
      rw [lintegral_prod_mul h₁.aemeasurable h₂.aemeasurable,
        lintegral_prod _ hF.aemeasurable, lintegral_prod _ hG.aemeasurable]

set_option maxHeartbeats 600000 in
theorem lintegral_openRootBath_le (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (root : Fin b.particles) {m n : ℕ}
    (e : Fin m ⊕ Fin (n + 1) ≃ Fin b.particles) (hr : e (.inr 0) = root)
    (τ : Equiv.Perm (Fin m))
    (H : Configuration b → BathConfiguration b root → ℝ≥0∞)
    (G : Configuration (b.withParticles (n + 1)) × Configuration (b.withParticles n) → ℝ≥0∞)
    (hG : Measurable G)
    (h : ∀ X Y,
      let p := (splitCycleConfiguration b e X, splitOpenCycleConfiguration b root e hr Y)
      H X Y ≤ ENNReal.ofReal (permutationLoopPair (b.withParticles m) v t τ (p.1.1, p.2.1)) *
        G (p.1.2, p.2.2)) :
    (∫⁻ X : Configuration b, ∫⁻ Y : BathConfiguration b root, H X Y) ≤
      fixedPermutationLoopMeasure (b.withParticles m) v t τ univ *
        (∫⁻ M : Configuration (b.withParticles (n + 1)), ∫⁻ Y : Configuration (b.withParticles n), G (M, Y)) := by
  let A := b.withParticles m
  let B := b.withParticles (n + 1)
  let C := b.withParticles n
  let F (p : Configuration A × Configuration A) := ENNReal.ofReal (permutationLoopPair A v t τ p)
  let E := splitCycleConfiguration b e
  let D := splitOpenCycleConfiguration b root e hr
  let μ₁ := (volume : Measure (Configuration A))
  let μ₂ := (volume : Measure (Configuration B))
  let μ₃ := (volume : Measure (Configuration C))
  have hF : Measurable F := by
    unfold F permutationLoopPair
    exact ((measurable_interactionKernel A v t).mul ((measurable_interactionKernel A v t).comp
      (measurable_fst.prodMk ((relabelConfiguration A τ).measurable.comp measurable_snd)))).ennreal_ofReal
  have hμ₁ : (∫⁻ p, F p ∂μ₁.prod μ₁) = (fixedPermutationLoopMeasure A v t τ) univ := by
    rw [fixedPermutationLoopMeasure_univ A v ht τ]
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_permutationLoopPair A v ht τ)
      (Filter.Eventually.of_forall (fun p ↦ mul_nonneg (interactionKernel_nonneg A v t _)
        (interactionKernel_nonneg A v t _)))).symm
  calc
    _ ≤ ∫⁻ X : Configuration b, ∫⁻ Y : BathConfiguration b root,
        F ((E X).1, (D Y).1) * G ((E X).2, (D Y).2) :=
      lintegral_mono (fun X ↦ lintegral_mono (h X))
    _ = ∫⁻ X : Configuration b, ∫⁻ q : Configuration A × Configuration C,
        F ((E X).1, q.1) * G ((E X).2, q.2) ∂μ₁.prod μ₃ := by
      apply lintegral_congr
      intro X
      exact (measurePreserving_splitOpenCycleConfiguration b root e hr).lintegral_comp_emb
        D.measurableEmbedding (fun q : Configuration A × Configuration C ↦ F ((E X).1, q.1) * G ((E X).2, q.2))
    _ = ∫⁻ p : Configuration A × Configuration B, ∫⁻ q : Configuration A × Configuration C,
        F (p.1, q.1) * G (p.2, q.2) ∂μ₁.prod μ₃ ∂μ₁.prod μ₂ :=
      (measurePreserving_splitCycleConfiguration b e).lintegral_comp_emb E.measurableEmbedding
        (fun p : Configuration A × Configuration B ↦ ∫⁻ q : Configuration A × Configuration C,
          F (p.1, q.1) * G (p.2, q.2) ∂μ₁.prod μ₃)
    _ = (∫⁻ p, F p ∂μ₁.prod μ₁) * (∫⁻ p, G p ∂μ₂.prod μ₃) :=
      lintegral_split_pair μ₁ μ₂ μ₁ μ₃ hF hG
    _ = _ := by rw [hμ₁, lintegral_prod G hG.aemeasurable]

set_option maxHeartbeats 600000 in
/-- Integrating a free opened cycle over both endpoints leaves one torus volume. -/
theorem openRootMass_le_bath (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (root : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) {m n : ℕ}
    (e : Fin m ⊕ Fin (n + 1) ≃ Fin b.particles) (hr : e (.inr 0) = root)
    (τ : Equiv.Perm (Fin m))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i)))
    (hc : ∀ i, σ (e (.inr i)) = e (.inr (finRotate (n + 1) i))) :
    openRootMass b v t root σ ≤ (fixedPermutationLoopMeasure (b.withParticles m) v t τ) univ *
      (volume : Measure (Torus b.side)) univ := by
  let B := b.withParticles (n + 1)
  let C := b.withParticles n
  let G (p : Configuration B × Configuration C) := ∫⁻ x : Torus b.side, ∫⁻ y : Torus b.side,
    freeOpenCycleWeight b.side t n p.1 p.2 x y
  have hG : Measurable G := by
    let P := ((Configuration B × Configuration C) × Torus b.side) × Torus b.side
    have hm : Measurable (fun p : P ↦ (p.1.1.1, p.1.1.2, p.1.2, p.2)) :=
      measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact (((measurable_freeOpenCycleWeight b.side t n).comp hm).lintegral_prod_right'
      (ν := (volume : Measure (Torus b.side)))).lintegral_prod_right'
      (ν := (volume : Measure (Torus b.side)))
  have h (X : Configuration b) (Y : BathConfiguration b root) :
      let p := (splitCycleConfiguration b e X, splitOpenCycleConfiguration b root e hr Y)
      (∫⁻ x : Torus b.side, ∫⁻ y : Torus b.side, ENNReal.ofReal (openRootPair b v t root σ X Y x y)) ≤
        ENNReal.ofReal (permutationLoopPair (b.withParticles m) v t τ (p.1.1, p.2.1)) * G (p.1.2, p.2.2) := by
    intro p
    let c := ENNReal.ofReal (permutationLoopPair (b.withParticles m) v t τ (p.1.1, p.2.1))
    calc
      _ ≤ ∫⁻ x : Torus b.side, ∫⁻ y : Torus b.side, c * freeOpenCycleWeight b.side t n p.1.2 p.2.2 x y :=
        lintegral_mono (fun x ↦ lintegral_mono (fun y ↦
          openRootPair_le_splitCycle b v ht root σ e hr τ hb hc X Y x y))
      _ = _ := by simp_rw [lintegral_const_mul' c _ ENNReal.ofReal_ne_top]; rfl
  have hBound := lintegral_openRootBath_le b v ht root e hr τ _ G hG h
  exact hBound.trans_eq (congrArg (fun z ↦ fixedPermutationLoopMeasure (b.withParticles m) v t τ univ * z)
    (lintegral_freeOpenCycle_midpointOrder b.side ht n))

end
end BoseEinstein
