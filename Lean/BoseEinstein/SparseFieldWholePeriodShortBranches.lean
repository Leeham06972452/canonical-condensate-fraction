import BoseEinstein.SparseFieldWholePeriodShortReturn
import BoseEinstein.DistinctRootedCycleCoordinates

/-! After deleting one closed cycle, its signed field weight is retained in
the free return and the exact static-field partition stays on the bath. -/
namespace BoseEinstein

open Filter MeasureTheory Set Function
open OAI.HardSphere
open scoped ENNReal

open private measurable_wholePeriodInteractingFieldKernel from BoseEinstein.SparseFieldTiltedStationarity
open private lintegral_split_phase measurable_wholePeriodFieldWeight
  measurable_wholePeriodPinnedEndpointPair from BoseEinstein.SparseFieldWholePeriodRemoval
open private lintegral_split_pair from BoseEinstein.OpenCycleBathBound

noncomputable section

/-- Closed half-kernel mass in a single physical permutation sector. -/
def wholePeriodClosedFieldBranchMass (b : Box) (v : Interaction) (t : ℝ) (w : Torus b.side → ℝ)
    (σ : Equiv.Perm (Fin b.particles)) : ℝ≥0∞ :=
  ∫⁻ (X : Configuration b) (Y : Configuration b), wholePeriodInteractingFieldKernel b v t w (X, Y) *
    wholePeriodInteractingFieldKernel b v t w (X, relabelConfiguration b σ Y)

private theorem wholePeriodClosedFieldBranchMass_sum (b : Box) (v : Interaction) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w) :
    (∑ σ, wholePeriodClosedFieldBranchMass b v (T.val⁻¹ / 2) w σ) =
      (b.particles.factorial : ℝ≥0∞) * canonicalStaticFieldLoopMeasure b v T w (-1) univ := by
  let t := T.val⁻¹ / 2
  have ha : (-1 : ℝ) / T.val / 2 = -t := by simp only [t, neg_div, one_div]
  have hk := measurable_wholePeriodInteractingFieldKernel b v hw t
  have h := lintegral_canonicalStaticFieldLoopMeasure_cut b v T hw (-1)
    (g := fun _ ↦ 1) measurable_const
  simp only [lintegral_const, one_mul, ha, ENNReal.ofReal_inv_of_pos
    (show (0 : ℝ) < b.particles.factorial by positivity), ENNReal.ofReal_natCast] at h
  have hEq (σ : Equiv.Perm (Fin b.particles)) :
      (∫⁻ e, wholePeriodInteractingFieldKernel b v t w e *
          wholePeriodInteractingFieldKernel b v t w (e.1, relabelConfiguration b σ e.2) ∂EndpointVolume b) =
        wholePeriodClosedFieldBranchMass b v t w σ := by
    exact lintegral_prod _ (hk.mul (hk.comp (measurable_fst.prodMk
      ((relabelConfiguration b σ).measurable.comp measurable_snd)))).aemeasurable
  change (∑ σ, wholePeriodClosedFieldBranchMass b v t w σ) = _
  rw [h]
  simp_rw [show staticFieldEndpointKernel b v (T.val⁻¹ / 2) w (-t) =
    wholePeriodInteractingFieldKernel b v t w from rfl, hEq]
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]

private theorem lintegral_wholePeriod_freeClosedBranch_eq_return (L : SideLength) (n : ℕ) (t : ℝ)
    {w : Torus L → ℝ} (hw : Measurable w) {f : Torus L → ℝ≥0∞} (hf : Measurable f) :
    let A : Box := ⟨n + 1, L⟩
    (∫⁻ X : Configuration A, ∫⁻ Y : Configuration A,
      wholePeriodFreeFieldKernel A t w (X, Y) *
        wholePeriodFreeFieldKernel A t w (X, relabelConfiguration A (finRotate (n + 1)) Y) * f (Y 0)) =
      ∫⁻ x, wholePeriodArcWeight L n t w 0 f x x := by
  intro A
  let R := splitRootConfiguration A 0
  let K := wholePeriodFreeFieldKernel A t w
  let Q (p : LabelledEndpoints A) := K p * K (p.1, relabelConfiguration A (finRotate (n + 1)) p.2) * f (p.2 0)
  have hk : Measurable K := measurable_bridgeEndpointKernel A t (measurable_wholePeriodFieldWeight A t hw)
  have hQ : Measurable Q := (hk.mul (hk.comp (measurable_fst.prodMk
    ((relabelConfiguration A (finRotate (n + 1))).measurable.comp measurable_snd)))).mul
      (hf.comp ((measurable_pi_apply 0).comp measurable_snd))
  rw [lintegral_split_phase volume volume volume volume R (measurePreserving_splitRootConfiguration A 0) hQ]
  apply lintegral_congr
  intro x
  unfold wholePeriodArcWeight
  let G (p : Configuration A × BathConfiguration A 0) :=
    wholePeriodPinnedEndpointPair A K (finRotate (n + 1)) 0 x x p * f (R.symm (x, p.2) 0)
  have hG : Measurable G := (measurable_wholePeriodPinnedEndpointPair A hk _ _ _ _).mul
    (hf.comp ((measurable_pi_apply 0).comp (R.symm.measurable.comp
      (measurable_const.prodMk measurable_snd))))
  exact (lintegral_prod G hG.aemeasurable).symm

set_option maxHeartbeats 1700000 in
private theorem wholePeriod_closedFieldBranch_le_closedBath (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 < t) {m n : ℕ} (e : Fin m ⊕ Fin (n + 1) ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m))
    (hb : ∀ j, σ (e (.inl j)) = e (.inl (τ j)))
    (ha : ∀ j, σ (e (.inr j)) = e (.inr (finRotate (n + 1) j)))
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    {f : Torus b.side → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞)
    (hHeat : ∀ {s : ℝ}, 0 < s → s ≤ (n + 1 : ℕ) * (2 * t) → ∀ x y,
      wholePeriodOneParticleFieldKernel b.side s w (x, y) ≤ c * freeTorusHeatKernel b.side s x y) :
    wholePeriodClosedFieldBranch b v t w (e (.inr 0)) σ f ≤
      wholePeriodClosedFieldBranchMass (b.withParticles m) v t w τ *
        ((c * c * freeTorusHeatKernel b.side ((n + 1 : ℕ) * (2 * t)) 0 0) * ∫⁻ x, f x) := by
  let B := b.withParticles m
  let A := b.withParticles (n + 1)
  let E := splitCycleConfiguration b e
  let K := wholePeriodInteractingFieldKernel b v t w
  let KB := wholePeriodInteractingFieldKernel B v t w
  let KA := wholePeriodFreeFieldKernel A t w
  let F (p : LabelledEndpoints B) := KB p * KB (p.1, relabelConfiguration B τ p.2)
  let G (p : LabelledEndpoints A) := KA p * KA (p.1, relabelConfiguration A (finRotate (n + 1)) p.2) * f (p.2 0)
  have hB := measurable_wholePeriodInteractingFieldKernel B v hw t
  have hA : Measurable KA := measurable_bridgeEndpointKernel A t (measurable_wholePeriodFieldWeight A t hw)
  have hF : Measurable F := hB.mul (hB.comp (measurable_fst.prodMk
    ((relabelConfiguration B τ).measurable.comp measurable_snd)))
  have hG : Measurable G := (hA.mul (hA.comp (measurable_fst.prodMk
    ((relabelConfiguration A (finRotate (n + 1))).measurable.comp measurable_snd)))).mul
      (hf.comp ((measurable_pi_apply 0).comp measurable_snd))
  have hRel (Y : Configuration b) :
      E (relabelConfiguration b σ Y) =
        (relabelConfiguration B τ (E Y).1, relabelConfiguration A (finRotate (n + 1)) (E Y).2) := by
    apply Prod.ext
    · funext j
      simp only [E, B, relabelConfiguration_apply, splitCycleConfiguration_fst, restrictConfiguration,
        Function.comp_apply]
      rw [hb]
    · funext j
      simp only [E, A, relabelConfiguration_apply, splitCycleConfiguration_snd, restrictConfiguration,
        Function.comp_apply]
      rw [ha]
  have hDom (X Y : Configuration b) :
      K (X, Y) * K (X, relabelConfiguration b σ Y) * f (Y (e (.inr 0))) ≤
        F ((E X).1, (E Y).1) * G ((E X).2, (E Y).2) := by
    have h₁ := wholePeriod_interactingFieldKernel_le_split b v ht.le e hw hC (X, Y)
    have h₂ := wholePeriod_interactingFieldKernel_le_split b v ht.le e hw hC (X, relabelConfiguration b σ Y)
    change K (X, Y) ≤ KB ((E X).1, (E Y).1) * KA ((E X).2, (E Y).2) at h₁
    change K (X, relabelConfiguration b σ Y) ≤
      KB ((E X).1, (E (relabelConfiguration b σ Y)).1) * KA ((E X).2, (E (relabelConfiguration b σ Y)).2) at h₂
    rw [hRel] at h₂
    refine (mul_le_mul' (mul_le_mul' h₁ h₂) le_rfl).trans_eq ?_
    have hRoot : (E Y).2 0 = Y (e (.inr 0)) := by
      simp only [E, splitCycleConfiguration_snd, restrictConfiguration, Function.comp_apply]
    dsimp only [F, G]
    rw [hRoot]
    ac_rfl
  have hMP := measurePreserving_splitCycleConfiguration b e
  calc
    _ ≤ ∫⁻ X : Configuration b, ∫⁻ Y : Configuration b, F ((E X).1, (E Y).1) * G ((E X).2, (E Y).2) :=
      lintegral_mono fun X ↦ lintegral_mono (hDom X)
    _ = ∫⁻ X : Configuration B × Configuration A, ∫⁻ Y : Configuration B × Configuration A,
        F (X.1, Y.1) * G (X.2, Y.2) ∂(volume.prod volume) ∂(volume.prod volume) := by
      calc
        _ = ∫⁻ X : Configuration b, ∫⁻ Y : Configuration B × Configuration A,
            F ((E X).1, Y.1) * G ((E X).2, Y.2) ∂(volume.prod volume) := by
          apply lintegral_congr
          intro X
          exact hMP.lintegral_comp_emb E.measurableEmbedding
            (fun Y : Configuration B × Configuration A ↦ F ((E X).1, Y.1) * G ((E X).2, Y.2))
        _ = _ := hMP.lintegral_comp_emb E.measurableEmbedding
          (fun X : Configuration B × Configuration A ↦ ∫⁻ Y : Configuration B × Configuration A,
            F (X.1, Y.1) * G (X.2, Y.2) ∂(volume.prod volume))
    _ = (∫⁻ p, F p ∂EndpointVolume B) * (∫⁻ q, G q ∂EndpointVolume A) :=
      lintegral_split_pair volume volume volume volume hF hG
    _ ≤ _ := by
      rw [lintegral_prod _ hF.aemeasurable, lintegral_prod _ hG.aemeasurable]
      change wholePeriodClosedFieldBranchMass B v t w τ * _ ≤ _
      rw [show (∫⁻ X : Configuration A, ∫⁻ Y : Configuration A, G (X, Y)) =
        ∫⁻ x, wholePeriodArcWeight b.side n t w 0 f x x from
          lintegral_wholePeriod_freeClosedBranch_eq_return b.side n t hw hf]
      exact mul_le_mul' le_rfl (lintegral_wholePeriodArcWeight_closed_le b.side n ht hw hC hf c hHeat)

end
end BoseEinstein
