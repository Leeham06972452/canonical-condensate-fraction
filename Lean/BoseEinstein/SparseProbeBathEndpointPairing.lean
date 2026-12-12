import BoseEinstein.SparseProbeBathEndpointContact

/-! # Rejoining the buffered bath multiplier to its full-sector endpoint pairing -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private measurable_wholePeriodInteractingFieldKernel from BoseEinstein.SparseFieldTiltedStationarity

noncomputable section

/-- The full-sector endpoint pairing with one tagged label tested by the
same scalar function at the two ends of the removed arc. -/
def sparseProbeTiltedArcRankOneTest (b : Box) (m : ℕ) (e : Fin m ⊕ Fin 1 ≃ Fin b.particles)
    (v : Interaction) (w : Torus b.side → ℝ) (t h : ℝ) (g : Torus b.side → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ p, wholePeriodInteractingFieldKernel (b.withParticles m) v t w (splitLoopEndpoints b e p).1 *
    sparseProbeTiltedClosingKernel b v w h p * g (p.1 (e (.inr 0))) * g (p.2 (e (.inr 0)))
    ∂EndpointVolume b

theorem sparseProbeTiltedClosingKernel_relabel (b : Box) (v : Interaction) (w : Torus b.side → ℝ)
    (t : ℝ) (π : Equiv.Perm (Fin b.particles)) (p : LabelledEndpoints b) :
    sparseProbeTiltedClosingKernel b v w t (relabelConfiguration b π p.1, relabelConfiguration b π p.2) =
      sparseProbeTiltedClosingKernel b v w t p := by
  let P := Equiv.Perm (Fin b.particles)
  let S : P ≃ P := (Equiv.mulLeft π).trans (Equiv.mulRight π⁻¹)
  let K := wholePeriodInteractingFieldKernel b v t w
  unfold sparseProbeTiltedClosingKernel
  congr 1
  calc
    _ = ∑ σ : P, K (p.1, relabelConfiguration b (S σ) p.2) := by
      apply Finset.sum_congr rfl
      intro σ _
      have hRel : relabelConfiguration b σ (relabelConfiguration b π p.2) =
          relabelConfiguration b π (relabelConfiguration b (S σ) p.2) := by
        have h : (S σ) * π = π * σ := by change (π * σ) * π⁻¹ * π = _; group
        funext i
        simp only [relabelConfiguration_apply, ← Equiv.Perm.mul_apply, h]
      change K (relabelConfiguration b π p.1, relabelConfiguration b σ (relabelConfiguration b π p.2)) = _
      rw [hRel]
      exact wholePeriodInteractingFieldKernel_relabel b v t w π p.1 (relabelConfiguration b (S σ) p.2)
    _ = _ := Equiv.sum_comp S (fun σ ↦ K (p.1, relabelConfiguration b σ p.2))

/-- The full-sector pairing is independent of the chosen physical label
and the ordering of the remaining bath labels. -/
theorem sparseProbeTiltedArcRankOneTest_relabel (b : Box) (m : ℕ)
    (e e' : Fin m ⊕ Fin 1 ≃ Fin b.particles) (v : Interaction) {w : Torus b.side → ℝ}
    (hw : Measurable w) (t h : ℝ) {g : Torus b.side → ℝ≥0∞} (hg : Measurable g) :
    sparseProbeTiltedArcRankOneTest b m e v w t h g = sparseProbeTiltedArcRankOneTest b m e' v w t h g := by
  let π := e'.symm.trans e
  let R (p : LabelledEndpoints b) := (relabelConfiguration b π p.1, relabelConfiguration b π p.2)
  let E := splitLoopEndpoints b e'
  let F (p : LabelledEndpoints b) := wholePeriodInteractingFieldKernel (b.withParticles m) v t w (E p).1 *
    sparseProbeTiltedClosingKernel b v w h p * g (p.1 (e' (.inr 0))) * g (p.2 (e' (.inr 0)))
  have hF : Measurable F := ((((measurable_wholePeriodInteractingFieldKernel (b.withParticles m) v hw t).comp
    E.measurable.fst).mul (measurable_sparseProbeTiltedClosingKernel b v hw h)).mul
    (hg.comp ((measurable_pi_apply (e' (.inr 0))).comp measurable_fst))).mul
    (hg.comp ((measurable_pi_apply (e' (.inr 0))).comp measurable_snd))
  have hR : MeasurePreserving R (EndpointVolume b) (EndpointVolume b) :=
    (measurePreserving_relabelConfiguration b π).prod (measurePreserving_relabelConfiguration b π)
  have hPin (j : Fin m ⊕ Fin 1) : π (e' j) = e j := by simp [π]
  calc
    _ = ∫⁻ p, F (R p) ∂EndpointVolume b := by
      apply lintegral_congr
      intro p
      have hBath : (E (R p)).1 = (splitLoopEndpoints b e p).1 := by
        unfold E R
        simp only [splitLoopEndpoints_fst, restrictEndpoints, restrictConfiguration, Function.comp_def,
          relabelConfiguration_apply, hPin]
      rw [show F (R p) = wholePeriodInteractingFieldKernel (b.withParticles m) v t w (E (R p)).1 *
        sparseProbeTiltedClosingKernel b v w h (R p) * g ((R p).1 (e' (.inr 0))) *
          g ((R p).2 (e' (.inr 0))) from rfl, hBath]
      simp only [R, relabelConfiguration_apply, hPin, sparseProbeTiltedClosingKernel_relabel]
    _ = _ := hR.lintegral_comp hF

set_option maxHeartbeats 850000 in
/-- Integrating the open bath kernel against a rank-one endpoint function
is exactly the full-sector trace pairing in the original labels. -/
theorem lintegral_sparseProbeTiltedRemovedArcKernel_rankOne_eq (b : Box) (m : ℕ)
    (e : Fin m ⊕ Fin 1 ≃ Fin b.particles) (v : Interaction)
    {w : Torus b.side → ℝ} (hw : Measurable w) (t h : ℝ) {g : Torus b.side → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y : Configuration (b.withParticles 1), g (y 0) * ∫⁻ x : Configuration (b.withParticles 1),
      g (x 0) * sparseProbeTiltedRemovedArcKernel b m e v w t h (x, y)) =
      sparseProbeTiltedArcRankOneTest b m e v w t h g := by
  let A := b.withParticles m
  let B := b.withParticles 1
  let E := splitLoopEndpoints b e
  let J := splitCycleConfiguration b e
  let H := wholePeriodInteractingFieldKernel A v t w
  let K := sparseProbeTiltedClosingKernel b v w h
  let P := sparseProbeTiltedRemovedArcKernel b m e v w t h
  let G (x : Configuration B) := g (x 0)
  let F (p : LabelledEndpoints b) := H (E p).1 * K p * g (p.1 (e (.inr 0))) * g (p.2 (e (.inr 0)))
  have hG : Measurable G := hg.comp (measurable_pi_apply 0)
  have hP : Measurable P := measurable_sparseProbeTiltedRemovedArcKernel b m e v hw t h
  have hF : Measurable F := ((((measurable_wholePeriodInteractingFieldKernel A v hw t).comp
    (measurable_fst.comp E.measurable)).mul (measurable_sparseProbeTiltedClosingKernel b v hw h)).mul
    (hg.comp ((measurable_pi_apply (e (.inr 0))).comp measurable_fst))).mul
    (hg.comp ((measurable_pi_apply (e (.inr 0))).comp measurable_snd))
  have hMeas : Measurable (fun p : LabelledEndpoints B ↦ G p.1 * P p * G p.2) :=
    ((hG.comp measurable_fst).mul hP).mul (hG.comp measurable_snd)
  have hJoin (q : LabelledEndpoints A) (p : LabelledEndpoints B) :
      E.symm (q, p) = (J.symm (q.1, p.1), J.symm (q.2, p.2)) := rfl
  have hRoot (X : Configuration A) (Y : Configuration B) : J.symm (X, Y) (e (.inr 0)) = Y 0 := by
    have h := J.apply_symm_apply (X, Y)
    simpa only [J, splitCycleConfiguration_snd, restrictConfiguration, Function.comp_apply] using
      congrFun (congrArg Prod.snd h) 0
  calc
    _ = ∫⁻ p : LabelledEndpoints B, G p.1 * P p * G p.2 ∂EndpointVolume B := by
      rw [lintegral_prod_symm' _ hMeas]
      apply lintegral_congr
      intro y
      have hm : Measurable (fun x ↦ G x * P (x, y)) := hG.mul (hP.comp (measurable_id.prodMk measurable_const))
      change G y * (∫⁻ x, G x * P (x, y)) = ∫⁻ x, G x * P (x, y) * G y
      rw [lintegral_mul_const _ hm]
      exact mul_comm _ _
    _ = ∫⁻ p : LabelledEndpoints B, ∫⁻ q : LabelledEndpoints A, F (E.symm (q, p))
        ∂EndpointVolume A ∂EndpointVolume B := by
      apply lintegral_congr
      intro p
      let M (q : LabelledEndpoints A) := H q * K (E.symm (q, p))
      have hM : Measurable M := (measurable_wholePeriodInteractingFieldKernel A v hw t).mul
        ((measurable_sparseProbeTiltedClosingKernel b v hw h).comp
          (E.symm.measurable.comp (measurable_id.prodMk measurable_const)))
      change G p.1 * (∫⁻ q, M q ∂EndpointVolume A) * G p.2 = _
      rw [← lintegral_const_mul _ hM, ← lintegral_mul_const _ (hM.const_mul (G p.1))]
      apply lintegral_congr
      intro q
      dsimp only [F, G, M]
      rw [E.apply_symm_apply, hJoin]
      dsimp only
      rw [hRoot, hRoot]
      ac_rfl
    _ = ∫⁻ p, F (E.symm p) ∂(EndpointVolume A).prod (EndpointVolume B) := by
      exact (lintegral_prod_symm' (F ∘ E.symm) (hF.comp E.symm.measurable)).symm
    _ = _ := ((measurePreserving_splitLoopEndpoints b e).symm E).lintegral_comp hF

end
end BoseEinstein
