import BoseEinstein.WarmTransportBathSpliceKernel

/-! A finite family of distinct bath pins carries one start coordinate
per deleted segment. The bath Gram bound pays the corresponding row and
column weights at the actual retained cut. -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

open private BathComplement bathMarkedIndexEquiv bathMarkedSplit bathMarkedIndexEquiv_inl
  bathComplementVolume measurePreserving_bathMarkedSplit from BoseEinstein.ColdGraphBathDiagonal
open private measurable_wholePeriodBathEndpointKernel from BoseEinstein.CanonicalWholePeriodRemovedSegmentFubini
open private WholePeriodOpenSegment.bathKernel_relabel from BoseEinstein.WarmTransportBathSegmentFubini

/-- Replace the distinct bath pins by an independent set of positions. -/
def replaceBathPins (b : Box) {d : ℕ} (e : Fin d ↪ Fin b.particles)
    (x : Configuration (b.withParticles d)) (Y : Configuration b) : Configuration b :=
  (bathMarkedSplit b e).symm (x, (bathMarkedSplit b e Y).2)

theorem measurable_replaceBathPins (b : Box) {d : ℕ} (e : Fin d ↪ Fin b.particles) :
    Measurable (Function.uncurry (replaceBathPins b e)) :=
  (bathMarkedSplit b e).symm.measurable.comp
    (measurable_fst.prodMk ((bathMarkedSplit b e).measurable.snd.comp measurable_snd))

private theorem bathMarkedSplit_fst (b : Box) {d : ℕ} (e : Fin d ↪ Fin b.particles)
    (Y : Configuration b) : (bathMarkedSplit b e Y).1 = Y ∘ e := by
  funext i
  exact (splitPi_fst_apply _ _ _).trans (congrArg Y (bathMarkedIndexEquiv_inl e i))

theorem replaceBathPins_hit (b : Box) {d : ℕ} (e : Fin d ↪ Fin b.particles)
    (x : Configuration (b.withParticles d)) (Y : Configuration b) (i : Fin d) :
    replaceBathPins b e x Y (e i) = x i := by
  have h := congrArg (fun q : Configuration (b.withParticles d) × _ ↦ q.1 i)
    ((bathMarkedSplit b e).apply_symm_apply (x, (bathMarkedSplit b e Y).2))
  simpa only [replaceBathPins, bathMarkedSplit_fst, Function.comp_apply] using h

theorem replaceBathPins_miss (b : Box) {d : ℕ} (e : Fin d ↪ Fin b.particles)
    (x : Configuration (b.withParticles d)) (Y : Configuration b) {j : Fin b.particles}
    (hj : j ∉ Set.range e) :
    replaceBathPins b e x Y j = Y j := by
  have h := congrArg (fun q : Configuration (b.withParticles d) × BathComplement e ↦ q.2 ⟨j, hj⟩)
    ((bathMarkedSplit b e).apply_symm_apply (x, (bathMarkedSplit b e Y).2))
  change (splitPi (bathMarkedIndexEquiv e) (replaceBathPins b e x Y)).2 ⟨j, hj⟩ =
    (splitPi (bathMarkedIndexEquiv e) Y).2 ⟨j, hj⟩ at h
  simpa only [splitPi_snd_apply,
    show bathMarkedIndexEquiv e (.inr ⟨j, hj⟩) = j from rfl] using h

private def swapBathPins (b : Box) {d : ℕ} (e : Fin d ↪ Fin b.particles) :
    Configuration (b.withParticles d) × Configuration b ≃ᵐ
      Configuration (b.withParticles d) × Configuration b :=
  let C := Configuration (b.withParticles d)
  let J := (MeasurableEquiv.refl C).prodCongr (bathMarkedSplit b e)
  J.trans (MeasurableEquiv.prodAssoc.symm.trans
    (((MeasurableEquiv.prodComm : C × C ≃ᵐ C × C).prodCongr (MeasurableEquiv.refl _)).trans
      (MeasurableEquiv.prodAssoc.trans J.symm)))

private theorem swapBathPins_apply (b : Box) {d : ℕ} (e : Fin d ↪ Fin b.particles)
    (x : Configuration (b.withParticles d)) (Y : Configuration b) :
    swapBathPins b e (x, Y) = (Y ∘ e, replaceBathPins b e x Y) := by
  apply Prod.ext
  · exact bathMarkedSplit_fst b e Y
  · rfl

private theorem measurePreserving_swapBathPins (b : Box) {d : ℕ} (e : Fin d ↪ Fin b.particles) :
    MeasurePreserving (swapBathPins b e)
      ((volume : Measure (Configuration (b.withParticles d))).prod (volume : Measure (Configuration b)))
      ((volume : Measure (Configuration (b.withParticles d))).prod (volume : Measure (Configuration b))) := by
  let C := Configuration (b.withParticles d)
  let μ := (volume : Measure C)
  let ν := bathComplementVolume b e
  let J := (MeasurableEquiv.refl C).prodCongr (bathMarkedSplit b e)
  have hJ : MeasurePreserving J (μ.prod (volume : Measure (Configuration b))) (μ.prod (μ.prod ν)) :=
    (MeasurePreserving.id μ).prod (measurePreserving_bathMarkedSplit b e)
  have hA := measurePreserving_prodAssoc μ μ ν
  have hS := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod (MeasurePreserving.id ν)
  exact (hJ.symm J).comp (hA.comp (hS.comp ((hA.symm MeasurableEquiv.prodAssoc).comp hJ)))

/-- A fixed bath assignment carries the exact off-diagonal interacting
bath weight and one free bridge kernel per marked segment. -/
def wholePeriodOpenBathSplice (b : Box) (v : Interaction) (T : Temperature) {d : ℕ}
    (e : Fin d ↪ Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    (K : Torus b.side × Torus b.side → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ p : Configuration (b.withParticles d) × Configuration b,
    wholePeriodBathEndpointKernel b v (T.val⁻¹ / 2) p.2
      (relabelConfiguration b σ (replaceBathPins b e p.1 p.2)) *
      (∏ i, K (p.1 i, p.2 (e i))) ∂volume.prod volume

set_option maxHeartbeats 800000 in
/-- Reordering the retained bath coordinates carries both its closing
assignment and the marked terminal pins together. -/
theorem wholePeriodOpenBathSplice_relabel (b : Box) (v : Interaction) (T : Temperature)
    {d : ℕ} (e : Fin d ↪ Fin b.particles) (σ π : Equiv.Perm (Fin b.particles))
    (K : Torus b.side × Torus b.side → ℝ≥0∞) :
    wholePeriodOpenBathSplice b v T (e.trans π.toEmbedding) (π.permCongr σ) K =
      wholePeriodOpenBathSplice b v T e σ K := by
  let e' := e.trans π.toEmbedding
  let P := Configuration (b.withParticles d)
  let C := Configuration b
  let μ : Measure (P × C) := volume.prod volume
  let q := relabelConfiguration b π.symm
  let j := (MeasurableEquiv.refl P).prodCongr q
  let t := T.val⁻¹ / 2
  have ht : 0 < t := half_pos (inv_pos.mpr T.property)
  let G (p : P × C) :=
    wholePeriodBathEndpointKernel b v t p.2
      (relabelConfiguration b (π.permCongr σ) (replaceBathPins b e' p.1 p.2)) *
      ∏ i, K (p.1 i, p.2 (e' i))
  have hj : MeasurePreserving j μ μ :=
    (MeasurePreserving.id (volume : Measure P)).prod (measurePreserving_relabelConfiguration b π.symm)
  have hMerge (x : P) (Y : C) :
      replaceBathPins b e' x (q Y) = q (replaceBathPins b e x Y) := by
    funext u
    by_cases hu : π.symm u ∈ Set.range e
    · obtain ⟨i, hi⟩ := hu
      have hi' : e' i = u := by
        change π (e i) = u
        rw [hi, Equiv.apply_symm_apply]
      rw [← hi', replaceBathPins_hit]
      simp only [q, relabelConfiguration_apply, e', Function.Embedding.trans_apply,
        Equiv.toEmbedding_apply, Equiv.symm_apply_apply, replaceBathPins_hit]
    · have hu' : u ∉ Set.range e' := by
        rintro ⟨i, hi⟩
        exact hu ⟨i, π.injective (hi.trans (π.apply_symm_apply u).symm)⟩
      rw [replaceBathPins_miss b e' _ _ hu']
      simp only [q, relabelConfiguration_apply, replaceBathPins_miss b e _ _ hu]
  have hPerm (Y : C) :
      relabelConfiguration b (π.permCongr σ) (q Y) = q (relabelConfiguration b σ Y) := by
    funext i
    simp [q, relabelConfiguration_apply]
  change (∫⁻ p, G p ∂μ) = _
  rw [← hj.lintegral_comp_emb j.measurableEmbedding G]
  apply lintegral_congr
  rintro ⟨x, Y⟩
  change G (x, q Y) = _
  unfold G
  rw [hMerge, hPerm, WholePeriodOpenSegment.bathKernel_relabel b v ht π.symm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [q, relabelConfiguration_apply, e', Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
set_option maxHeartbeats 1400000 in
/-- The two orientations of the exact canonical cut expectation use the
row and column envelopes of the deleted segments, respectively. -/
theorem sum_wholePeriodOpenBathSplice_le_cut (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {d : ℕ} (e : Fin d ↪ Fin b.particles)
    {K : Torus b.side × Torus b.side → ℝ≥0∞} (hK : Measurable K)
    {r c : Torus b.side → ℝ≥0∞} (hr : Measurable r) (hc : Measurable c)
    (hrow : ∀ x, (∫⁻ y, K (x, y)) ≤ r x) (hcol : ∀ y, (∫⁻ x, K (x, y)) ≤ c y) :
    (∑ σ : Equiv.Perm (Fin b.particles), wholePeriodOpenBathSplice b v T e σ K) ≤
      (b.particles.factorial : ℝ≥0∞) * ENNReal.ofReal (interactionPartitionFunction b v T) *
        ((2 : ℝ≥0∞)⁻¹ * (∫⁻ Y : Configuration b, ∏ i, r (Y (e i)) ∂canonicalCutLaw b v T) +
         (2 : ℝ≥0∞)⁻¹ * (∫⁻ Y : Configuration b, ∏ i, c (Y (e i)) ∂canonicalCutLaw b v T)) := by
  let C := Configuration b
  let P := Configuration (b.withParticles d)
  let μ : Measure (P × C) := volume.prod volume
  let t := T.val⁻¹ / 2
  let D := summedWholePeriodBathKernel b v t
  let pK (p : P × C) := ∏ i, K (p.1 i, p.2 (e i))
  let L (p : P × C) := D (replaceBathPins b e p.1 p.2) (replaceBathPins b e p.1 p.2) * pK p
  let R (p : P × C) := D p.2 p.2 * pK p
  let g := (b.particles.factorial : ℝ≥0∞) * ENNReal.ofReal (interactionPartitionFunction b v T)
  have hpK : Measurable pK := Finset.measurable_fun_prod _ fun i _ ↦
    hK.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply (e i)).comp measurable_snd))
  have hD : Measurable (Function.uncurry D) := measurable_summedWholePeriodBathKernel b v t
  have hDiag : Measurable (fun Y : C ↦ D Y Y) := by
    change Measurable (Function.uncurry D ∘ fun Y : C ↦ (Y, Y))
    exact hD.comp (measurable_id.prodMk measurable_id)
  have hL : Measurable L := (hDiag.comp (measurable_replaceBathPins b e)).mul hpK
  have hR : Measurable R := (hDiag.comp measurable_snd).mul hpK
  have hSum : (∑ σ : Equiv.Perm (Fin b.particles), wholePeriodOpenBathSplice b v T e σ K) =
      ∫⁻ p, D p.2 (replaceBathPins b e p.1 p.2) * pK p ∂μ := by
    let V (σ : Equiv.Perm (Fin b.particles)) (p : P × C) :=
      wholePeriodBathEndpointKernel b v t p.2
        (relabelConfiguration b σ (replaceBathPins b e p.1 p.2)) * pK p
    have hV (σ : Equiv.Perm (Fin b.particles)) : Measurable (V σ) :=
      ((measurable_wholePeriodBathEndpointKernel b v t).comp
        (measurable_snd.prodMk ((relabelConfiguration b σ).measurable.comp
          (measurable_replaceBathPins b e)))).mul hpK
    change (∑ σ, ∫⁻ p, V σ p ∂μ) = _
    calc
      _ = ∫⁻ p, ∑ σ, V σ p ∂μ := (lintegral_finsetSum _ fun σ _ ↦ hV σ).symm
      _ = _ := lintegral_congr fun p ↦ (Finset.sum_mul _ _ _).symm
  have hProject {W : Torus b.side × Torus b.side → ℝ≥0∞} (hW : Measurable W)
      {f : Torus b.side → ℝ≥0∞} (hf : Measurable f)
      (hCol : ∀ y, (∫⁻ x, W (x, y)) ≤ f y) :
      (∫⁻ p : P × C, D p.2 p.2 * ∏ i, W (p.1 i, p.2 (e i)) ∂μ) ≤
        g * (∫⁻ Y : C, ∏ i, f (Y (e i)) ∂canonicalCutLaw b v T) := by
    have hMeas : Measurable (fun p : P × C ↦ D p.2 p.2 * ∏ i, W (p.1 i, p.2 (e i))) :=
      (hDiag.comp measurable_snd).mul (Finset.measurable_fun_prod _ fun i _ ↦
        hW.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply (e i)).comp measurable_snd)))
    have hTest : Measurable (fun Y : C ↦ ∏ i, f (Y (e i))) :=
      Finset.measurable_fun_prod _ (fun i _ ↦ hf.comp (measurable_pi_apply (e i)))
    rw [← lintegral_summedWholePeriodBathKernel_diagonal b v T hZ hTest]
    rw [lintegral_prod_symm _ hMeas.aemeasurable]
    apply lintegral_mono
    intro Y
    have hW' (i : Fin d) : Measurable (fun x : Torus b.side ↦ W (x, Y (e i))) :=
      hW.comp (measurable_id.prodMk measurable_const)
    have hProd : Measurable (fun x : P ↦ ∏ i, W (x i, Y (e i))) :=
      Finset.measurable_fun_prod _ fun i _ ↦ (hW' i).comp (measurable_pi_apply i)
    change (∫⁻ x : P, D Y Y * ∏ i, W (x i, Y (e i))) ≤ D Y Y * ∏ i, f (Y (e i))
    rw [lintegral_const_mul _ hProd]
    change D Y Y * (∫⁻ x : P, ∏ i, W (x i, Y (e i))
      ∂Measure.pi (fun _ ↦ (volume : Measure (Torus b.side)))) ≤ _
    rw [lintegral_fintype_prod_ennreal _ _ hW']
    exact mul_le_mul' le_rfl (Finset.prod_le_prod fun i _ ↦ hCol (Y (e i)))
  have hLeft : (∫⁻ p, L p ∂μ) ≤
      g * (∫⁻ Y : C, ∏ i, r (Y (e i)) ∂canonicalCutLaw b v T) := by
    rw [← (measurePreserving_swapBathPins b e).lintegral_comp_emb (swapBathPins b e).measurableEmbedding]
    refine le_trans (le_of_eq (lintegral_congr ?_)) (hProject (hK.comp measurable_swap) hr hrow)
    rintro ⟨x, Y⟩
    rw [swapBathPins_apply]
    have hReplace : replaceBathPins b e (Y ∘ e) (replaceBathPins b e x Y) = Y := by
      funext j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        exact replaceBathPins_hit b e _ _ i
      · rw [replaceBathPins_miss b e _ _ hj, replaceBathPins_miss b e _ _ hj]
    simp only [L, pK, hReplace, replaceBathPins_hit]
    rfl
  have hRight : (∫⁻ p, R p ∂μ) ≤
      g * (∫⁻ Y : C, ∏ i, c (Y (e i)) ∂canonicalCutLaw b v T) := hProject hK hc hcol
  rw [hSum]
  calc
    _ ≤ ∫⁻ p, (2 : ℝ≥0∞)⁻¹ * L p + (2 : ℝ≥0∞)⁻¹ * R p ∂μ := by
      apply lintegral_mono
      intro p
      have h := summedWholePeriodBathKernel_le_diagonal b v T p.2 (replaceBathPins b e p.1 p.2)
      simpa only [L, R, add_mul, mul_assoc, add_comm] using mul_le_mul' h (le_refl (pK p))
    _ = (2 : ℝ≥0∞)⁻¹ * (∫⁻ p, L p ∂μ) + (2 : ℝ≥0∞)⁻¹ * (∫⁻ p, R p ∂μ) := by
      rw [lintegral_add_left (hL.const_mul _), lintegral_const_mul _ hL, lintegral_const_mul _ hR]
    _ ≤ _ := by
      rw [mul_add, mul_left_comm g, mul_left_comm g]
      exact add_le_add (mul_le_mul' le_rfl hLeft) (mul_le_mul' le_rfl hRight)

end
end BoseEinstein.MarkedSegment


