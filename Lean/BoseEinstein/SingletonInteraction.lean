import BoseEinstein.ClosedCycleInsertion
import BoseEinstein.HalfPeriodBranchMarginal

/-!
# Exact singleton interaction factorization

Both half-bridges contribute to the interaction of the inserted singleton
with the bath. The factorization keeps all windings and uses the actual
weight of a bounded repulsion.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Interaction of a configuration with a single position on the same torus. -/
def singletonPairEnergy (b : Box) (w : BoundedRepulsion) (X : Configuration b) (y : Torus b.side) : ℝ :=
  ∑ i, w.periodize b.side (X i - y)

theorem singletonPairEnergy_nonneg (b : Box) (w : BoundedRepulsion)
    (X : Configuration b) (y : Torus b.side) : 0 ≤ singletonPairEnergy b w X y :=
  Finset.sum_nonneg (fun _ _ ↦ w.periodize_nonneg _ _)

theorem singletonPairEnergy_le (b : Box) (w : BoundedRepulsion) {C : ℝ}
    (hC : ∀ z, w.periodize b.side z ≤ C) (X : Configuration b) (y : Torus b.side) :
    singletonPairEnergy b w X y ≤ b.particles * C := by
  unfold singletonPairEnergy
  calc
    _ ≤ ∑ _i : Fin b.particles, C := Finset.sum_le_sum (fun _ _ ↦ hC _)
    _ = _ := by simp [nsmul_eq_mul]

theorem measurable_singletonPairEnergy (b : Box) (w : BoundedRepulsion) :
    Measurable (fun q : Configuration b × Torus b.side ↦ singletonPairEnergy b w q.1 q.2) := by
  apply Finset.measurable_sum
  intro i _
  exact (w.measurable_periodize b.side).comp
    (((measurable_pi_apply i).comp measurable_fst).sub measurable_snd)

private theorem measurable_pathPairing (b : Box) :
    Measurable (fun q : (ConfigurationPath b.particles b.side ×
      ConfigurationPath 1 b.side) × Time ↦ (q.1.1 q.2, q.1.2 q.2 0)) := by
  apply Continuous.measurable
  exact (continuous_fst.fst.eval continuous_snd).prodMk
    ((continuous_apply (0 : Fin 1)).comp (continuous_fst.snd.eval continuous_snd))

/-- Time average of the cross energy on one synchronized half of the paths. -/
def singletonBranchMeanEnergy (b : Box) (w : BoundedRepulsion)
    (ω : ConfigurationPath b.particles b.side) (η : ConfigurationPath 1 b.side) : ℝ :=
  ∫ u : Time, singletonPairEnergy b w (ω u) (η u 0)

theorem measurable_singletonBranchMeanEnergy (b : Box) (w : BoundedRepulsion) :
    Measurable (fun q : ConfigurationPath b.particles b.side × ConfigurationPath 1 b.side ↦
      singletonBranchMeanEnergy b w q.1 q.2) := by
  have hm := (measurable_singletonPairEnergy b w).comp (measurable_pathPairing b)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Time))).measurable

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
theorem integrable_singletonBranchEnergy (b : Box) (w : BoundedRepulsion)
    (ω : ConfigurationPath b.particles b.side) (η : ConfigurationPath 1 b.side) :
    Integrable (fun u : Time ↦ singletonPairEnergy b w (ω u) (η u 0)) := by
  obtain ⟨C, _, hC⟩ := w.periodize_bounded b.side
  let P (u : Time) : Configuration b × Torus b.side := (ω u, η u 0)
  let G (q : Configuration b × Torus b.side) := singletonPairEnergy b w q.1 q.2
  have hPath : Continuous P :=
    ω.continuous.prodMk ((continuous_apply (0 : Fin 1)).comp η.continuous)
  have hG : Measurable G := measurable_singletonPairEnergy b w
  have hm : Measurable (G ∘ P) := hG.comp hPath.measurable
  have hI : Integrable (fun _ : Time ↦ (b.particles : ℝ) * C) (volume : Measure Time) :=
    integrable_const _
  have hN (u : Time) : ‖(G ∘ P) u‖ ≤ (b.particles : ℝ) * C := by
    change ‖singletonPairEnergy b w (ω u) (η u 0)‖ ≤ _
    rw [Real.norm_of_nonneg (singletonPairEnergy_nonneg b w _ _)]
    exact singletonPairEnergy_le b w hC _ _
  change Integrable (G ∘ P) (volume : Measure Time)
  exact hI.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hN)

theorem singletonBranchMeanEnergy_nonneg (b : Box) (w : BoundedRepulsion)
    (ω : ConfigurationPath b.particles b.side) (η : ConfigurationPath 1 b.side) :
    0 ≤ singletonBranchMeanEnergy b w ω η :=
  integral_nonneg (fun _ ↦ singletonPairEnergy_nonneg b w _ _)

/-- The two synchronized bridge branches of the bath, oriented from the common cut. -/
def singletonBathBranches (b : Box) (t : ℝ) (p : CanonicalLoopSample b) :
    ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side :=
  (loopBranchPath b t p.2.1 p.2.2.1,
    loopBranchPath b t (p.2.1.1, relabelConfiguration b p.1 p.2.1.2) p.2.2.2)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
theorem measurable_singletonBathBranches (b : Box) (t : ℝ) :
    Measurable (singletonBathBranches b t) := by
  let P := CanonicalLoopSample b
  let V := Configuration b
  let R := LabelledEndpoints b × LoopBranch b
  let A (p : P) : R := (p.2.1, p.2.2.1)
  let B (p : P) : R := ((p.2.1.1, relabelConfiguration b p.1 p.2.1.2), p.2.2.2)
  have hR : Measurable (fun q : Equiv.Perm (Fin b.particles) × V ↦ relabelConfiguration b q.1 q.2) :=
    measurable_from_prod_countable_right (fun σ ↦ (relabelConfiguration b σ).measurable)
  have hR' : Measurable (fun p : P ↦ relabelConfiguration b p.1 p.2.1.2) :=
    hR.comp (measurable_fst.prodMk measurable_snd.fst.snd)
  have hA : Measurable A := measurable_snd.fst.prodMk measurable_snd.snd.fst
  have hB : Measurable B := (measurable_snd.fst.fst.prodMk hR').prodMk measurable_snd.snd.snd
  let W (q : R) := loopBranchPath b t q.1 q.2
  have hW : Measurable W := measurable_loopBranchPath b t
  change Measurable (fun p : P ↦ (W (A p), W (B p)))
  exact (hW.comp hA).prodMk (hW.comp hB)

/-- The inserted singleton has the identity closing permutation. -/
def singletonInsertedBranches (b : Box) (t : ℝ) (p : LoopPathSample (b.withParticles 1)) :
    ConfigurationPath 1 b.side × ConfigurationPath 1 b.side :=
  (loopBranchPath (b.withParticles 1) t p.1 p.2.1,
    loopBranchPath (b.withParticles 1) t p.1 p.2.2)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
theorem measurable_singletonInsertedBranches (b : Box) (t : ℝ) :
    Measurable (singletonInsertedBranches b t) := by
  let A := b.withParticles 1
  let P := LoopPathSample A
  let R := LabelledEndpoints A × LoopBranch A
  let f (p : P) : R := (p.1, p.2.1)
  let g (p : P) : R := (p.1, p.2.2)
  have hf : Measurable f := measurable_fst.prodMk measurable_snd.fst
  have hg : Measurable g := measurable_fst.prodMk measurable_snd.snd
  let W (q : R) := loopBranchPath A t q.1 q.2
  have hW : Measurable W := measurable_loopBranchPath A t
  change Measurable (fun p : P ↦ (W (f p), W (g p)))
  exact (hW.comp hf).prodMk (hW.comp hg)

/-- The physical cross action of the two synchronized half-bridges. -/
def singletonCrossAction (b : Box) (w : BoundedRepulsion) (t : ℝ)
    (p : CanonicalLoopSample b) (η : LoopPathSample (b.withParticles 1)) : ℝ :=
  let X := singletonBathBranches b t p
  let Y := singletonInsertedBranches b t η
  t * singletonBranchMeanEnergy b w X.1 Y.1 + t * singletonBranchMeanEnergy b w X.2 Y.2

theorem measurable_singletonCrossAction (b : Box) (w : BoundedRepulsion) (t : ℝ) :
    Measurable (fun q : CanonicalLoopSample b × LoopPathSample (b.withParticles 1) ↦
      singletonCrossAction b w t q.1 q.2) := by
  have hX := (measurable_singletonBathBranches b t).comp (measurable_fst :
    Measurable (fun q : CanonicalLoopSample b × LoopPathSample (b.withParticles 1) ↦ q.1))
  have hY := (measurable_singletonInsertedBranches b t).comp (measurable_snd :
    Measurable (fun q : CanonicalLoopSample b × LoopPathSample (b.withParticles 1) ↦ q.2))
  have hM := measurable_singletonBranchMeanEnergy b w
  exact ((hM.comp (hX.fst.prodMk hY.fst)).const_mul t).add
    ((hM.comp (hX.snd.prodMk hY.snd)).const_mul t)

theorem singletonCrossAction_nonneg (b : Box) (w : BoundedRepulsion) {t : ℝ} (ht : 0 ≤ t)
    (p : CanonicalLoopSample b) (η : LoopPathSample (b.withParticles 1)) :
    0 ≤ singletonCrossAction b w t p η :=
  add_nonneg (mul_nonneg ht (singletonBranchMeanEnergy_nonneg b w _ _))
    (mul_nonneg ht (singletonBranchMeanEnergy_nonneg b w _ _))

def singletonCrossWeight (b : Box) (w : BoundedRepulsion) (t : ℝ)
    (p : CanonicalLoopSample b) (η : LoopPathSample (b.withParticles 1)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-singletonCrossAction b w t p η))

theorem measurable_singletonCrossWeight (b : Box) (w : BoundedRepulsion) (t : ℝ) :
    Measurable (fun q : CanonicalLoopSample b × LoopPathSample (b.withParticles 1) ↦
      singletonCrossWeight b w t q.1 q.2) :=
  (Real.continuous_exp.measurable.comp (measurable_singletonCrossAction b w t).neg).ennreal_ofReal

theorem singletonCrossWeight_le_one (b : Box) (w : BoundedRepulsion) {t : ℝ} (ht : 0 ≤ t)
    (p : CanonicalLoopSample b) (η : LoopPathSample (b.withParticles 1)) :
    singletonCrossWeight b w t p η ≤ 1 := by
  rw [singletonCrossWeight, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (singletonCrossAction_nonneg b w ht p η)))

theorem singletonPairEnergy_split (b : Box) (w : BoundedRepulsion) {m : ℕ}
    (e : Fin m ⊕ Fin 1 ≃ Fin b.particles) (X : Configuration b) :
    (Interaction.bounded w).pairEnergy b X =
      (Interaction.bounded w).pairEnergy (b.withParticles m)
        (restrictConfiguration b (fun i ↦ e (.inl i)) X) +
      singletonPairEnergy (b.withParticles m) w
        (restrictConfiguration b (fun i ↦ e (.inl i)) X) (X (e (.inr 0))) := by
  classical
  let F (i j : Fin b.particles) := if i ≠ j then w.periodize b.side (X i - X j) else 0
  have hsum : (∑ i, ∑ j, F i j) = ∑ i, ∑ j, F (e i) (e j) := by
    calc
      _ = ∑ i : Fin b.particles, ∑ j : Fin m ⊕ Fin 1, F i (e j) :=
        Finset.sum_congr rfl (fun i _ ↦ (e.sum_comp (F i)).symm)
      _ = _ := (e.sum_comp (fun i ↦ ∑ j : Fin m ⊕ Fin 1, F i (e j))).symm
  have hs (i : Fin m) :
      w.periodize b.side (X (e (.inr 0)) - X (e (.inl i))) =
        w.periodize b.side (X (e (.inl i)) - X (e (.inr 0))) := by
    rw [← neg_sub, w.periodize_neg]
  have hL := twice_boundedPairEnergy b w X
  change 2 * (Interaction.bounded w).pairEnergy b X = ∑ i, ∑ j, F i j at hL
  rw [hsum, Fintype.sum_sum_type] at hL
  simp_rw [Fintype.sum_sum_type] at hL
  have hB := twice_boundedPairEnergy (b.withParticles m) w
    (restrictConfiguration b (fun i ↦ e (.inl i)) X)
  have hne (i j : Fin m ⊕ Fin 1) : e i ≠ e j ↔ i ≠ j := e.injective.ne_iff
  simp only [F, hne] at hL
  simp [hs, Finset.sum_add_distrib] at hL
  change _ = _ + ∑ i : Fin m, w.periodize b.side (X (e (.inl i)) - X (e (.inr 0)))
  change 2 * _ = (∑ i : Fin m, ∑ j : Fin m,
    if i ≠ j then w.periodize b.side (X (e (.inl i)) - X (e (.inl j))) else 0) at hB
  simp only [ne_eq, ite_not] at hB
  linarith

private theorem integrable_singletonFactorization_pairEnergy (b : Box) (w : BoundedRepulsion)
    (ω : ConfigurationPath b.particles b.side) :
    Integrable (fun u : Time ↦ (Interaction.bounded w).pairEnergy b (ω u)) := by
  obtain ⟨C, _, hC⟩ := (Interaction.bounded w).pairEnergy_bounded b
  refine (integrable_const C).mono'
    (((Interaction.bounded w).measurable_pairEnergy b).comp ω.continuous.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun u ↦ ?_))
  rw [Real.norm_of_nonneg ((Interaction.bounded w).pairEnergy_nonneg b _)]
  exact hC _

theorem loopBranchPath_restrict (b : Box) (t : ℝ) {k : ℕ}
    (a : Fin k → Fin b.particles) (p : LabelledEndpoints b) (r : LoopBranch b) :
    restrictConfigurationPath b a (loopBranchPath b t p r) =
      loopBranchPath (b.withParticles k) t (restrictEndpoints b a p)
        (fun i ↦ r.1 (a i.1, i.2), fun i ↦ r.2 (a i.1, i.2)) := by
  rw [loopBranchPath, restrict_bridgeTrajectory, loopBranchPath]
  rw [funext (restrict_windingDisplacement b a p r.1)]
  rfl

set_option maxHeartbeats 500000 in
private theorem loopBranchWeight_singleton_factorization (b : Box) (w : BoundedRepulsion) (t : ℝ)
    {m : ℕ} (e : Fin m ⊕ Fin 1 ≃ Fin b.particles) (p : LabelledEndpoints b) (r : LoopBranch b) :
    let A := b.withParticles m
    let B := b.withParticles 1
    let P := splitLoopEndpoints b e p
    let R := splitLoopBranch b e r
    loopBranchWeight b (.bounded w) t p r =
      loopBranchWeight A (.bounded w) t P.1 R.1 * freeLoopBranchWeight B t P.2 R.2 *
        ENNReal.ofReal (Real.exp (-t * singletonBranchMeanEnergy A w
          (loopBranchPath A t P.1 R.1) (loopBranchPath B t P.2 R.2))) := by
  let A := b.withParticles m
  let B := b.withParticles 1
  let P := splitLoopEndpoints b e p
  let R := splitLoopBranch b e r
  let X := loopBranchPath b t p r
  let Y := loopBranchPath A t P.1 R.1
  let z := loopBranchPath B t P.2 R.2
  have hY : restrictConfigurationPath b (fun i ↦ e (.inl i)) X = Y := by
    dsimp only [X, Y, P, R, A]
    rw [splitLoopEndpoints_fst, splitLoopBranch_fst, loopBranchPath_restrict]
  have hz : restrictConfigurationPath b (fun i ↦ e (.inr i)) X = z := by
    dsimp only [X, z, P, R, B]
    rw [splitLoopEndpoints_snd, splitLoopBranch_snd, loopBranchPath_restrict]
  have hE (u : Time) : (Interaction.bounded w).pairEnergy b (X u) =
      (Interaction.bounded w).pairEnergy A (Y u) + singletonPairEnergy A w (Y u) (z u 0) := by
    rw [← hY, ← hz, restrictConfigurationPath_apply, restrictConfigurationPath_apply]
    exact singletonPairEnergy_split b w e (X u)
  have hI : (∫ u : Time, (Interaction.bounded w).pairEnergy b (X u)) =
      (∫ u : Time, (Interaction.bounded w).pairEnergy A (Y u)) + singletonBranchMeanEnergy A w Y z := by
    simp_rw [hE]
    exact integral_add (integrable_singletonFactorization_pairEnergy A w Y)
      (integrable_singletonBranchEnergy A w Y z)
  have hG : displacementPDF b t (windingDisplacement b p r.1) =
      displacementPDF A t (windingDisplacement A P.1 R.1.1) *
        displacementPDF B t (windingDisplacement B P.2 R.2.1) := by
    have hR₁ : R.1.1 = (splitPi (directionPartition e) r.1).1 := rfl
    have hR₂ : R.2.1 = (splitPi (directionPartition e) r.1).2 := rfl
    rw [hR₁, hR₂]
    simpa only [A, B, P, splitLoopEndpoints_fst, splitLoopEndpoints_snd] using
      displacementPDF_split b e t p r.1
  change displacementPDF b t (windingDisplacement b p r.1) *
      ENNReal.ofReal (Real.exp (-t * ∫ u : Time, (Interaction.bounded w).pairEnergy b (X u))) =
    (displacementPDF A t (windingDisplacement A P.1 R.1.1) *
      ENNReal.ofReal (Real.exp (-t * ∫ u : Time, (Interaction.bounded w).pairEnergy A (Y u)))) *
      displacementPDF B t (windingDisplacement B P.2 R.2.1) *
      ENNReal.ofReal (Real.exp (-t * singletonBranchMeanEnergy A w Y z))
  rw [hG, hI, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  ac_rfl

set_option maxHeartbeats 600000 in
theorem loopSampleWeight_singleton_factorization (b : Box) (w : BoundedRepulsion) (t : ℝ)
    {m : ℕ} (e : Fin m ⊕ Fin 1 ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i))) (hc : σ (e (.inr 0)) = e (.inr 0))
    (p : LoopPathSample b) :
    let A := b.withParticles m
    let B := b.withParticles 1
    let q := splitLoopPathSample b e p
    loopSampleWeight b (.bounded w) t σ p =
      (loopSampleWeight A (.bounded w) t τ q.1 * freeLoopSampleWeight B t 1 q.2) *
        singletonCrossWeight A w t (τ, q.1) q.2 := by
  let P : LabelledEndpoints b := (p.1.1, relabelConfiguration b σ p.1.2)
  let E := splitLoopEndpoints b e
  let F := splitLoopBranch b e
  let A := b.withParticles m
  let B := b.withParticles 1
  have h₁ := loopBranchWeight_singleton_factorization b w t e p.1 p.2.1
  have h₂ := loopBranchWeight_singleton_factorization b w t e P p.2.2
  have hB : (E P).1 = ((E p.1).1.1, relabelConfiguration A τ (E p.1).1.2) := by
    simp only [E, splitLoopEndpoints_fst, restrictEndpoints, P]
    rw [restrictConfiguration_relabel b (fun i ↦ e (.inl i)) σ τ hb]
  have hS (i : Fin 1) : σ (e (.inr i)) = e (.inr ((1 : Equiv.Perm (Fin 1)) i)) := by
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact hc
  have hC : (E P).2 = (E p.1).2 := by
    simp only [E, splitLoopEndpoints_snd, restrictEndpoints, P]
    rw [restrictConfiguration_relabel b (fun i ↦ e (.inr i)) σ 1 hS]
    rfl
  let X₁ := loopBranchPath A t (E p.1).1 (F p.2.1).1
  let X₂ := loopBranchPath A t ((E p.1).1.1, relabelConfiguration A τ (E p.1).1.2) (F p.2.2).1
  let Y₁ := loopBranchPath B t (E p.1).2 (F p.2.1).2
  let Y₂ := loopBranchPath B t (E p.1).2 (F p.2.2).2
  change loopBranchWeight b (.bounded w) t p.1 p.2.1 * loopBranchWeight b (.bounded w) t P p.2.2 =
    (loopBranchWeight A (.bounded w) t (E p.1).1 (F p.2.1).1 *
      loopBranchWeight A (.bounded w) t ((E p.1).1.1, relabelConfiguration A τ (E p.1).1.2) (F p.2.2).1 *
      (freeLoopBranchWeight B t (E p.1).2 (F p.2.1).2 * freeLoopBranchWeight B t (E p.1).2 (F p.2.2).2)) *
    ENNReal.ofReal (Real.exp (-(t * singletonBranchMeanEnergy A w X₁ Y₁ +
      t * singletonBranchMeanEnergy A w X₂ Y₂)))
  change _ = loopBranchWeight A (.bounded w) t (E p.1).1 (F p.2.1).1 *
    freeLoopBranchWeight B t (E p.1).2 (F p.2.1).2 *
      ENNReal.ofReal (Real.exp (-t * singletonBranchMeanEnergy A w X₁ Y₁)) at h₁
  change _ = loopBranchWeight A (.bounded w) t (E P).1 (F p.2.2).1 *
    freeLoopBranchWeight B t (E P).2 (F p.2.2).2 *
      ENNReal.ofReal (Real.exp (-t * singletonBranchMeanEnergy A w
        (loopBranchPath A t (E P).1 (F p.2.2).1) (loopBranchPath B t (E P).2 (F p.2.2).2))) at h₂
  rw [h₁, h₂, hB, hC, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), ← neg_mul, ← neg_mul]
  ac_rfl

/-- The free reference measure of the inserted singleton, including every winding. -/
def freeSingletonLoopMeasure (b : Box) (t : ℝ) : Measure (LoopPathSample (b.withParticles 1)) :=
  freePermutationLoopMeasure (b.withParticles 1) t 1

instance sfinite_freeSingletonLoopMeasure (b : Box) (t : ℝ) :
    SFinite (freeSingletonLoopMeasure b t) := by
  let _ := sfinite_loopPathReference (b.withParticles 1)
  unfold freeSingletonLoopMeasure freePermutationLoopMeasure
  infer_instance

end
end BoseEinstein
