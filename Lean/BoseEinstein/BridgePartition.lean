import BoseEinstein.KernelOperator
import BoseEinstein.PathRestriction

/-!
# Bridge kernels on a partition of the labels

The independent winding and bridge variables split into products over
the two sets of labels. In particular, removing the interactions incident
to a cycle bounds a joint endpoint kernel by the bath kernel times the
free kernel on the removed labels.
-/

namespace BoseEinstein

open MeasureTheory Filter ProbabilityTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

def splitPi {I J K A : Type*} [MeasurableSpace A] (e : I ⊕ J ≃ K) :
    (K → A) ≃ᵐ (I → A) × (J → A) :=
  (MeasurableEquiv.piCongrLeft (fun _ : I ⊕ J ↦ A) e.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ : I ⊕ J ↦ A)

@[simp] theorem splitPi_fst_apply {I J K A : Type*} [MeasurableSpace A]
    (e : I ⊕ J ≃ K) (x : K → A) (i : I) : (splitPi e x).1 i = x (e (.inl i)) := by
  simp [splitPi, MeasurableEquiv.coe_sumPiEquivProdPi, MeasurableEquiv.coe_piCongrLeft,
    Equiv.sumPiEquivProdPi, Equiv.piCongrLeft_apply_eq_cast]

@[simp] theorem splitPi_snd_apply {I J K A : Type*} [MeasurableSpace A]
    (e : I ⊕ J ≃ K) (x : K → A) (j : J) : (splitPi e x).2 j = x (e (.inr j)) := by
  simp [splitPi, MeasurableEquiv.coe_sumPiEquivProdPi, MeasurableEquiv.coe_piCongrLeft,
    Equiv.sumPiEquivProdPi, Equiv.piCongrLeft_apply_eq_cast]

theorem measurePreserving_splitPi {I J K A : Type*} [Fintype I] [Fintype J] [Fintype K]
    [MeasurableSpace A] (μ : Measure A) [SigmaFinite μ] (e : I ⊕ J ≃ K) :
    MeasurePreserving (splitPi e)
      (Measure.pi fun _ : K ↦ μ) ((Measure.pi fun _ : I ↦ μ).prod (Measure.pi fun _ : J ↦ μ)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ J ↦ μ)).comp
    (measurePreserving_piCongrLeft (fun _ : I ⊕ J ↦ μ) e.symm)

def directionPartition {b : Box} {k l : ℕ} (e : Fin k ⊕ Fin l ≃ Fin b.particles) :
    (Direction (b.withParticles k) ⊕ Direction (b.withParticles l)) ≃ Direction b :=
  (Equiv.sumProdDistrib (Fin k) (Fin l) (Fin 3)).symm.trans
    (e.prodCongr (Equiv.refl (Fin 3)))

private theorem directionPartition_inl {b : Box} {k l : ℕ} (e : Fin k ⊕ Fin l ≃ Fin b.particles)
    (i : Direction (b.withParticles k)) : directionPartition e (.inl i) = (e (.inl i.1), i.2) := by
  rcases i with ⟨i, j⟩
  rfl

private theorem directionPartition_inr {b : Box} {k l : ℕ} (e : Fin k ⊕ Fin l ≃ Fin b.particles)
    (j : Direction (b.withParticles l)) : directionPartition e (.inr j) = (e (.inr j.1), j.2) := by
  rcases j with ⟨i, j⟩
  rfl

theorem splitPi_direction_fst {b : Box} {k l : ℕ} {S : Type*} [MeasurableSpace S]
    (e : Fin k ⊕ Fin l ≃ Fin b.particles) (x : Direction b → S) :
    (splitPi (directionPartition e) x).1 = fun i ↦ x (e (.inl i.1), i.2) := by
  funext i
  rw [splitPi_fst_apply, directionPartition_inl]

theorem splitPi_direction_snd {b : Box} {k l : ℕ} {S : Type*} [MeasurableSpace S]
    (e : Fin k ⊕ Fin l ≃ Fin b.particles) (x : Direction b → S) :
    (splitPi (directionPartition e) x).2 = fun j ↦ x (e (.inr j.1), j.2) := by
  funext j
  rw [splitPi_snd_apply, directionPartition_inr]

def restrictEndpoints (b : Box) {k : ℕ} (a : Fin k → Fin b.particles)
    (p : LabelledEndpoints b) : LabelledEndpoints (b.withParticles k) :=
  (restrictConfiguration b a p.1, restrictConfiguration b a p.2)

theorem restrict_windingDisplacement (b : Box) {k : ℕ} (a : Fin k → Fin b.particles)
    (p : LabelledEndpoints b) (n : Direction b → ℤ) (i : Direction (b.withParticles k)) :
    windingDisplacement (b.withParticles k) (restrictEndpoints b a p) (fun j ↦ n (a j.1, j.2)) i =
      windingDisplacement b p n (a i.1, i.2) := rfl

theorem restrict_bridgeTrajectory (b : Box) {k : ℕ} (a : Fin k → Fin b.particles)
    (t : ℝ) (X : Configuration b) (z : ConfigurationDisplacement b) (β : CoordinatePaths b.particles) :
    restrictConfigurationPath b a (bridgeTrajectory b t ((z, β), X)) =
      bridgeTrajectory (b.withParticles k) t
        (((fun i ↦ z (a i.1, i.2)), (fun i ↦ β (a i.1, i.2))), restrictConfiguration b a X) := by
  ext s i j
  rfl

theorem bridgeEndpointKernel_mono_weight (b : Box) (t : ℝ) (p : LabelledEndpoints b)
    {f g : ConfigurationPath b.particles b.side → ℝ≥0∞} (h : ∀ ω, f ω ≤ g ω) :
    bridgeEndpointKernel b t f p ≤ bridgeEndpointKernel b t g p :=
  ENNReal.tsum_le_tsum (fun _ ↦ mul_le_mul_of_nonneg_left (lintegral_mono (fun _ ↦ h _)) zero_le)

theorem displacementPDF_split (b : Box) {k l : ℕ} (e : Fin k ⊕ Fin l ≃ Fin b.particles)
    (t : ℝ) (p : LabelledEndpoints b) (n : Direction b → ℤ) :
    displacementPDF b t (windingDisplacement b p n) =
      displacementPDF (b.withParticles k) t (windingDisplacement (b.withParticles k)
        (restrictEndpoints b (fun i ↦ e (.inl i)) p) (splitPi (directionPartition e) n).1) *
      displacementPDF (b.withParticles l) t (windingDisplacement (b.withParticles l)
        (restrictEndpoints b (fun j ↦ e (.inr j)) p) (splitPi (directionPartition e) n).2) := by
  let G (i : Direction b) := gaussianPDF 0 (2 * t).toNNReal (windingDisplacement b p n i)
  change (∏ i, G i) = _
  rw [← (directionPartition e).prod_comp G, Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    change G (directionPartition e (.inl i)) = gaussianPDF 0 (2 * t).toNNReal
      (windingDisplacement (b.withParticles k) (restrictEndpoints b (fun j ↦ e (.inl j)) p)
        (splitPi (directionPartition e) n).1 i)
    rw [splitPi_direction_fst, restrict_windingDisplacement, directionPartition_inl]
  · apply Finset.prod_congr rfl
    intro i _
    change G (directionPartition e (.inr i)) = gaussianPDF 0 (2 * t).toNNReal
      (windingDisplacement (b.withParticles l) (restrictEndpoints b (fun j ↦ e (.inr j)) p)
        (splitPi (directionPartition e) n).2 i)
    rw [splitPi_direction_snd, restrict_windingDisplacement, directionPartition_inr]

private theorem bridgeWeightAverage_split (b : Box) {k l : ℕ} (e : Fin k ⊕ Fin l ≃ Fin b.particles)
    (t : ℝ) (X : Configuration b) (z : ConfigurationDisplacement b)
    {w₁ : ConfigurationPath k b.side → ℝ≥0∞} {w₂ : ConfigurationPath l b.side → ℝ≥0∞}
    (h₁ : Measurable w₁) (h₂ : Measurable w₂) :
    bridgeWeightAverage b t (fun ω ↦ w₁ (restrictConfigurationPath b (fun i ↦ e (.inl i)) ω) *
      w₂ (restrictConfigurationPath b (fun j ↦ e (.inr j)) ω)) X z =
    bridgeWeightAverage (b.withParticles k) t w₁ (restrictConfiguration b (fun i ↦ e (.inl i)) X)
      (splitPi (directionPartition e) z).1 *
    bridgeWeightAverage (b.withParticles l) t w₂ (restrictConfiguration b (fun j ↦ e (.inr j)) X)
      (splitPi (directionPartition e) z).2 := by
  let F (β : CoordinatePaths k) := w₁ (bridgeTrajectory (b.withParticles k) t
    (((splitPi (directionPartition e) z).1, β), restrictConfiguration b (fun i ↦ e (.inl i)) X))
  let G (β : CoordinatePaths l) := w₂ (bridgeTrajectory (b.withParticles l) t
    (((splitPi (directionPartition e) z).2, β), restrictConfiguration b (fun j ↦ e (.inr j)) X))
  let E := splitPi (A := C(Time, ℝ)) (directionPartition e)
  have hP : MeasurePreserving E (coordinateBridge b.particles)
      ((coordinateBridge k).prod (coordinateBridge l)) :=
    measurePreserving_splitPi bridgeLaw (directionPartition e)
  have hF : Measurable F := h₁.comp ((continuous_bridgeTrajectory (b.withParticles k) t).measurable.comp
    ((measurable_const.prodMk measurable_id).prodMk measurable_const))
  have hG : Measurable G := h₂.comp ((continuous_bridgeTrajectory (b.withParticles l) t).measurable.comp
    ((measurable_const.prodMk measurable_id).prodMk measurable_const))
  calc
    _ = ∫⁻ β, F (E β).1 * G (E β).2 ∂coordinateBridge b.particles := by
      apply lintegral_congr
      intro β
      simp only [F, G, E, restrict_bridgeTrajectory, splitPi_direction_fst, splitPi_direction_snd]
    _ = ∫⁻ p : CoordinatePaths k × CoordinatePaths l, F p.1 * G p.2
        ∂(coordinateBridge k).prod (coordinateBridge l) :=
      hP.lintegral_comp_emb E.measurableEmbedding (fun p : CoordinatePaths k × CoordinatePaths l ↦ F p.1 * G p.2)
    _ = _ := lintegral_prod_mul hF.aemeasurable hG.aemeasurable

set_option maxHeartbeats 650000 in
/-- Independent bridge weights on two sets of labels give a product kernel. -/
theorem bridgeEndpointKernel_split (b : Box) {k l : ℕ} (e : Fin k ⊕ Fin l ≃ Fin b.particles)
    (t : ℝ) (p : LabelledEndpoints b)
    {w₁ : ConfigurationPath k b.side → ℝ≥0∞} {w₂ : ConfigurationPath l b.side → ℝ≥0∞}
    (h₁ : Measurable w₁) (h₂ : Measurable w₂) :
    bridgeEndpointKernel b t (fun ω ↦ w₁ (restrictConfigurationPath b (fun i ↦ e (.inl i)) ω) *
      w₂ (restrictConfigurationPath b (fun j ↦ e (.inr j)) ω)) p =
    bridgeEndpointKernel (b.withParticles k) t w₁ (restrictEndpoints b (fun i ↦ e (.inl i)) p) *
      bridgeEndpointKernel (b.withParticles l) t w₂ (restrictEndpoints b (fun j ↦ e (.inr j)) p) := by
  let A := b.withParticles k
  let B := b.withParticles l
  let p₁ := restrictEndpoints b (fun i ↦ e (.inl i)) p
  let p₂ := restrictEndpoints b (fun j ↦ e (.inr j)) p
  let E := splitPi (A := ℤ) (directionPartition e)
  let F (n : Direction A → ℤ) :=
    displacementPDF A t (windingDisplacement A p₁ n) *
      bridgeWeightAverage A t w₁ p₁.1 (windingDisplacement A p₁ n)
  let G (n : Direction B → ℤ) :=
    displacementPDF B t (windingDisplacement B p₂ n) *
      bridgeWeightAverage B t w₂ p₂.1 (windingDisplacement B p₂ n)
  change _ = (∑' n, F n) * (∑' n, G n)
  calc
    _ = ∑' n : Direction b → ℤ, F (E n).1 * G (E n).2 := by
      apply tsum_congr
      intro n
      rw [displacementPDF_split b e, bridgeWeightAverage_split b e t _ _ h₁ h₂]
      have h₁z : (splitPi (directionPartition e) (windingDisplacement b p n)).1 =
          windingDisplacement A p₁ (E n).1 := by
        funext i
        change ((splitPi (directionPartition e) (windingDisplacement b p n)).1 i) =
          windingDisplacement A p₁ (splitPi (directionPartition e) n).1 i
        rw [splitPi_fst_apply, directionPartition_inl, splitPi_direction_fst, restrict_windingDisplacement]
      have h₂z : (splitPi (directionPartition e) (windingDisplacement b p n)).2 =
          windingDisplacement B p₂ (E n).2 := by
        funext i
        change ((splitPi (directionPartition e) (windingDisplacement b p n)).2 i) =
          windingDisplacement B p₂ (splitPi (directionPartition e) n).2 i
        rw [splitPi_snd_apply, directionPartition_inr, splitPi_direction_snd, restrict_windingDisplacement]
      rw [h₁z, h₂z]
      dsimp only [F, G, A, B, p₁, p₂, E, restrictEndpoints]
      ac_rfl
    _ = ∑' p : (Direction A → ℤ) × (Direction B → ℤ), F p.1 * G p.2 :=
      E.toEquiv.tsum_eq (fun p : (Direction A → ℤ) × (Direction B → ℤ) ↦ F p.1 * G p.2)
    _ = _ := by
      rw [ENNReal.tsum_prod' (f := fun p : (Direction A → ℤ) × (Direction B → ℤ) ↦ F p.1 * G p.2)]
      simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right]

/-- The free endpoint kernel with the same reference volume as the interacting one. -/
def freeEndpointKernel (b : Box) (t : ℝ) (p : LabelledEndpoints b) : ℝ≥0∞ :=
  bridgeEndpointKernel b t (fun _ ↦ 1) p

/-- Dropping the interactions of the right-hand set of labels leaves the
interacting bath kernel on the left and a free kernel on the right. -/
theorem bridgeEndpointKernel_interaction_le_bath_mul_free (b : Box) {k l : ℕ}
    (e : Fin k ⊕ Fin l ≃ Fin b.particles) (v : Interaction) {t : ℝ} (ht : 0 ≤ t)
    (p : LabelledEndpoints b) :
    bridgeEndpointKernel b t (interactionPathWeight b v t) p ≤
      bridgeEndpointKernel (b.withParticles k) t (interactionPathWeight (b.withParticles k) v t)
        (restrictEndpoints b (fun i ↦ e (.inl i)) p) *
      freeEndpointKernel (b.withParticles l) t (restrictEndpoints b (fun j ↦ e (.inr j)) p) := by
  let I : Fin k ↪ Fin b.particles :=
    ⟨fun i ↦ e (.inl i), fun _ _ h ↦ Sum.inl.inj (e.injective h)⟩
  let w₁ := interactionPathWeight (b.withParticles k) v t
  let w₂ : ConfigurationPath l b.side → ℝ≥0∞ := fun _ ↦ 1
  calc
    _ ≤ bridgeEndpointKernel b t (fun ω ↦
        w₁ (restrictConfigurationPath b (fun i ↦ e (.inl i)) ω) *
          w₂ (restrictConfigurationPath b (fun j ↦ e (.inr j)) ω)) p :=
      bridgeEndpointKernel_mono_weight b t p (fun ω ↦ by
        simp only [w₂, mul_one]
        change interactionPathWeight b v t ω ≤ w₁ (restrictConfigurationPath b I ω)
        exact interactionPathWeight_le_restrict b v ht I ω)
    _ = _ := bridgeEndpointKernel_split b e t p
      (measurable_interactionPathWeight (b.withParticles k) v t)
      (measurable_const : Measurable w₂)

theorem interactionKernel_le_bath_mul_free (b : Box) {k l : ℕ}
    (e : Fin k ⊕ Fin l ≃ Fin b.particles) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (p : LabelledEndpoints b) :
    interactionKernel b v t p ≤
      interactionKernel (b.withParticles k) v t (restrictEndpoints b (fun i ↦ e (.inl i)) p) *
      (freeEndpointKernel (b.withParticles l) t (restrictEndpoints b (fun j ↦ e (.inr j)) p)).toReal := by
  obtain ⟨C₁, h₁, hC₁⟩ := bridgeEndpointKernel_bounded (b.withParticles k) ht
    (interactionPathWeight_le_one (b.withParticles k) v ht.le)
  obtain ⟨C₂, h₂, hC₂⟩ := bridgeEndpointKernel_bounded (b.withParticles l) ht
    (fun _ ↦ le_rfl (a := (1 : ℝ≥0∞)))
  have h := bridgeEndpointKernel_interaction_le_bath_mul_free b e v ht.le p
  have h₁' := ((hC₁ (restrictEndpoints b (fun i ↦ e (.inl i)) p)).trans_lt h₁.lt_top).ne
  have h₂' := ((hC₂ (restrictEndpoints b (fun j ↦ e (.inr j)) p)).trans_lt h₂.lt_top).ne
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top h₁' h₂') h).trans_eq ENNReal.toReal_mul

end
end BoseEinstein
