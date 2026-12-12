import BoseEinstein.WarmTransportBathCenteredSegment
import BoseEinstein.WarmTransportBathSplice

/-! Independent exposed coordinates of simultaneous proper segment deletions. -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

open private WholePeriodCollection.bathLabel_not_removed measurable_wholePeriodBathEndpointKernel
  from BoseEinstein.CanonicalWholePeriodRemovedSegmentFubini

namespace WholePeriodCollection

variable {N m : ℕ} {σ : Equiv.Perm (Fin N)} (C : WholePeriodCollection σ m)

private theorem exposed_card : Fintype.card C.Exposed = C.starts.card + (N - C.starts.card * m) := by
  let _ : Fintype (↑(Set.range C.internalVertex)ᶜ) := C.instFintypeElemPositionIndexExposed
  have h₁ := Fintype.card_congr (Equiv.Set.sumCompl (Set.range C.internalVertex))
  have h₂ := Fintype.card_congr (Equiv.ofInjective C.internalVertex C.internalVertex_injective)
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← h₂,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at h₁
  change C.starts.card * (2 * m - 1) + Fintype.card C.Exposed = N + C.starts.card * m at h₁
  have hm := C.length_pos
  have hMul : C.starts.card * (2 * m - 1) + C.starts.card = 2 * (C.starts.card * m) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, show 2 * m - 1 + 1 = m + m by omega, Nat.mul_add, two_mul]
  have hSize : C.starts.card * m ≤ N := by
    have h := Fintype.card_congr C.labelSplit
    simp only [Fintype.card_sum, Fintype.card_fin] at h
    omega
  omega

private def exposedBathMap {d : ℕ} (a : Fin d ≃ C.starts) :
    Fin d ⊕ Fin (N - C.starts.card * m) → C.Exposed
  | .inl i => ⟨Sum.inl (a i).val, C.start_exposed (a i)⟩
  | .inr j => ⟨Sum.inl (C.labelSplit (.inl j)), C.bathStart_exposed j⟩

/-- One coordinate per segment start and one coordinate per retained bath
label exhaust the exposed volume. -/
def exposedBathEquiv {d : ℕ} (a : Fin d ≃ C.starts) :
    Fin d ⊕ Fin (N - C.starts.card * m) ≃ C.Exposed := by
  apply Equiv.ofBijective (C.exposedBathMap a)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro (i | j) (i' | j') h
    · exact congrArg Sum.inl (a.injective (Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))))
    · have he : (a i).val = C.labelSplit (.inl j') := Sum.inl.inj (congrArg Subtype.val h)
      exact (WholePeriodCollection.bathLabel_not_removed C j' (he ▸ C.start_mem_removedLegs (a i))).elim
    · have he : C.labelSplit (.inl j) = (a i').val := Sum.inl.inj (congrArg Subtype.val h)
      exact (WholePeriodCollection.bathLabel_not_removed C j (he.symm ▸ C.start_mem_removedLegs (a i'))).elim
    · exact congrArg Sum.inr (Sum.inl.inj (C.labelSplit.injective (Sum.inl.inj (congrArg Subtype.val h))))
  · have h := Fintype.card_congr a
    rw [Fintype.card_fin, Fintype.card_coe] at h
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, C.exposed_card, h]

end WholePeriodCollection

set_option maxHeartbeats 1500000 in
/-- The retained terminal labels are precisely the open pins. At every
closing hit, the corresponding start position replaces that terminal pin
before the bath permutation is applied. -/
theorem lintegral_bathEndpoint_mul_segments_eq_openBathSplice
    {N m d : ℕ} {σ : Equiv.Perm (Fin N)} (C : WholePeriodCollection σ m)
    (L : SideLength) (v : Interaction) (T : Temperature)
    (a : Fin d ≃ C.starts) (e : Fin d ↪ Fin (N - C.starts.card * m))
    (τ : Equiv.Perm (Fin (N - C.starts.card * m)))
    (hTerminal : ∀ i, C.labelSplit (.inl (e i)) = (σ ^ m) (a i).val)
    (hHit : ∀ j i, τ j = e i → σ (C.labelSplit (.inl j)) = (a i).val)
    (hMiss : ∀ j, τ j ∉ Set.range e → σ (C.labelSplit (.inl j)) = C.labelSplit (.inl (τ j)))
    (K : Torus L × Torus L → ℝ≥0∞) (hK : Measurable K) :
    let B : Box := ⟨N - C.starts.card * m, L⟩
    (∫⁻ z : C.ExposedArray L, wholePeriodBathEndpointKernel B v (T.val⁻¹ / 2)
        (C.bathEndpoints z).1 (C.bathEndpoints z).2 *
        (∏ s : C.starts, K ((C.segmentEndpoints z s).1 0, (C.segmentEndpoints z s).2 0))
      ∂Measure.pi (fun _ ↦ (volume : Measure (Torus L)))) =
    wholePeriodOpenBathSplice B v T e τ K := by
  intro B
  let E := C.exposedBathEquiv a
  let P : C.ExposedArray L ≃ᵐ Configuration (B.withParticles d) × Configuration B := splitPi E
  let μ : Measure (Torus L) := volume
  have hP : MeasurePreserving P (Measure.pi fun _ ↦ μ) (volume.prod volume) :=
    measurePreserving_splitPi μ E
  let G (p : Configuration (B.withParticles d) × Configuration B) :=
    wholePeriodBathEndpointKernel B v (T.val⁻¹ / 2) p.2
      (relabelConfiguration B τ (replaceBathPins B e p.1 p.2)) * ∏ i, K (p.1 i, p.2 (e i))
  have hG : Measurable G :=
    ((measurable_wholePeriodBathEndpointKernel B v _).comp
      (measurable_snd.prodMk ((relabelConfiguration B τ).measurable.comp
        (measurable_replaceBathPins B e)))).mul
      (Finset.measurable_fun_prod _ fun i _ ↦
        hK.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply (e i)).comp measurable_snd)))
  have hStart (z : C.ExposedArray L) (i : Fin d) :
      (C.segmentEndpoints z (a i)).1 0 = (P z).1 i := by
    change _ = (splitPi E z).1 i
    rw [splitPi_fst_apply]
    rfl
  have hBath₁ (z : C.ExposedArray L) : (C.bathEndpoints z).1 = (P z).2 := by
    funext j
    change _ = (splitPi E z).2 j
    rw [splitPi_snd_apply]
    rfl
  have hEnd (z : C.ExposedArray L) (i : Fin d) :
      (C.segmentEndpoints z (a i)).2 0 = (P z).2 (e i) := by
    rw [← hBath₁]
    apply congrArg z
    exact Subtype.ext (congrArg Sum.inl (hTerminal i).symm)
  have hBath₂ (z : C.ExposedArray L) : (C.bathEndpoints z).2 =
      relabelConfiguration B τ (replaceBathPins B e (P z).1 (P z).2) := by
    funext j
    rw [relabelConfiguration_apply]
    by_cases hj : τ j ∈ Set.range e
    · obtain ⟨i, hi⟩ := hj
      rw [← hi, replaceBathPins_hit, ← hStart]
      apply congrArg z
      exact Subtype.ext (congrArg Sum.inl (hHit j i hi.symm))
    · rw [replaceBathPins_miss B e _ _ hj, ← hBath₁]
      apply congrArg z
      exact Subtype.ext (congrArg Sum.inl (hMiss j hj))
  have hSegments (z : C.ExposedArray L) :
      (∏ s : C.starts, K ((C.segmentEndpoints z s).1 0, (C.segmentEndpoints z s).2 0)) =
        ∏ i, K ((P z).1 i, (P z).2 (e i)) := by
    calc
      _ = ∏ i, K ((C.segmentEndpoints z (a i)).1 0, (C.segmentEndpoints z (a i)).2 0) :=
        (a.prod_comp (fun s ↦ K ((C.segmentEndpoints z s).1 0, (C.segmentEndpoints z s).2 0))).symm
      _ = _ := Finset.prod_congr rfl fun i _ ↦ congrArg₂ (fun u w ↦ K (u, w)) (hStart z i) (hEnd z i)
  calc
    _ = ∫⁻ z, G (P z) ∂Measure.pi (fun _ ↦ μ) := by
      apply lintegral_congr
      intro z
      rw [hBath₁, hBath₂, hSegments]
    _ = _ := hP.lintegral_comp hG

/-- The fixed-permutation many-window bound, expressed in the finite
retained bath chart. -/
theorem lintegral_fixedPermutationLoopMeasure_centeredMarkWeights_le_openBathSplice
    (b : Box) (v : Interaction) (T : Temperature) (σ : Equiv.Perm (Fin b.particles)) (k : ℕ)
    (S : Finset (Fin b.particles))
    (hCuts : Function.Injective (fun q : S × Fin (2 * halfPieces k + 1) ↦
      wholeCut σ k q.1.val q.2.val)) {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (R : ℝ) (α : Icc (0 : ℝ) 1) {d : ℕ} :
    let C := wholePeriodCenteredCollection σ k S hCuts
    ∀ (a : Fin d ≃ C.starts)
    (e : Fin d ↪ Fin (b.particles - C.starts.card * halfPieces k))
    (τ : Equiv.Perm (Fin (b.particles - C.starts.card * halfPieces k))),
    (∀ i, C.labelSplit (.inl (e i)) = (σ ^ halfPieces k) (a i).val) →
    (∀ j i, τ j = e i → σ (C.labelSplit (.inl j)) = (a i).val) →
    (∀ j, τ j ∉ Set.range e → σ (C.labelSplit (.inl j)) = C.labelSplit (.inl (τ j))) →
    (∫⁻ p, ∏ x : S, wholePeriodMarkPieceWeight b.side k A R α
        (canonicalWholePeriodMarkPieces b T k x.val (σ, p))
      ∂fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ) ≤
      wholePeriodOpenBathSplice (b.withParticles (b.particles - C.starts.card * halfPieces k))
        v T e τ (Function.uncurry (wholePeriodCenteredPinMass b.side T k A R α)) := by
  intro C a e τ hTerminal hHit hMiss
  refine (lintegral_fixedPermutationLoopMeasure_centeredMarkWeights_le_segmentKernels
    b v T σ k S hCuts hA R α).trans_eq ?_
  let K := Function.uncurry (wholePeriodCenteredPinMass b.side T k A R α)
  have hK : Measurable K := measurable_wholePeriodCenteredPinMass b.side T k hA R α
  exact lintegral_bathEndpoint_mul_segments_eq_openBathSplice C b.side v T a e τ hTerminal hHit hMiss K hK

end
end BoseEinstein.MarkedSegment



