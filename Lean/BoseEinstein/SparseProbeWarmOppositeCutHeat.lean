import BoseEinstein.SparseProbeWarmOppositeCutRemoval
import BoseEinstein.SparseFieldColdRepulsivePairing

/-! Integrate the alternating scalar chain with its opposite-cut marker. -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private wholePeriodArcTailEquiv measurePreserving_wholePeriodArcTailEquiv wholePeriodArcTailEquiv_merge
  lintegral_openChainWeight_test_eq_pairing wholePeriodChainKernel
  wholePeriodConvolve from BoseEinstein.SparseFieldWholePeriodRemoval

noncomputable section

private def paritySplit (m n N : ℕ) (hm : m = (N + 1) / 2) (hn : n = N / 2) : Fin m ⊕ Fin n ≃ Fin N :=
  Equiv.ofBijective
    (Sum.elim (fun i ↦ ⟨2 * i.val, by have := i.isLt; omega⟩)
      (fun i ↦ ⟨2 * i.val + 1, by have := i.isLt; omega⟩)) (by
      constructor
      · intro i j h
        have ha := congrArg Fin.val h
        cases i <;> cases j
        · simp only [Sum.elim_inl] at ha
          exact congrArg Sum.inl (Fin.ext (by omega))
        · simp only [Sum.elim_inl, Sum.elim_inr] at ha
          omega
        · simp only [Sum.elim_inl, Sum.elim_inr] at ha
          omega
        · simp only [Sum.elim_inr] at ha
          exact congrArg Sum.inr (Fin.ext (by omega))
      · intro i
        have hi := i.isLt
        by_cases hEven : i.val % 2 = 0
        · exact ⟨.inl ⟨i.val / 2, by omega⟩, Fin.ext (by change 2 * (i.val / 2) = _; omega)⟩
        · exact ⟨.inr ⟨i.val / 2, by omega⟩, Fin.ext (by change 2 * (i.val / 2) + 1 = _; omega)⟩)

private theorem paritySplit_inl (m n N : ℕ) (hm : m = (N + 1) / 2) (hn : n = N / 2)
    (i : Fin m) : (paritySplit m n N hm hn (.inl i)).val = 2 * i.val := rfl

private theorem paritySplit_inr (m n N : ℕ) (hm : m = (N + 1) / 2) (hn : n = N / 2)
    (i : Fin n) : (paritySplit m n N hm hn (.inr i)).val = 2 * i.val + 1 := rfl

private theorem wholePeriodChainKernel_free_eq {L : SideLength} {t : ℝ} (ht : 0 < t) (n : ℕ) :
    wholePeriodChainKernel volume (fun p : Torus L × Torus L ↦ freeTorusHeatKernel L t p.1 p.2) n =
      fun p ↦ freeTorusHeatKernel L ((n + 1 : ℕ) * t) p.1 p.2 := by
  induction n with
  | zero => simp [wholePeriodChainKernel]
  | succ n hn =>
    rw [wholePeriodChainKernel, hn]
    funext p
    rw [wholePeriodConvolve, lintegral_freeTorusHeatKernel_convolution _ ht (by positivity)]
    congr 3
    push_cast
    ring

set_option maxHeartbeats 1250000 in
private theorem openChainWeight_paritySplit {X : Type*} {q : ℕ} [MeasurableSpace X]
    (K : X × X → ℝ≥0∞) (hSymm : ∀ x y : X, K (x, y) = K (y, x))
    (y z : X) (Z : Fin (2 * q + 1) → X) :
    let I := paritySplit (q + 1) q (2 * q + 1) (by omega) (by omega)
    let M := (splitPi I Z).1
    let Y := (splitPi I Z).2
    (∏ i : Fin (q + 1), K (M i, Fin.cons (α := fun _ ↦ X) y Y i) *
      K (M i, Fin.cons (α := fun _ ↦ X) z Y (finRotate (q + 1) i))) =
      openChainWeight K y (Fin.snoc (α := fun _ ↦ X) Z z) := by
  intro I M Y
  let J := paritySplit (q + 1) (q + 1) (2 * q + 1 + 1) (by omega) (by omega)
  let V := Fin.snoc (α := fun _ ↦ X) Z z
  let prev (i : Fin (2 * q + 1 + 1)) := Fin.cons (α := fun _ ↦ X) y V i.castSucc
  have hM₁ (i : Fin (q + 1)) : V (J (.inl i)) = M i := by
    have h : J (.inl i) = (I (.inl i)).castSucc := Fin.ext rfl
    dsimp only [V]
    rw [h, Fin.snoc_castSucc, show M i = Z (I (.inl i)) from splitPi_fst_apply I Z i]
  have hM₂ (i : Fin (q + 1)) : prev (J (.inr i)) = M i := by
    have hIndex : (J (.inr i)).castSucc = (J (.inl i)).succ := Fin.ext rfl
    dsimp only [prev]
    rw [hIndex, Fin.cons_succ, hM₁]
  have hY₁ (i : Fin (q + 1)) : prev (J (.inl i)) = Fin.cons (α := fun _ ↦ X) y Y i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have h : (J (.inl 0)).castSucc = 0 := Fin.ext rfl
      dsimp only [prev]
      rw [h, Fin.cons_zero, Fin.cons_zero]
    · have h : (J (.inl j.succ)).castSucc = (I (.inr j)).castSucc.succ := Fin.ext (by
        simp only [Fin.val_castSucc, Fin.val_succ, paritySplit_inl, paritySplit_inr, J, I]
        omega)
      dsimp only [prev, V, Y]
      rw [h, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc, splitPi_snd_apply]
  have hY₂ (i : Fin (q + 1)) : V (J (.inr i)) = Fin.cons (α := fun _ ↦ X) z Y (finRotate (q + 1) i) := by
    rw [← congrFun (Fin.snoc_eq_cons_rotate Y z) i]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have h : J (.inr (Fin.last q)) = Fin.last (2 * q + 1) := Fin.ext rfl
      dsimp only [V]
      rw [h, Fin.snoc_last, Fin.snoc_last]
    · have h : J (.inr j.castSucc) = (I (.inr j)).castSucc := Fin.ext rfl
      dsimp only [V, Y]
      rw [h, Fin.snoc_castSucc, Fin.snoc_castSucc, splitPi_snd_apply]
  change _ = ∏ i, K (prev i, V i)
  rw [← Equiv.prod_comp J, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [hM₁, hM₂, hY₁, hY₂, hSymm (M i)]

set_option maxHeartbeats 1700000 in
/-- After dropping the repulsive field on the deleted trajectory, the
opposite-cut test is integrated against two free heat kernels with the
actual half-period times. The exterior field is retained in the bath. -/
theorem wholePeriodOppositeCutArcWeight_le_twoFreeBridges (L : SideLength) (q : ℕ)
    {t : ℝ} (ht : 0 < t) {w : Torus L → ℝ} (hw : Measurable w) {C : ℝ}
    (hC : ∀ x, |w x| ≤ C) (hw₀ : ∀ x, 0 ≤ w x) (mark : Fin (q + 1))
    (F : Torus L → Torus L → Torus L → ℝ≥0∞) (y z : Torus L) (hF : Measurable (fun x ↦ F x y z)) :
    wholePeriodOppositeCutArcWeight L q t w mark F y z ≤
      ∫⁻ x, freeTorusHeatKernel L ((2 * mark.val + 1 : ℕ) * t) y x *
        (freeTorusHeatKernel L ((2 * (q - mark.val) + 1 : ℕ) * t) x z * F x y z) := by
  let A : Box := ⟨q + 1, L⟩
  let X := Torus L
  let μ : Measure X := volume
  let E := wholePeriodArcTailEquiv L q
  let K (p : X × X) := freeTorusHeatKernel L t p.1 p.2
  let I := paritySplit (q + 1) q (2 * q + 1) (by omega) (by omega)
  let P (M : Configuration A) (Y : Fin q → X) := ∏ i : Fin (q + 1),
    K (M i, Fin.cons (α := fun _ ↦ X) y Y i) * K (M i, Fin.cons (α := fun _ ↦ X) z Y (finRotate (q + 1) i))
  let mark' : Fin (2 * q + 1) := I (.inl mark)
  let G (a : (Fin (q + 1) → X) × (Fin q → X)) := P a.1 a.2 * F (a.1 mark) y z
  have hDom (p : Configuration A × BathConfiguration A 0) :
      wholePeriodPinnedEndpointPair A (wholePeriodFreeFieldKernel A t w) (finRotate (q + 1)) 0 y z p ≤
        P p.1 (E p.2) := by
    unfold wholePeriodPinnedEndpointPair P
    simp only [wholePeriodArcTailEquiv_merge, A, E, wholePeriod_freeFieldKernel_eq_prod L t hw hC,
      ← Finset.prod_mul_distrib, relabelConfiguration_apply]
    exact Finset.prod_le_prod fun i _ ↦ mul_le_mul'
      (wholePeriodOneParticleFieldKernel_le_free_of_nonneg L ht.le hw₀ _ _)
      (wholePeriodOneParticleFieldKernel_le_free_of_nonneg L ht.le hw₀ _ _)
  let hMeasEmb := (MeasurableEquiv.refl (Configuration A)).prodCongr E
  have hMap : MeasurePreserving hMeasEmb (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure (Configuration A))).prod
      (measurePreserving_wholePeriodArcTailEquiv L q)
  have hSymm (a b : X) : K (a, b) = K (b, a) := freeTorusHeatKernel_symm L t a b
  calc
    _ ≤ ∫⁻ p : Configuration A × BathConfiguration A 0, G (p.1, E p.2) ∂(volume.prod volume) :=
      lintegral_mono fun p ↦ mul_le_mul' (hDom p) le_rfl
    _ = ∫⁻ p : (Fin (q + 1) → X) × (Fin q → X), G p ∂(volume.prod volume) :=
      hMap.lintegral_comp_emb hMeasEmb.measurableEmbedding G
    _ = ∫⁻ Z : Fin (2 * q + 1) → X, G (splitPi I Z) :=
      ((measurePreserving_splitPi μ I).lintegral_comp_emb (splitPi I).measurableEmbedding G).symm
    _ = ∫⁻ Z : Fin (2 * q + 1) → X,
      openChainWeight K y (Fin.snoc (α := fun _ ↦ X) Z z) * F (Z mark') y z := by
      apply lintegral_congr
      intro Z
      exact congrArg₂ (· * ·) (openChainWeight_paritySplit K hSymm y z Z)
        (congrArg (fun x ↦ F x y z) (splitPi_fst_apply I Z mark))
    _ = _ := by
      change (∫⁻ Z : Fin (2 * q + 1) → X,
        openChainWeight K y (Fin.snoc (α := fun _ ↦ X) Z z) * F (Z mark') y z
        ∂Measure.pi (fun _ : Fin (2 * q + 1) ↦ μ)) = _
      rw [lintegral_openChainWeight_test_eq_pairing μ (measurable_freeTorusHeatKernel L t) hF (2 * q) mark' y z,
        wholePeriodChainKernel_free_eq ht, wholePeriodChainKernel_free_eq ht]
      have hMark : mark'.val = 2 * mark.val := rfl
      have hRight : 2 * q - mark'.val = 2 * (q - mark.val) := by rw [hMark, Nat.mul_sub_left_distrib]
      rw [hRight, hMark]

end
end BoseEinstein
