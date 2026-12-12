import BoseEinstein.ExchangeFillingNativeJointWave
import BoseEinstein.ExchangeFillingNativePlateauCounts

/-! A plateau observable intertwines the native rotation on configurations with spectators. -/

namespace BoseEinstein
open MeasureTheory Filter Set
open scoped Classical

open private exchangeFillingChartSwap exchangeFillingChartCos exchangeFillingChartSin
  from BoseEinstein.ExchangeFillingLabelledSmoothWave
open private swapAt from BoseEinstein.ExchangeFillingCoordinateRotationWave
open private exchangeOneBodyCosine exchangeOneBodySignedSine from BoseEinstein.ExchangeFillingOneBodyWave

noncomputable section

variable {ι C : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "Point" => ExchangeFillingChartPoint L M M

private def exchangePlateauHybridCounts (before after : Point → C → ℕ)
    (moved : Finset ι) (x : ι → Point) (c : C) : ℕ :=
  ∑ i, if i ∈ moved then after (x i) c else before (x i) c

private theorem exchangeFillingPointwiseChartStep_plateau_intertwines
    (H : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (before after : Point → C → ℕ)
    (hCos : ∀ x, exchangeFillingChartCos o p φ x ≠ 0 → before x = after x)
    (hSin : ∀ x, exchangeFillingChartSin o p φ x ≠ 0 → before (exchangeFillingChartSwap o p H x) = after x)
    (test : (C → ℕ) → ℝ) (moved : Finset ι) (i : ι) (hi : i ∉ moved)
    (U : (ι → Point) → ℂ) (x : ι → Point) :
    exchangeFillingPointwiseChartStep o p H φ i
        (fun y ↦ (test (exchangePlateauHybridCounts before after moved y) : ℂ) * U y) x =
      (test (exchangePlateauHybridCounts before after (insert i moved) x) : ℂ) *
        exchangeFillingPointwiseChartStep o p H φ i U x := by
  let S := exchangeFillingChartSwap o p H (D := M)
  let c := exchangeFillingChartCos o p φ (x i)
  let d := exchangeFillingChartSin o p φ (x i)
  let K := exchangePlateauHybridCounts before after moved
  let J := exchangePlateauHybridCounts before after (insert i moved)
  have hC (hc : c ≠ 0) : K x = J x := by
    funext a
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j
      simp only [hi, ite_false, Finset.mem_insert_self, ite_true, congrFun (hCos _ hc) a]
    · simp only [Finset.mem_insert, hj, false_or]
  have hS (hd : d ≠ 0) : K (swapAt S i x) = J x := by
    funext a
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j
      simp only [hi, ite_false, Finset.mem_insert_self, ite_true, swapAt]
      exact congrFun (hSin _ hd) a
    · simp only [Finset.mem_insert, hj, false_or, swapAt, ite_false]
  change (c : ℂ) * ((test (K x) : ℂ) * U x) +
    (d : ℂ) * ((test (K (swapAt S i x)) : ℂ) * U (swapAt S i x)) =
      (test (J x) : ℂ) * ((c : ℂ) * U x + (d : ℂ) * U (swapAt S i x))
  rw [mul_add]
  apply congrArg₂ (· + ·)
  · by_cases hc : c = 0
    · simp only [hc, Complex.ofReal_zero, zero_mul, mul_zero]
    · rw [hC hc, mul_left_comm]
  · by_cases hd : d = 0
    · simp only [hd, Complex.ofReal_zero, zero_mul, mul_zero]
    · rw [hS hd, mul_left_comm]

set_option maxHeartbeats 1850000 in
private theorem exchangeFillingPointwiseChartRotation_plateau_intertwines_toFinset
    (H : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (before after : Point → C → ℕ)
    (hCos : ∀ x, exchangeFillingChartCos o p φ x ≠ 0 → before x = after x)
    (hSin : ∀ x, exchangeFillingChartSin o p φ x ≠ 0 → before (exchangeFillingChartSwap o p H x) = after x)
    (test : (C → ℕ) → ℝ) (order : List ι) (hOrder : order.Nodup) (U : (ι → Point) → ℂ) :
    exchangeFillingPointwiseChartRotation o p H φ order
        (fun x ↦ (test (exchangePlateauHybridCounts before after ∅ x) : ℂ) * U x) =
      fun x ↦ (test (exchangePlateauHybridCounts before after order.toFinset x) : ℂ) *
        exchangeFillingPointwiseChartRotation o p H φ order U x := by
  induction order with
  | nil => rfl
  | cons i rest ih =>
    have ht := (List.nodup_cons.mp hOrder).2
    have hi : i ∉ rest.toFinset := by simpa only [List.mem_toFinset] using (List.nodup_cons.mp hOrder).1
    funext x
    simp only [exchangeFillingPointwiseChartRotation, List.foldr_cons, List.toFinset_cons] at ⊢
    have hRest := ih ht
    unfold exchangeFillingPointwiseChartRotation at hRest
    rw [hRest]
    exact exchangeFillingPointwiseChartStep_plateau_intertwines o p H φ before after hCos hSin test rest.toFinset i hi _ x

/-- All labelled coordinates can be rotated, including spectator coordinates outside the
chart, while intertwining every joint plateau-count test. -/
theorem exchangeFillingPointwiseChartRotation_plateau_intertwines
    (H : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (before after : Point → C → ℕ)
    (hCos : ∀ x, exchangeFillingChartCos o p φ x ≠ 0 → before x = after x)
    (hSin : ∀ x, exchangeFillingChartSin o p φ x ≠ 0 → before (exchangeFillingChartSwap o p H x) = after x)
    (test : (C → ℕ) → ℝ) (order : List ι) (hOrder : order.Nodup) (hAll : ∀ i, i ∈ order)
    (U : (ι → Point) → ℂ) :
    exchangeFillingPointwiseChartRotation o p H φ order
        (fun x ↦ (test (fun c ↦ ∑ i, before (x i) c) : ℂ) * U x) =
      fun x ↦ (test (fun c ↦ ∑ i, after (x i) c) : ℂ) *
        exchangeFillingPointwiseChartRotation o p H φ order U x := by
  have hu : order.toFinset = Finset.univ := Finset.eq_univ_of_forall fun i ↦ List.mem_toFinset.mpr (hAll i)
  have h := exchangeFillingPointwiseChartRotation_plateau_intertwines_toFinset o p H φ before after hCos hSin test order hOrder U
  rw [hu] at h
  have hEmpty (x : ι → Point) : exchangePlateauHybridCounts before after ∅ x = fun c ↦ ∑ i, before (x i) c := by
    funext c
    simp only [exchangePlateauHybridCounts, Finset.notMem_empty, ite_false]
  have hFull (x : ι → Point) : exchangePlateauHybridCounts before after Finset.univ x = fun c ↦ ∑ i, after (x i) c := by
    funext c
    simp only [exchangePlateauHybridCounts, Finset.mem_univ, ite_true]
  simpa only [hEmpty, hFull] using h

/-- Membership in an individual subcell of the physical plateau chart. -/
def exchangeNativePlateauPhysicalFeature (Q : C → Set (Fin 3 → ℝ)) : Point → C → ℕ
  | .inl (.inl x), c => if localExchangeLift L o x ∈ Q c then 1 else 0
  | _, _ => 0

/-- Membership in the matching subcell on the auxiliary torus. -/
def exchangeNativePlateauAuxiliaryFeature (Q : C → Set (Fin 3 → ℝ)) : Point → C → ℕ
  | .inl (.inr x), c => if localExchangeLift M p x ∈ Q c then 1 else 0
  | _, _ => 0

set_option maxHeartbeats 2400000 in
/-- On the actual native exchange, screening and rotation carry every labelled physical
plateau test to the matching auxiliary plateau test, even when other particles lie outside
the exchange chart. -/
theorem exchangeFillingNativeJointPointwise_plateau_intertwines
    {H : ℝ} (hL : H ≤ L.val)
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H)
    (Q : C → Set (Fin 3 → ℝ)) (hPlateau : ∀ c z, z ∈ Q c → φ z = Real.pi / 2)
    (test : (C → ℕ) → ℝ) (order : List ι) (hOrder : order.Nodup) (hAll : ∀ i, i ∈ order)
    (U : (ι → Torus L ⊕ Torus M) → ℂ) :
    let before := exchangeNativePlateauPhysicalFeature (M := M) o Q
    let after := exchangeNativePlateauAuxiliaryFeature (L := L) p Q
    exchangeFillingPointwiseChartRotation o p H φ order (exchangeFillingNativeRoutingValue θ
        (fun x ↦ (test (fun c ↦ ∑ i, before (.inl (x i)) c) : ℂ) * U x)) =
      fun x ↦ (test (fun c ↦ ∑ i, after (x i) c) : ℂ) *
        exchangeFillingPointwiseChartRotation o p H φ order (exchangeFillingNativeRoutingValue θ U) x := by
  intro before after
  have hCos (x : Point) (hx : exchangeFillingChartCos o p φ x ≠ 0) : before x = after x := by
    funext c
    rcases x with (x | x) | x
    · by_cases hQ : localExchangeLift L o x ∈ Q c
      · exfalso
        apply hx
        change Real.cos (φ (localExchangeLift L o x)) = 0
        rw [hPlateau c _ hQ, Real.cos_pi_div_two]
      · simp only [before, after, exchangeNativePlateauPhysicalFeature, exchangeNativePlateauAuxiliaryFeature, hQ, ite_false]
    · by_cases hQ : localExchangeLift M p x ∈ Q c
      · exfalso
        apply hx
        change Real.cos (φ (localExchangeLift M p x)) = 0
        rw [hPlateau c _ hQ, Real.cos_pi_div_two]
      · simp only [before, after, exchangeNativePlateauPhysicalFeature, exchangeNativePlateauAuxiliaryFeature, hQ, ite_false]
    · rfl
  have hSin (x : Point) (hx : exchangeFillingChartSin o p φ x ≠ 0) :
      before (exchangeFillingChartSwap o p H x) = after x := by
    funext c
    rcases x with (x | x) | x
    · have hφ : φ (localExchangeLift L o x) ≠ 0 := by
        intro h0
        apply hx
        change Real.sin (φ (localExchangeLift L o x)) = 0
        rw [h0, Real.sin_zero]
      have hCell : x ∈ localExchangeCell L o H := hSupport hφ
      change before (Sum.inl (localExchangeSwap L M o p H (Sum.inl x))) c = _
      rw [localExchangeSwap_inl_of_mem L M o p hCell]
      rfl
    · have hφ : φ (localExchangeLift M p x) ≠ 0 := by
        intro h0
        apply hx
        change -Real.sin (φ (localExchangeLift M p x)) = 0
        rw [h0, Real.sin_zero, neg_zero]
      have hCell : x ∈ localExchangeCell M p H := hSupport hφ
      change before (Sum.inl (localExchangeSwap L M o p H (Sum.inr x))) c = _
      rw [localExchangeSwap_inr_of_mem L M o p hCell]
      change (if localExchangeLift L o (localExchangeTransport M L p o x) ∈ Q c then 1 else 0) =
        (if localExchangeLift M p x ∈ Q c then 1 else 0)
      simp only [localExchangeTransport, Function.comp_apply,
        localExchangeLift_project L o _ (localExchange_cube_subset hL hCell)]
    · exact (hx rfl).elim
  have hRouted : exchangeFillingNativeRoutingValue θ
        (fun x ↦ (test (fun c ↦ ∑ i, before (.inl (x i)) c) : ℂ) * U x) =
      fun x ↦ (test (fun c ↦ ∑ i, before (x i) c) : ℂ) * exchangeFillingNativeRoutingValue θ U x := by
    funext x
    have hRead : (fun c ↦ ∑ i, before (.inl (exchangeFillingForgetRoute (x i))) c) =
        fun c ↦ ∑ i, before (x i) c := by
      funext c
      apply Finset.sum_congr rfl
      intro i _
      rcases x i with (y | y) | y <;> rfl
    unfold exchangeFillingNativeRoutingValue
    simp only [hRead]
    exact mul_left_comm _ _ _
  rw [hRouted]
  exact exchangeFillingPointwiseChartRotation_plateau_intertwines o p H φ before after hCos hSin
    test order hOrder hAll (exchangeFillingNativeRoutingValue θ U)

end
end BoseEinstein
