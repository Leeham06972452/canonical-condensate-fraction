import BoseEinstein.ExchangeFillingNativeManyChartLowerScreen
import BoseEinstein.ExchangeFillingNativePairConditions

/-! Actual lower chart pair geometry, including short-range transport and fixed-number purity. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped ENNReal
noncomputable section

open private coefficient sineCoefficient from BoseEinstein.ExchangeFillingNativeManyChartLabelled
open private lowerPhysicalSine_inset lowerAuxiliarySine_inset from BoseEinstein.ExchangeFillingNativeManyChartLowerScreen
open private swapLabel from BoseEinstein.ExchangeFillingNativeManyChartPairContraction
open private physicalCount_lt_of_two_to_physical from BoseEinstein.ExchangeFillingNativePairConditions

variable {C : Type*} [Fintype C] [DecidableEq C] {L M : SideLength}
variable (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "I" => Fin (m + 1)

/-- Same-species pair charges on the physical arm and on each retained
auxiliary torus, with all discarded arms omitted. -/
def livePairWeight (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞) : Point → Point → ℝ≥0∞
  | .inl x, .inl y => wL x y
  | .inr (c, false, x), .inr (e, false, y) => if c = e then wM x y else 0
  | _, _ => 0

omit [Fintype C] in
private theorem livePairWeight_comm (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    (hcL : ∀ x y, wL x y = wL y x) (hcM : ∀ x y, wM x y = wM y x) (x y : Point) :
    livePairWeight wL wM x y = livePairWeight wL wM y x := by
  rcases x with (x | ⟨c, (_ | _), x⟩) <;> rcases y with (y | ⟨e, (_ | _), y⟩) <;> try rfl
  · exact hcL x y
  · simp [livePairWeight, eq_comm, hcM]

private theorem coefficient_same_auxChart {c e : C} {x : Torus M}
    (hx : coefficient F (some e) (Sum.inr (c, false, x) : Point) ≠ 0) : e = c := by
  by_contra he
  exact hx (by simp [coefficient, sineCoefficient, Ne.symm he])

omit [Fintype C] in
private theorem chartSwap_physical_of_lower_inset {H K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K) (c : C)
    {x : Torus L} (hx : localExchangeLift L (F.physicalOrigin c) x ∈ localExchangeInset H K) :
    F.chartSwap c (Sum.inl x : Point) =
      .inr (c, false, localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c) x) := by
  have hCell : x ∈ localExchangeCell L (F.physicalOrigin c) (F.H c) := by
    rw [hF.1 c]
    exact localExchangeInset_subset hK hx
  simp [chartSwap, hCell]

omit [Fintype C] in
private theorem chartSwap_auxiliary_of_lower_inset {H K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K) (c : C)
    {x : Torus M} (hx : localExchangeLift M (F.auxiliaryOrigin c) x ∈ localExchangeInset H K) :
    F.chartSwap c (Sum.inr (c, false, x) : Point) =
      .inl (localExchangeTransport M L (F.auxiliaryOrigin c) (F.physicalOrigin c) x) := by
  have hCell : x ∈ localExchangeCell M (F.auxiliaryOrigin c) (F.H c) := by
    rw [hF.1 c]
    exact localExchangeInset_subset hK hx
  simp [chartSwap, hCell]

set_option maxHeartbeats 1200000 in
/-- Both nonzero transfer endpoints of a measured lower same-species
pair use the same chart. -/
theorem canonicalLower_livePair_sameChart {H K d : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hd : d < K)
    (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    (hNearL : ∀ x y, wL x y ≠ 0 → torusDistance L x y ≤ d)
    (x y : Point) (c e : C) (hw : livePairWeight wL wM x y ≠ 0)
    (hx : coefficient F (some c) x ≠ 0) (hy : coefficient F (some e) y ≠ 0) : c = e := by
  rcases x with (x | ⟨i, (_ | _), x⟩) <;> rcases y with (y | ⟨j, (_ | _), y⟩) <;> try exact (hw rfl).elim
  · by_contra hce
    have hL : H ≤ L.val := hF.1 c ▸ F.physicalFits c
    have hx' := lowerPhysicalSine_inset F hK hF c x hx
    have hy' := lowerPhysicalSine_inset F hK hF e y hy
    have hYc := localExchangeCell_mem_of_torusDistance_le L (F.physicalOrigin c) hL hd hx' (hNearL x y hw)
    have hYe : y ∈ localExchangeCell L (F.physicalOrigin e) H := localExchangeInset_subset hK hy'
    rw [← hF.1 c] at hYc
    rw [← hF.1 e] at hYe
    exact Set.disjoint_left.mp (F.physicalDisjoint hce) hYc hYe
  · have hij : i = j := by by_contra hn; exact hw (by simp [livePairWeight, hn])
    exact (F.coefficient_same_auxChart hx).trans (hij.trans (F.coefficient_same_auxChart hy).symm)

set_option maxHeartbeats 1400000 in
/-- A mixed prospective same-species pair in a lower rotation has zero
amplitude in the actual simultaneous screened wave. -/
theorem canonicalLower_livePair_cross_zero {H K d r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalLower H K) (hd : d ≤ K / 2) (hdr : d ≤ 2 * r)
    (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    (hNearL : ∀ x y, wL x y ≠ 0 → torusDistance L x y ≤ d)
    (hNearM : ∀ x y, wM x y ≠ 0 → torusDistance M x y ≤ d)
    (U : (I → InputPoint) → ℂ) {a b : I} (hab : a ≠ b) (z : I → Point) (c : C)
    (hw : livePairWeight wL wM (z a) (z b) ≠ 0)
    (hCoeff : coefficient F (some c) (z a) * coefficient F none (z b) ≠ 0) :
    routingValue (F.lowerScreenAngle H K r) U (swapLabel F c a z) = 0 := by
  let t := swapLabel F c a z
  have ha : t a = F.chartSwap c (z a) := by simp [t, swapLabel]
  have hb : t b = z b := by simp [t, swapLabel, hab.symm]
  rcases hA : z a with (x | ⟨i, (_ | _), x⟩) <;> rcases hB : z b with (y | ⟨j, (_ | _), y⟩) <;>
    try exact (hw (by rw [hA, hB]; rfl)).elim
  · rw [hA, hB] at hCoeff
    have hx := lowerPhysicalSine_inset F hK hF c x (left_ne_zero_of_mul hCoeff)
    have hxa : t a = .inr (c, false, localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c) x) := by
      rw [ha, hA, F.chartSwap_physical_of_lower_inset hK hF c hx]
    have hDist : torusDistance L y x ≤ d := by rw [torusDistance_comm]; exact hNearL x y (by simpa [hA, hB, livePairWeight] using hw)
    apply F.lowerRoutingValue_eq_zero_of_complete U t hxa hab.symm
    rw [hb, hB]
    exact F.canonicalLower_screen_physicalPair hK hr hF hd hdr c hDist hCoeff
  · rw [hA, hB] at hCoeff
    have hij : i = j := by by_contra h; exact hw (by simp [hA, hB, livePairWeight, h])
    have hic : c = i := F.coefficient_same_auxChart (left_ne_zero_of_mul hCoeff)
    subst i
    subst j
    have hx := lowerAuxiliarySine_inset F hK hF c x (left_ne_zero_of_mul hCoeff)
    have hxa : t a = .inl (localExchangeTransport M L (F.auxiliaryOrigin c) (F.physicalOrigin c) x) := by
      rw [ha, hA, F.chartSwap_auxiliary_of_lower_inset hK hF c hx]
    have hDist : torusDistance M x y ≤ d := hNearM x y (by simpa [hA, hB, livePairWeight] using hw)
    apply F.lowerRoutingValue_eq_zero_of_complete U t (hb.trans hB) hab
    rw [hxa]
    exact F.canonicalLower_screen_auxiliaryPair hK hr hF hd hdr c hDist hCoeff

set_option maxHeartbeats 1200000 in
/-- Moving both endpoints of a live pair changes the original physical
number by two, so at most one of the stay and moved input amplitudes survives. -/
theorem canonicalLower_livePair_bothMove_pure {H K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K)
    (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    (V : (I → Point) → ℂ) (n : ℕ)
    (hNum : ∀ z, localExchangePhysicalCount (physicalTag ∘ z) ≠ n → V z = 0)
    {a b : I} (hab : a ≠ b) (z : I → Point) (c : C)
    (hw : livePairWeight wL wM (z a) (z b) ≠ 0)
    (hCoeff : coefficient F (some c) (z a) * coefficient F (some c) (z b) ≠ 0) :
    V z = 0 ∨ V (swapLabel F c b (swapLabel F c a z)) = 0 := by
  let t := swapLabel F c b (swapLabel F c a z)
  have ha : t a = F.chartSwap c (z a) := by simp [t, swapLabel, hab]
  have hb : t b = F.chartSwap c (z b) := by simp [t, swapLabel, hab.symm]
  let s₀ := physicalTag ∘ z
  let s₁ := physicalTag ∘ t
  have hEq i (hi : i ≠ a) (hj : i ≠ b) : s₀ i = s₁ i := by simp [s₀, s₁, t, swapLabel, hi, hj]
  have hNe : localExchangePhysicalCount s₀ ≠ localExchangePhysicalCount s₁ := by
    rcases hA : z a with (x | ⟨i, (_ | _), x⟩) <;> rcases hB : z b with (y | ⟨j, (_ | _), y⟩) <;>
      try exact (hw (by rw [hA, hB]; rfl)).elim
    · rw [hA, hB] at hCoeff
      have hx := lowerPhysicalSine_inset F hK hF c x (left_ne_zero_of_mul hCoeff)
      have hy := lowerPhysicalSine_inset F hK hF c y (right_ne_zero_of_mul hCoeff)
      apply ne_of_gt (physicalCount_lt_of_two_to_physical (a := a) (b := b) s₁ s₀ ?_ ?_ ?_ ?_
        (fun i hi hj ↦ (hEq i hi hj).symm))
      · change physicalTag (t a) = true
        rw [ha, hA, F.chartSwap_physical_of_lower_inset hK hF c hx]
        rfl
      · change physicalTag (t b) = true
        rw [hb, hB, F.chartSwap_physical_of_lower_inset hK hF c hy]
        rfl
      · change physicalTag (z a) = false
        rw [hA]
        rfl
      · change physicalTag (z b) = false
        rw [hB]
        rfl
    · rw [hA, hB] at hCoeff
      have hi := F.coefficient_same_auxChart (left_ne_zero_of_mul hCoeff)
      have hj := F.coefficient_same_auxChart (right_ne_zero_of_mul hCoeff)
      subst i
      subst j
      have hx := lowerAuxiliarySine_inset F hK hF c x (left_ne_zero_of_mul hCoeff)
      have hy := lowerAuxiliarySine_inset F hK hF c y (right_ne_zero_of_mul hCoeff)
      apply ne_of_lt (physicalCount_lt_of_two_to_physical (a := a) (b := b) s₀ s₁ ?_ ?_ ?_ ?_ hEq)
      · change physicalTag (z a) = true
        rw [hA]
        rfl
      · change physicalTag (z b) = true
        rw [hB]
        rfl
      · change physicalTag (t a) = false
        rw [ha, hA, F.chartSwap_auxiliary_of_lower_inset hK hF c hx]
        rfl
      · change physicalTag (t b) = false
        rw [hb, hB, F.chartSwap_auxiliary_of_lower_inset hK hF c hy]
        rfl
  by_cases h : localExchangePhysicalCount s₀ = n
  · exact Or.inr (hNum t (fun ht ↦ hNe (h.trans ht.symm)))
  · exact Or.inl (hNum z h)

set_option maxHeartbeats 1300000 in
/-- Transporting both endpoints preserves a pair cost supported and
transport invariant on the native chart coordinates. -/
theorem canonicalLower_livePair_bothMove_weight {H K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K)
    (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    (hTransferL : ∀ (c : C) (x y : Torus L), localExchangeLift L (F.physicalOrigin c) x ∈ localExchangeInset H K →
      localExchangeLift L (F.physicalOrigin c) y ∈ localExchangeInset H K →
      wM (localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c) x)
        (localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c) y) = wL x y)
    (hTransferM : ∀ (c : C) (x y : Torus M), localExchangeLift M (F.auxiliaryOrigin c) x ∈ localExchangeInset H K →
      localExchangeLift M (F.auxiliaryOrigin c) y ∈ localExchangeInset H K →
      wL (localExchangeTransport M L (F.auxiliaryOrigin c) (F.physicalOrigin c) x)
        (localExchangeTransport M L (F.auxiliaryOrigin c) (F.physicalOrigin c) y) = wM x y)
    (x y : Point) (c : C)
    (hCoeff : coefficient F (some c) x * coefficient F (some c) y ≠ 0) :
    livePairWeight wL wM (F.chartSwap c x) (F.chartSwap c y) = livePairWeight wL wM x y := by
  have hx := left_ne_zero_of_mul hCoeff
  have hy := right_ne_zero_of_mul hCoeff
  have hDiscard (e : C) (z : Torus M) : coefficient F (some c) (Sum.inr (e, true, z) : Point) = 0 := by
    simp [coefficient, sineCoefficient]
  rcases x with (x | ⟨i, (_ | _), x⟩) <;> rcases y with (y | ⟨j, (_ | _), y⟩)
  all_goals try exact (hx (hDiscard _ _)).elim
  all_goals try exact (hy (hDiscard _ _)).elim
  · have hX := lowerPhysicalSine_inset F hK hF c x hx
    have hY := lowerPhysicalSine_inset F hK hF c y hy
    rw [F.chartSwap_physical_of_lower_inset hK hF c hX, F.chartSwap_physical_of_lower_inset hK hF c hY]
    simpa [livePairWeight] using hTransferL c x y hX hY
  · have hJ := F.coefficient_same_auxChart hy
    subst j
    rw [F.chartSwap_physical_of_lower_inset hK hF c (lowerPhysicalSine_inset F hK hF c x hx),
      F.chartSwap_auxiliary_of_lower_inset hK hF c (lowerAuxiliarySine_inset F hK hF c y hy)]
    rfl
  · have hI := F.coefficient_same_auxChart hx
    subst i
    rw [F.chartSwap_auxiliary_of_lower_inset hK hF c (lowerAuxiliarySine_inset F hK hF c x hx),
      F.chartSwap_physical_of_lower_inset hK hF c (lowerPhysicalSine_inset F hK hF c y hy)]
    rfl
  · have hI := F.coefficient_same_auxChart hx
    have hJ := F.coefficient_same_auxChart hy
    subst i
    subst j
    have hX := lowerAuxiliarySine_inset F hK hF c x hx
    have hY := lowerAuxiliarySine_inset F hK hF c y hy
    rw [F.chartSwap_auxiliary_of_lower_inset hK hF c hX, F.chartSwap_auxiliary_of_lower_inset hK hF c hY]
    simpa [livePairWeight] using hTransferM c x y hX hY

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
