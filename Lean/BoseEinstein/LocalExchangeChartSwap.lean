import BoseEinstein.LocalExchangeChart

/-!
# Swap of the two embedded exchange cells

The one-position space is the disjoint sum of the physical and auxiliary
tori with the sum of their volumes. Switching the two copies of the
common cell and keeping the exteriors fixed is a measure-preserving
involution on this space.
-/

namespace BoseEinstein

open MeasureTheory Set

noncomputable section

/-- One-position measure including both species. -/
def localExchangeSumVolume (L M : SideLength) : Measure (Torus L ⊕ Torus M) :=
  (volume : Measure (Torus L)).map Sum.inl + (volume : Measure (Torus M)).map Sum.inr

private def localExchangeBranch
    (L M : SideLength) (a : Torus L) (b : Torus M) (s : ℝ)
    {α : Type*} (stay : Torus L → α) (receive : Torus M → α) (x : Torus L) : α := by
  classical
  exact if x ∈ localExchangeCell L a s then receive (localExchangeTransport L M a b x) else stay x

private theorem localExchangeBranch_of_mem
    (L M : SideLength) (a : Torus L) (b : Torus M) {s : ℝ}
    {α : Type*} (stay : Torus L → α) (receive : Torus M → α) {x : Torus L}
    (hx : x ∈ localExchangeCell L a s) :
    localExchangeBranch L M a b s stay receive x = receive (localExchangeTransport L M a b x) := by
  simp [localExchangeBranch, hx]

private theorem localExchangeBranch_of_notMem
    (L M : SideLength) (a : Torus L) (b : Torus M) {s : ℝ}
    {α : Type*} (stay : Torus L → α) (receive : Torus M → α) {x : Torus L}
    (hx : x ∉ localExchangeCell L a s) :
    localExchangeBranch L M a b s stay receive x = stay x := by
  simp [localExchangeBranch, hx]

private theorem measurable_localExchangeBranch
    (L M : SideLength) (a : Torus L) (b : Torus M) (s : ℝ)
    {α : Type*} [MeasurableSpace α] {stay : Torus L → α} {receive : Torus M → α}
    (hStay : Measurable stay) (hReceive : Measurable receive) :
    Measurable (localExchangeBranch L M a b s stay receive) := by
  classical
  unfold localExchangeBranch
  exact Measurable.ite (measurableSet_localExchangeCell L a s)
    (hReceive.comp (measurable_localExchangeTransport L M a b)) hStay

private theorem map_localExchangeBranch
    (L M : SideLength) (a : Torus L) (b : Torus M) {s : ℝ}
    (hL : s ≤ L.val) (hM : s ≤ M.val)
    {α : Type*} [MeasurableSpace α] {stay : Torus L → α} {receive : Torus M → α}
    (hStay : Measurable stay) (hReceive : Measurable receive) :
    (volume : Measure (Torus L)).map (localExchangeBranch L M a b s stay receive) =
      ((volume : Measure (Torus M)).restrict (localExchangeCell M b s)).map receive +
        ((volume : Measure (Torus L)).restrict (localExchangeCell L a s)ᶜ).map stay := by
  let μ := (volume : Measure (Torus L))
  let C := localExchangeCell L a s
  let g := localExchangeBranch L M a b s stay receive
  have hC : MeasurableSet C := measurableSet_localExchangeCell L a s
  have hG : Measurable g := measurable_localExchangeBranch L M a b s hStay hReceive
  have hT := measurePreserving_localExchangeTransport L M a b hL hM
  have hInside : g =ᵐ[μ.restrict C] receive ∘ localExchangeTransport L M a b := by
    filter_upwards [ae_restrict_mem hC] with x hx
    exact localExchangeBranch_of_mem L M a b stay receive hx
  have hOutside : g =ᵐ[μ.restrict Cᶜ] stay := by
    filter_upwards [ae_restrict_mem hC.compl] with x hx
    exact localExchangeBranch_of_notMem L M a b stay receive hx
  change μ.map g = _
  calc
    _ = (μ.restrict C + μ.restrict Cᶜ).map g :=
      congrArg (fun ν : Measure (Torus L) ↦ ν.map g) (Measure.restrict_add_restrict_compl hC).symm
    _ = (μ.restrict C).map g + (μ.restrict Cᶜ).map g := Measure.map_add _ _ hG
    _ = _ := by
      rw [Measure.map_congr hInside, Measure.map_congr hOutside,
        ← Measure.map_map hReceive hT.measurable, hT.map_eq]

/-- Switch the two chart positions and leave each exterior position fixed. -/
def localExchangeSwap (L M : SideLength) (a : Torus L) (b : Torus M) (s : ℝ) :
    Torus L ⊕ Torus M → Torus L ⊕ Torus M :=
  Sum.elim (localExchangeBranch L M a b s Sum.inl Sum.inr)
    (localExchangeBranch M L b a s Sum.inr Sum.inl)

theorem localExchangeSwap_inl_of_mem (L M : SideLength) (a : Torus L) (b : Torus M)
    {s : ℝ} {x : Torus L} (hx : x ∈ localExchangeCell L a s) :
    localExchangeSwap L M a b s (Sum.inl x) = Sum.inr (localExchangeTransport L M a b x) :=
  localExchangeBranch_of_mem L M a b Sum.inl Sum.inr hx

theorem localExchangeSwap_inl_of_notMem (L M : SideLength) (a : Torus L) (b : Torus M)
    {s : ℝ} {x : Torus L} (hx : x ∉ localExchangeCell L a s) :
    localExchangeSwap L M a b s (Sum.inl x) = Sum.inl x :=
  localExchangeBranch_of_notMem L M a b Sum.inl Sum.inr hx

theorem localExchangeSwap_inr_of_mem (L M : SideLength) (a : Torus L) (b : Torus M)
    {s : ℝ} {y : Torus M} (hy : y ∈ localExchangeCell M b s) :
    localExchangeSwap L M a b s (Sum.inr y) = Sum.inl (localExchangeTransport M L b a y) :=
  localExchangeBranch_of_mem M L b a Sum.inr Sum.inl hy

theorem localExchangeSwap_inr_of_notMem (L M : SideLength) (a : Torus L) (b : Torus M)
    {s : ℝ} {y : Torus M} (hy : y ∉ localExchangeCell M b s) :
    localExchangeSwap L M a b s (Sum.inr y) = Sum.inr y :=
  localExchangeBranch_of_notMem M L b a Sum.inr Sum.inl hy

theorem localExchangeSwap_involutive (L M : SideLength) (a : Torus L) (b : Torus M)
    {s : ℝ} (hL : s ≤ L.val) (hM : s ≤ M.val) :
    Function.Involutive (localExchangeSwap L M a b s) := by
  intro z
  cases z with
  | inl x =>
    by_cases hx : x ∈ localExchangeCell L a s
    · rw [localExchangeSwap_inl_of_mem L M a b hx,
        localExchangeSwap_inr_of_mem L M a b (localExchangeTransport_mem L M a b hM hx),
        localExchangeTransport_inverse L M a b hM hx]
    · simp only [localExchangeSwap_inl_of_notMem L M a b hx]
  | inr y =>
    by_cases hy : y ∈ localExchangeCell M b s
    · rw [localExchangeSwap_inr_of_mem L M a b hy,
        localExchangeSwap_inl_of_mem L M a b (localExchangeTransport_mem M L b a hL hy),
        localExchangeTransport_inverse M L b a hL hy]
    · simp only [localExchangeSwap_inr_of_notMem L M a b hy]

theorem measurable_localExchangeSwap (L M : SideLength) (a : Torus L) (b : Torus M) (s : ℝ) :
    Measurable (localExchangeSwap L M a b s) :=
  (measurable_localExchangeBranch L M a b s measurable_inl measurable_inr).sumElim
    (measurable_localExchangeBranch M L b a s measurable_inr measurable_inl)

/-- The common-cell swap preserves one-position volume on the disjoint
two-species space, including volume in the unswapped parts of the tori. -/
theorem measurePreserving_localExchangeSwap (L M : SideLength) (a : Torus L) (b : Torus M)
    {s : ℝ} (hL : s ≤ L.val) (hM : s ≤ M.val) :
    MeasurePreserving (localExchangeSwap L M a b s)
      (localExchangeSumVolume L M) (localExchangeSumVolume L M) := by
  have hMeas := measurable_localExchangeSwap L M a b s
  refine ⟨hMeas, ?_⟩
  unfold localExchangeSumVolume
  rw [Measure.map_add _ _ hMeas, Measure.map_map hMeas measurable_inl,
    Measure.map_map hMeas measurable_inr]
  change (volume : Measure (Torus L)).map (localExchangeBranch L M a b s Sum.inl Sum.inr) +
    (volume : Measure (Torus M)).map (localExchangeBranch M L b a s Sum.inr Sum.inl) = _
  rw [map_localExchangeBranch L M a b hL hM measurable_inl measurable_inr,
    map_localExchangeBranch M L b a hM hL measurable_inr measurable_inl]
  rw [add_add_add_comm, add_comm
    (((volume : Measure (Torus M)).restrict (localExchangeCell M b s)).map Sum.inr),
    add_add_add_comm]
  rw [← Measure.map_add _ _ measurable_inl, ← Measure.map_add _ _ measurable_inr,
    Measure.restrict_add_restrict_compl (measurableSet_localExchangeCell L a s),
    Measure.restrict_add_restrict_compl (measurableSet_localExchangeCell M b s)]

/-- The common-cell swap as a measurable equivalence. -/
def localExchangeSwapEquiv (L M : SideLength) (a : Torus L) (b : Torus M)
    {s : ℝ} (hL : s ≤ L.val) (hM : s ≤ M.val) :
    (Torus L ⊕ Torus M) ≃ᵐ (Torus L ⊕ Torus M) where
  toFun := localExchangeSwap L M a b s
  invFun := localExchangeSwap L M a b s
  left_inv := localExchangeSwap_involutive L M a b hL hM
  right_inv := localExchangeSwap_involutive L M a b hL hM
  measurable_toFun := measurable_localExchangeSwap L M a b s
  measurable_invFun := measurable_localExchangeSwap L M a b s

end
end BoseEinstein
