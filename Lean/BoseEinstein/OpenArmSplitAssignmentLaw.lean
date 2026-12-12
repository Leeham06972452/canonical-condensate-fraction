import BoseEinstein.OpenArmCanonicalClosedEndpoint
import BoseEinstein.OpenArmSupportedSelection

/-! # Forgetting the two free assignments in the augmented endpoint law -/

namespace BoseEinstein

open Classical Set
open scoped ENNReal

noncomputable section

variable {D I O M X : Type*}

/-- Separate endpoints of distinct marks and exclude frozen positions on
both lists. The two endpoints of the same mark are not compared. -/
def openArmSplitAllowed (fixed : Set X) (separated : Set (X × X)) (x y : M → X) : Prop :=
  x ∈ openArmClosedAllowed fixed separated ∧ y ∈ openArmClosedAllowed fixed separated ∧
    ∀ i j : M, i ≠ j → (x i, y j) ∈ separated ∧ (y i, x j) ∈ separated

/-- When only the distinguished mark is split, the mixed tests are implied
by the endpoint tests on each list separately. -/
theorem openArmSplitAllowed_iff_of_eq_off (fixed : Set X) (separated : Set (X × X))
    (m : M) {x y : M → X} (hOff : ∀ j ≠ m, x j = y j) :
    openArmSplitAllowed fixed separated x y ↔
      x ∈ openArmClosedAllowed fixed separated ∧ y ∈ openArmClosedAllowed fixed separated := by
  constructor
  · rintro ⟨hX, hY, _⟩
    exact ⟨hX, hY⟩
  · rintro ⟨hX, hY⟩
    refine ⟨hX, hY, fun i j hij ↦ ?_⟩
    by_cases hi : i = m
    · have hj : j ≠ m := fun hj ↦ hij (hi.trans hj.symm)
      rw [← hOff j hj]
      exact ⟨hX.2 i j hij, by rw [hOff j hj]; exact hY.2 i j hij⟩
    · have hi' := hOff i hi
      exact ⟨hi'.symm ▸ hY.2 i j hij, hi' ▸ hX.2 i j hij⟩

/-- Positions indexed by physical arms, with recorded arms first, then incoming
and outgoing free arms. The two free assignments may have different endpoints
at the same mark name. -/
def openArmSplitPositions (record : D → X) (a : M ≃ I) (b : M ≃ O)
    (x y : M → X) : D ⊕ (I ⊕ O) → X :=
  Sum.elim record (Sum.elim (x ∘ a.symm) (y ∘ b.symm))

variable {E : Type*} [Fintype D] [Fintype I] [Fintype O] [Fintype M]
  [MeasurableSpace X] [DecidableEq (D ⊕ (I ⊕ O))]
  {A : D ⊕ (I ⊕ O) → Type*} [∀ v, MeasurableSpace (A v)]

omit [Fintype M] in
/-- Once all selected arms are recorded, the positive expansion coefficient
is independent of both free assignments and both lists of free endpoints. -/
theorem openArmSelectionWeight_splitPositions_eq
    (model : OpenArmEndpointModel (D ⊕ (I ⊕ O)) X (D ⊕ (I ⊕ O)) E A)
    (hPair : model.pair = id) (q : ℝ) (s : D ⊕ (I ⊕ O) → Bool)
    (hFree : ∀ j : I ⊕ O, s (.inr j) = false) (record : D → X)
    (a : M ≃ I) (b : M ≃ O) (x y : M → X) (default : I ⊕ O → X) :
    model.selectionWeight q s (openArmSplitPositions record a b x y) =
      model.selectionWeight q s (Sum.elim record default) := by
  apply model.selectionWeight_eq_of_recorded
  intro j hj
  rw [hPair, id_eq]
  rcases j with j | j
  · rfl
  · rw [hFree j] at hj
    contradiction

/-- At fixed records and a fixed selection, summing over the two free
assignments factors simultaneously for closed and split endpoints.
The masks express any endpoint tests that hold for the respective
incoming and outgoing lists. -/
theorem openArm_sum_splitAssignmentWeight
    (model : OpenArmEndpointModel (D ⊕ (I ⊕ O)) X (D ⊕ (I ⊕ O)) E A)
    (hPair : model.pair = id) (q : ℝ) (s : D ⊕ (I ⊕ O) → Bool)
    (hFree : ∀ j : I ⊕ O, s (.inr j) = false) (record : D → X)
    (k : (D ⊕ (I ⊕ O)) → X → ℝ≥0∞) (x y : M → X) (default : I ⊕ O → X)
    (maskIn : (M ≃ I) → ℝ≥0∞) (maskOut : (M ≃ O) → ℝ≥0∞) :
    let U := openArmSplitPositions record
    let w := ENNReal.ofReal (model.selectionWeight q s (Sum.elim record default)) *
      ∏ j : D, k (.inl j) (record j)
    (∑ a : M ≃ I, ∑ b : M ≃ O, ENNReal.ofReal (model.selectionWeight q s (U a b x y)) *
      (∏ j, k j (U a b x y j)) * maskIn a * maskOut b) =
      w * (∑ a : M ≃ I, (∏ j : M, k (.inr (.inl (a j))) (x j)) * maskIn a) *
        (∑ b : M ≃ O, (∏ j : M, k (.inr (.inr (b j))) (y j)) * maskOut b) := by
  intro U w
  have hProd (a : M ≃ I) (b : M ≃ O) :
      (∏ j, k j (U a b x y j)) =
        (∏ j : D, k (.inl j) (record j)) *
          ((∏ j : M, k (.inr (.inl (a j))) (x j)) * (∏ j : M, k (.inr (.inr (b j))) (y j))) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    have ha := (a.prod_comp fun i ↦ k (.inr (.inl i)) (x (a.symm i))).symm
    have hb := (b.prod_comp fun i ↦ k (.inr (.inr i)) (y (b.symm i))).symm
    simp only [U, openArmSplitPositions, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    simp only [Equiv.symm_apply_apply] at ha hb
    rw [ha, hb]
  let f (a : M ≃ I) := (∏ j : M, k (.inr (.inl (a j))) (x j)) * maskIn a
  let g (b : M ≃ O) := (∏ j : M, k (.inr (.inr (b j))) (y j)) * maskOut b
  have hEach (a : M ≃ I) (b : M ≃ O) :
      ENNReal.ofReal (model.selectionWeight q s (U a b x y)) *
        (∏ j, k j (U a b x y j)) * maskIn a * maskOut b = w * f a * g b := by
    rw [show U a b x y = openArmSplitPositions record a b x y from rfl,
      openArmSelectionWeight_splitPositions_eq model hPair q s hFree record a b x y default]
    change _ * (∏ j, k j (U a b x y j)) * _ * _ = _
    rw [hProd]
    dsimp only [w, f, g]
    ac_rfl
  simp_rw [hEach, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  rfl

variable {L : SideLength} {F : Type*} [Fintype F]

/-- The split term of the canonical pinned-arm expansion factors after the
recorded paths and their endpoints have been fixed. The two factors sum
the physical one-arm endpoint kernels over the respective free assignments. -/
theorem openArmCanonical_sum_splitAssignmentWeight
    (C : OpenArmCanonicalInteractionData L (D ⊕ (I ⊕ O)) E F) (v : Interaction)
    (anchor : (D ⊕ (I ⊕ O)) → Torus L) (incoming : D ⊕ (I ⊕ O) → Bool)
    (duration : D ⊕ (I ⊕ O) → ℝ) (ht : ∀ j, 0 < duration j)
    (q : ℝ) (s : D ⊕ (I ⊕ O) → Bool) (hFree : ∀ j : I ⊕ O, s (.inr j) = false)
    (record : D → Torus L) (m : M) (positions : {j : M // j ≠ m} → Torus L)
    (fixed : Set (Torus L)) (separated : Set (Torus L × Torus L)) (x y : Torus L) :
    let model := C.endpointModel v id anchor incoming duration ht
    let k := C.armEndpointFactor v anchor incoming duration
    let x' := restoreFreeMark m positions x
    let y' := restoreFreeMark m positions y
    let mask (z : M → Torus L) : ℝ≥0∞ := (openArmClosedAllowed fixed separated).indicator 1 z
    let U := openArmSplitPositions record
    let R := ENNReal.ofReal (model.selectionWeight q s (Sum.elim record (fun _ ↦ x))) *
      ∏ j : D, k (.inl j) (record j)
    (∑ a : M ≃ I, ∑ b : M ≃ O, if openArmSplitAllowed fixed separated x' y' then
      ENNReal.ofReal (model.selectionWeight q s (U a b x' y')) * ∏ j, k j (U a b x' y' j) else 0) =
      R * ((∑ a : M ≃ I, ∏ j : M, k (.inr (.inl (a j))) (x' j)) * mask x') *
        ((∑ b : M ≃ O, ∏ j : M, k (.inr (.inr (b j))) (y' j)) * mask y') := by
  intro model k x' y' mask U R
  have hOff (j : M) (hj : j ≠ m) : x' j = y' j := by
    change restoreFreeMark m positions x (⟨j, hj⟩ : {j : M // j ≠ m}) = _
    rw [restoreFreeMark_other]
    exact (restoreFreeMark_other m positions y ⟨j, hj⟩).symm
  have hPair : model.pair = id := rfl
  have hFactor := openArm_sum_splitAssignmentWeight model hPair q s hFree record k x' y'
    (fun _ ↦ x) (fun _ ↦ mask x') (fun _ ↦ mask y')
  dsimp only at hFactor
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Eq.trans ?_ hFactor
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [openArmSplitAllowed_iff_of_eq_off fixed separated m hOff]
  by_cases hx : x' ∈ openArmClosedAllowed fixed separated <;>
    by_cases hy : y' ∈ openArmClosedAllowed fixed separated <;> simp [U, mask, hx, hy]

end
end BoseEinstein
