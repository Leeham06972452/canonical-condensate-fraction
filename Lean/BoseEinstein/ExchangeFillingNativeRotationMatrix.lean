import BoseEinstein.ExchangeFillingNativeJointWave
import BoseEinstein.ExchangeFillingKineticSmoothWave

/-! The native pointwise operator agrees with the species matrix on the common chart. -/

namespace BoseEinstein

open Set Filter
open scoped Topology
open scoped BigOperators
noncomputable section

open private swapAt from BoseEinstein.ExchangeFillingCoordinateRotationWave
open private exchangeFillingChartSwap exchangeFillingChartCos exchangeFillingChartSin
  from BoseEinstein.ExchangeFillingLabelledSmoothWave
open private exchangeOneBodyCosine exchangeOneBodySignedSine
  from BoseEinstein.ExchangeFillingOneBodyWave

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem localExchangeTensor_split (ψ : ι → ℝ) (r s : ι → Bool) (a : ι) :
    localExchangeTensor ψ r s = (localExchangeCoefficient (ψ a) (r a) (s a) : ℂ) *
      ∏ i ∈ Finset.univ.erase a, (localExchangeCoefficient (ψ i) (r i) (s i) : ℂ) := by
  unfold localExchangeTensor
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ a)).symm

private theorem localExchangeTensor_update_left_factor (ψ : ι → ℝ) (r s : ι → Bool)
    (a : ι) (t : ℝ) (b : Bool) :
    localExchangeTensor (Function.update ψ a t) (Function.update r a b) s =
      (localExchangeCoefficient t b (s a) : ℂ) *
        ∏ i ∈ Finset.univ.erase a, (localExchangeCoefficient (ψ i) (r i) (s i) : ℂ) := by
  rw [localExchangeTensor_split _ _ _ a, Function.update_self, Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hia := Finset.ne_of_mem_erase hi
  rw [Function.update_of_ne hia, Function.update_of_ne hia]

private theorem localExchangeAmplitude_update_of_zero (ψ : ι → ℝ) (a : ι) (t : ℝ)
    (hZero : ψ a = 0) (U : (ι → Bool) → ℂ) (r : ι → Bool) :
    localExchangeAmplitude (Function.update ψ a t) U r =
      (localExchangeCoefficient t (r a) (r a) : ℂ) * localExchangeAmplitude ψ U r +
        (localExchangeCoefficient t (r a) (!r a) : ℂ) *
          localExchangeAmplitude ψ U (Function.update r a (!r a)) := by
  unfold localExchangeAmplitude
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have h := localExchangeTensor_update_left_factor ψ r s a t (r a)
  rw [Function.update_eq_self] at h
  have h₁ := localExchangeTensor_update_left_factor ψ r s a (ψ a) (r a)
  rw [Function.update_eq_self, Function.update_eq_self] at h₁
  have h₂ := localExchangeTensor_update_left_factor ψ r s a (ψ a) (!r a)
  rw [Function.update_eq_self] at h₂
  rw [h, h₁, h₂, hZero]
  cases r a <;> cases s a <;> simp [localExchangeCoefficient, mul_assoc]

private theorem localExchangeAmplitude_zero (U : (ι → Bool) → ℂ) (r : ι → Bool) :
    localExchangeAmplitude (fun _ ↦ 0) U r = U r := by
  unfold localExchangeAmplitude
  rw [Finset.sum_eq_single r]
  · have h : localExchangeTensor (fun _ ↦ 0) r r = 1 := by
      apply Finset.prod_eq_one
      intro i _
      cases r i <;> simp [localExchangeCoefficient]
    rw [h, one_mul]
  · intro s _ hs
    obtain ⟨i, hi⟩ : ∃ i, r i ≠ s i := by
      by_contra! h
      exact hs (funext h).symm
    rw [localExchangeTensor_eq_zero_of_fixed _ _ _ i rfl hi, zero_mul]
  · simp

variable {L M : SideLength} (o : Torus L) (p : Torus M)

/-- Give the common Cartesian positions their species tags, including a
specified set of discarded labels. -/
def exchangeFillingChartConfiguration
    (z : ι → Fin 3 → ℝ) (d s : ι → Bool) : ι → ExchangeFillingChartPoint L M M :=
  fun i ↦ exchangeFillingChartProject o p p (if d i then none else some (s i)) (z i)

omit [Fintype ι] in
private theorem exchangeFillingChartConfiguration_update
    (z : ι → Fin 3 → ℝ) (d r : ι → Bool) (a : ι) {H : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val)
    (hz : z a ∈ localHalfOpenCube 0 H) (hd : d a = false) :
    swapAt (exchangeFillingChartSwap o p H) a (exchangeFillingChartConfiguration o p z d r) =
      exchangeFillingChartConfiguration o p z d (Function.update r a (!r a)) := by
  have hLiftL := localExchangeLift_project L o (z a) (localExchange_cube_subset hL hz)
  have hLiftM := localExchangeLift_project M p (z a) (localExchange_cube_subset hM hz)
  have hMemL : localExchangeProject L o (z a) ∈ localExchangeCell L o H := by
    change localExchangeLift L o (localExchangeProject L o (z a)) ∈ localHalfOpenCube 0 H
    rwa [hLiftL]
  have hMemM : localExchangeProject M p (z a) ∈ localExchangeCell M p H := by
    change localExchangeLift M p (localExchangeProject M p (z a)) ∈ localHalfOpenCube 0 H
    rwa [hLiftM]
  funext i
  by_cases hi : i = a
  · subst i
    simp only [swapAt, ite_true, exchangeFillingChartConfiguration, hd, Bool.false_eq_true,
      ite_false, Function.update_self]
    cases hr : r a
    · change Sum.inl (localExchangeSwap L M o p H
          (Sum.inl (localExchangeProject L o (z a)))) = Sum.inl (Sum.inr (localExchangeProject M p (z a)))
      rw [localExchangeSwap_inl_of_mem L M o p hMemL]
      simp only [localExchangeTransport, Function.comp_apply, hLiftL]
    · change Sum.inl (localExchangeSwap L M o p H
          (Sum.inr (localExchangeProject M p (z a)))) = Sum.inl (Sum.inl (localExchangeProject L o (z a)))
      rw [localExchangeSwap_inr_of_mem L M o p hMemM]
      simp only [localExchangeTransport, Function.comp_apply, hLiftM]
  · simp only [swapAt, hi, ite_false, exchangeFillingChartConfiguration, Function.update_of_ne hi]

omit [Fintype ι] in
private theorem exchangeFillingPointwiseChartStep_eq_matrix (z : ι → Fin 3 → ℝ) (d r : ι → Bool)
    (a : ι) {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (hz : z a ∈ localHalfOpenCube 0 H) (φ : (Fin 3 → ℝ) → ℝ)
    (U : (ι → ExchangeFillingChartPoint L M M) → ℂ) :
    exchangeFillingPointwiseChartStep o p H φ a U (exchangeFillingChartConfiguration o p z d r) =
      (localExchangeCoefficient (if d a then 0 else φ (z a)) (r a) (r a) : ℂ) *
        U (exchangeFillingChartConfiguration o p z d r) +
      (localExchangeCoefficient (if d a then 0 else φ (z a)) (r a) (!r a) : ℂ) *
        U (exchangeFillingChartConfiguration o p z d (Function.update r a (!r a))) := by
  cases hd : d a with
  | false =>
    have hSwap := exchangeFillingChartConfiguration_update o p z d r a hL hM hz hd
    rw [exchangeFillingPointwiseChartStep, hSwap]
    cases hr : r a
    · simp [exchangeFillingChartConfiguration, hd, hr, exchangeFillingChartProject, exchangeOneBodyCosine,
        exchangeOneBodySignedSine, localExchangeCoefficient, localExchangeAngle, Function.comp_apply,
        localExchangeLift_project L o (z a) (localExchange_cube_subset hL hz)]
    · simp [exchangeFillingChartConfiguration, hd, hr, exchangeFillingChartProject, exchangeOneBodyCosine,
        exchangeOneBodySignedSine, localExchangeCoefficient, localExchangeAngle, Function.comp_apply,
        localExchangeLift_project M p (z a) (localExchange_cube_subset hM hz)]
  | true =>
    cases r a <;> simp [exchangeFillingPointwiseChartStep, exchangeFillingChartConfiguration,
      exchangeFillingChartProject, hd, localExchangeCoefficient]

set_option maxHeartbeats 1000000 in
private theorem exchangeFillingPointwiseChartRotation_eq_partialMatrix
    (z : ι → Fin 3 → ℝ) (d : ι → Bool) {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (hz : ∀ i, z i ∈ localHalfOpenCube 0 H) (φ : (Fin 3 → ℝ) → ℝ)
    (U : (ι → ExchangeFillingChartPoint L M M) → ℂ) (order : List ι) (hOrder : order.Nodup)
    (r : ι → Bool) :
    exchangeFillingPointwiseChartRotation o p H φ order U (exchangeFillingChartConfiguration o p z d r) =
      localExchangeAmplitude (fun i ↦ if i ∈ order ∧ d i = false then φ (z i) else 0)
        (fun s ↦ U (exchangeFillingChartConfiguration o p z d s)) r := by
  induction order generalizing r with
  | nil =>
    simp only [List.not_mem_nil, false_and, ite_false, localExchangeAmplitude_zero]
    rfl
  | cons a rest ih =>
    obtain ⟨ha, hRest⟩ := List.nodup_cons.mp hOrder
    let θ (i : ι) := if i ∈ rest ∧ d i = false then φ (z i) else 0
    have hZero : θ a = 0 := by simp [θ, ha]
    have hUpdate : (fun i ↦ if i ∈ a :: rest ∧ d i = false then φ (z i) else 0) =
        Function.update θ a (if d a then 0 else φ (z a)) := by
      funext i
      by_cases hi : i = a
      · subst i
        cases d a <;> simp
      · simp [List.mem_cons, hi, θ]
    change exchangeFillingPointwiseChartStep o p H φ a
      (exchangeFillingPointwiseChartRotation o p H φ rest U) (exchangeFillingChartConfiguration o p z d r) = _
    rw [exchangeFillingPointwiseChartStep_eq_matrix o p z d r a hL hM (hz a),
      ih hRest r, ih hRest (Function.update r a (!r a)), hUpdate,
      localExchangeAmplitude_update_of_zero θ a _ hZero]

/-- On the common coordinates, the native rotation really is the
finite tensor matrix used for the kinetic and interaction identities. -/
theorem exchangeFillingPointwiseChartRotation_eq_matrix
    (z : ι → Fin 3 → ℝ) (d : ι → Bool) {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (hz : ∀ i, z i ∈ localHalfOpenCube 0 H) (φ : (Fin 3 → ℝ) → ℝ)
    (U : (ι → ExchangeFillingChartPoint L M M) → ℂ) (order : List ι)
    (hOrder : order.Nodup) (hAll : ∀ i, i ∈ order) (r : ι → Bool) :
    exchangeFillingPointwiseChartRotation o p H φ order U (exchangeFillingChartConfiguration o p z d r) =
      localExchangeAmplitude (fun i ↦ if d i then 0 else φ (z i))
        (fun s ↦ U (exchangeFillingChartConfiguration o p z d s)) r := by
  rw [exchangeFillingPointwiseChartRotation_eq_partialMatrix o p z d hL hM hz φ U order hOrder r]
  congr 1
  funext i
  cases d i <;> simp [hAll i]

/-- A discarded label necessarily came from the auxiliary species. -/
def ExchangeFillingCompatibleRoute (d s : ι → Bool) : Prop :=
  ∀ i, d i = true → s i = true

instance (d s : ι → Bool) : Decidable (ExchangeFillingCompatibleRoute d s) := by
  unfold ExchangeFillingCompatibleRoute
  infer_instance

omit [DecidableEq ι] in
private theorem exchangeFillingNativeRoutingValue_eq_screened
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ)
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : (ι → Torus L ⊕ Torus M) → ℂ) (z : ι → Fin 3 → ℝ)
    (d s : ι → Bool) :
    localExchangeScreenedWave
      (fun t a ↦ θ a (fun i ↦ exchangeFillingInputProject o p (t i) (z i)))
      (fun t ↦ U (fun i ↦ exchangeFillingInputProject o p (t i) (z i))) d s =
      if ExchangeFillingCompatibleRoute d s then
        exchangeFillingNativeRoutingValue θ U (exchangeFillingChartConfiguration o p z d s) else 0 := by
  classical
  let x := fun i ↦ exchangeFillingInputProject o p (s i) (z i)
  let y := exchangeFillingChartConfiguration o p z d s
  by_cases h : ExchangeFillingCompatibleRoute d s
  · rw [ite_eq_left h]
    have hf : (fun i ↦ exchangeFillingForgetRoute (y i)) = x := by
      funext i
      by_cases hd : d i = true
      · simp [y, x, exchangeFillingChartConfiguration, exchangeFillingInputProject,
          exchangeFillingChartProject, exchangeFillingForgetRoute, hd, h i hd]
      · have hd' : d i = false := Bool.eq_false_of_not_eq_true hd
        cases hs : s i <;> simp [y, x, exchangeFillingChartConfiguration, exchangeFillingInputProject,
          exchangeFillingChartProject, exchangeFillingForgetRoute, hd', hs]
    have hd : (fun i ↦ exchangeFillingReadRoute (y i)) = d := by
      funext i
      cases hi : d i
      · cases hs : s i <;> simp [y, exchangeFillingChartConfiguration, exchangeFillingChartProject,
          exchangeFillingReadRoute, hi, hs]
      · simp [y, exchangeFillingChartConfiguration, exchangeFillingChartProject,
          exchangeFillingReadRoute, hi]
    change exchangeScreenAssignmentAmplitude (fun i ↦ θ i x) d • U x =
      exchangeFillingNativeRoutingValue θ U y
    simp only [exchangeFillingNativeRoutingValue, hf, hd, Complex.real_smul]
  · rw [ite_eq_right h]
    unfold ExchangeFillingCompatibleRoute at h
    push Not at h
    obtain ⟨i, hi, hs⟩ := h
    have hs' : s i = false := Bool.eq_false_of_not_eq_true hs
    have h0 : θ i x = 0 :=
      hPhysical x i (localExchangeProject L o (z i)) (by simp [x, hs', exchangeFillingInputProject])
    have hAmp : exchangeScreenAssignmentAmplitude (fun i ↦ θ i x) d = 0 := by
      unfold exchangeScreenAssignmentAmplitude
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, h0])
    change _ • U x = 0
    rw [hAmp, zero_smul]

/-- Count genuine output branches once by masking the duplicate
two-species labels on discarded positions. On the common chart, the
result agrees with the screened amplitude used in the kinetic balance. -/
theorem exchangeFillingNativeRotation_eq_screened {H : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) (z : ι → Fin 3 → ℝ)
    (hz : ∀ i, z i ∈ localHalfOpenCube 0 H)
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ)
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : (ι → Torus L ⊕ Torus M) → ℂ) (φ : (Fin 3 → ℝ) → ℝ)
    (order : List ι) (hOrder : order.Nodup) (hAll : ∀ i, i ∈ order)
    (d r : ι → Bool) :
    (if ExchangeFillingCompatibleRoute d r then
      exchangeFillingPointwiseChartRotation o p H φ order (exchangeFillingNativeRoutingValue θ U)
        (exchangeFillingChartConfiguration o p z d r) else 0) =
      localExchangeAmplitude (fun i ↦ if d i then 0 else φ (z i))
        (localExchangeScreenedWave
          (fun s a ↦ θ a (fun i ↦ exchangeFillingInputProject o p (s i) (z i)))
          (fun s ↦ U (fun i ↦ exchangeFillingInputProject o p (s i) (z i))) d) r := by
  classical
  have hRouted := funext (exchangeFillingNativeRoutingValue_eq_screened o p θ hPhysical U z d)
  rw [hRouted]
  let φd (i : ι) := if d i then 0 else φ (z i)
  have hAgree (s t : ι → Bool) (hT : localExchangeTensor φd s t ≠ 0) :
      ExchangeFillingCompatibleRoute d s ↔ ExchangeFillingCompatibleRoute d t := by
    have hAt (i : ι) (hi : d i = true) : s i = t i := by
      by_contra hn
      exact hT (localExchangeTensor_eq_zero_of_fixed φd s t i (by simp [φd, hi]) hn)
    exact ⟨fun h i hi ↦ hAt i hi ▸ h i hi, fun h i hi ↦ (hAt i hi).symm ▸ h i hi⟩
  by_cases hr : ExchangeFillingCompatibleRoute d r
  · rw [ite_eq_left hr, exchangeFillingPointwiseChartRotation_eq_matrix o p z d hL hM hz φ _ order hOrder hAll r]
    unfold localExchangeAmplitude
    apply Finset.sum_congr rfl
    intro s _
    dsimp only
    by_cases hs : ExchangeFillingCompatibleRoute d s
    · rw [ite_eq_left hs]
    · have hZero : localExchangeTensor φd r s = 0 := by
        by_contra hn
        exact hs ((hAgree r s hn).mp hr)
      rw [ite_eq_right hs, hZero, zero_mul, zero_mul]
  · rw [ite_eq_right hr, localExchangeAmplitude]
    symm
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : ExchangeFillingCompatibleRoute d s
    · have hZero : localExchangeTensor φd r s = 0 := by
        by_contra hn
        exact hr ((hAgree r s hn).mpr hs)
      rw [hZero, zero_mul]
    · rw [ite_eq_right hs, mul_zero]

/-- Read the true screened rotation in common Cartesian coordinates, with
one representative for each discarded assignment. -/
def exchangeFillingNativeChartPositionAmplitude (H : ℝ)
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ) (U : (ι → Torus L ⊕ Torus M) → ℂ)
    (φ : (Fin 3 → ℝ) → ℝ) (order : List ι) (x : (ι × Fin 3) → ℝ)
    (d r : ι → Bool) : ℂ :=
  if ExchangeFillingCompatibleRoute d r then
    exchangeFillingPointwiseChartRotation o p H φ order (exchangeFillingNativeRoutingValue θ U)
      (exchangeFillingChartConfiguration o p (fun i k ↦ x (i, k)) d r)
  else 0

/-- The native joint kinetic density in the common chart, before
integration over the labelled position volume. -/
def exchangeFillingNativeChartPositionKinetic (H : ℝ)
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ) (U : (ι → Torus L ⊕ Torus M) → ℂ)
    (φ : (Fin 3 → ℝ) → ℝ) (order : List ι) (x : (ι × Fin 3) → ℝ) : ℝ :=
  ∑ j : ι × Fin 3, ∑ d : ι → Bool, ∑ r : ι → Bool,
    ‖deriv (fun y ↦ exchangeFillingNativeChartPositionAmplitude o p H θ U φ order
      (Function.update x j y) d r) (x j)‖ ^ 2

/-- The native labelled position representative has the exact screened
kinetic density on the Cartesian interior of the common chart. -/
theorem exchangeFillingNativeChartPositionKinetic_eq_screened {H : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val)
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ)
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : (ι → Torus L ⊕ Torus M) → ℂ) (φ : (Fin 3 → ℝ) → ℝ)
    (order : List ι) (hOrder : order.Nodup) (hAll : ∀ i, i ∈ order)
    (x : (ι × Fin 3) → ℝ) (hx : ∀ j, x j ∈ Ioo 0 H) :
    exchangeFillingNativeChartPositionKinetic o p H θ U φ order x =
      localExchangeScreenedPositionKinetic (fun _ ↦ φ)
        (fun X s a ↦ θ a (fun i ↦ exchangeFillingInputProject o p (s i) (fun k ↦ X (i, k))))
        (fun X s ↦ U (fun i ↦ exchangeFillingInputProject o p (s i) (fun k ↦ X (i, k)))) x := by
  unfold exchangeFillingNativeChartPositionKinetic localExchangeScreenedPositionKinetic
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro r _
  congr 2
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds (hx j).1 (hx j).2] with y hy
  have hCommon (i : ι) :
      (fun k ↦ Function.update x j y (i, k)) ∈ localHalfOpenCube 0 H := by
    intro k _
    have h : Function.update x j y (i, k) ∈ Ioo 0 H := by
      by_cases he : (i, k) = j
      · simpa only [he, Function.update_self] using hy
      · rw [Function.update_of_ne he]
        exact hx (i, k)
    exact ⟨h.1.le, by simpa only [Pi.zero_apply, zero_add] using h.2⟩
  exact exchangeFillingNativeRotation_eq_screened o p hL hM _ hCommon θ hPhysical U φ order hOrder hAll d r

/-- Exact interior kinetic balance for the actual native screened
rotation applied to a smooth input of fixed physical number. -/
theorem exchangeFillingNativeChartPositionKinetic_eq {H : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val)
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ)
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (hθ : ExchangeFillingScreenAnglesSmooth o p θ)
    (U : (ι → Torus L ⊕ Torus M) → ℂ) (hU : ExchangeFillingInputSmooth o p U)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : ContDiff ℝ 1 φ)
    (order : List ι) (hOrder : order.Nodup) (hAll : ∀ i, i ∈ order)
    (n : ℕ)
    (hNumber : ∀ (X : ι → Torus L ⊕ Torus M) (s : ι → Bool),
      (∀ i, (if s i then ∃ y, X i = Sum.inr y else ∃ y, X i = Sum.inl y)) →
        localExchangePhysicalCount s ≠ n → U X = 0)
    (x : (ι × Fin 3) → ℝ) (hx : ∀ j, x j ∈ Ioo 0 H) :
    let A (X : (ι × Fin 3) → ℝ) (s : ι → Bool) :=
      U (fun i ↦ exchangeFillingInputProject o p (s i) (fun k ↦ X (i, k)))
    let B (X : (ι × Fin 3) → ℝ) (s : ι → Bool) (a : ι) :=
      θ a (fun i ↦ exchangeFillingInputProject o p (s i) (fun k ↦ X (i, k)))
    exchangeFillingNativeChartPositionKinetic o p H θ U φ order x =
      (∑ j : ι × Fin 3, ∑ s, ‖fderiv ℝ (fun X ↦ A X s) x (Pi.single j 1)‖ ^ 2) +
        localExchangeScreeningPositionCost (fun j s a ↦ fderiv ℝ (fun X ↦ B X s a) x (Pi.single j 1)) (A x) +
        localExchangeRotationPositionCost (B x)
          (fun j ↦ fderiv ℝ (fun X : (ι × Fin 3) → ℝ ↦ φ (fun k ↦ X (j.1, k))) x (Pi.single j 1)) (A x) := by
  dsimp only
  rw [exchangeFillingNativeChartPositionKinetic_eq_screened o p hL hM θ hPhysical U φ order hOrder hAll x hx]
  have hNest : ContDiff ℝ 1 (fun X : (ι × Fin 3) → ℝ ↦ fun i k ↦ X (i, k)) :=
    contDiff_pi.2 fun i ↦ contDiff_pi.2 fun k ↦ contDiff_apply ℝ ℝ (i, k)
  apply localExchangeScreenedPositionKinetic_eq_of_contDiff _ _ _ n (fun _ ↦ hφ)
  · intro s a
    exact ((hθ s a).of_le (by simp)).comp hNest
  · intro s
    exact ((hU s).of_le (by simp)).comp hNest
  · intro X s hN
    apply hNumber _ s _ hN
    intro i
    cases s i <;> exact ⟨_, rfl⟩

end
end BoseEinstein
