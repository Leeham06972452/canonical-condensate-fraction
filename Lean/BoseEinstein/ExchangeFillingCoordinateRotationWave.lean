import BoseEinstein.ExchangeFillingOneBodyWave

/-!
# Coordinate rotations on the many-particle position space

A common-chart rotation acts on one coordinate of the product position
space. Different coordinates commute. Their finite composition is the
actual labelled position-space rotation.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal

noncomputable section

open private twoCycleRotation twoCycleRotationMap_ae
  exchangeOneBodyCosine exchangeOneBodySignedSine exchangeOneBodyCoefficients
  from BoseEinstein.ExchangeFillingOneBodyWave

variable {X α : Type*} [MeasurableSpace X] [Fintype α] [DecidableEq α]
  {μ : Measure X} [SigmaFinite μ]

private def swapAt (S : X → X) (a : α) (x : α → X) : α → X :=
  fun i ↦ if i = a then S (x i) else x i

private theorem measurePreserving_swapAt (S : X → X) (hS : MeasurePreserving S μ μ) (a : α) :
    MeasurePreserving (swapAt S a) (Measure.pi fun _ : α ↦ μ) (Measure.pi fun _ : α ↦ μ) := by
  let g (i : α) (x : X) := if i = a then S x else x
  have hg (i : α) : MeasurePreserving (g i) μ μ := by
    by_cases h : i = a
    · simpa only [g, h, ite_true] using hS
    · have hId : MeasurePreserving (fun x : X ↦ x) μ μ := MeasurePreserving.id μ
      simpa only [g, h, ite_false] using hId
  exact measurePreserving_pi _ _ hg

omit [MeasurableSpace X] [Fintype α] in
private theorem involutive_swapAt (S : X → X) (hS : Function.Involutive S) (a : α) :
    Function.Involutive (swapAt S a) := by
  intro x
  funext i
  by_cases h : i = a
  · simpa only [swapAt, h, ite_true] using hS (x a)
  · simp only [swapAt, h, ite_false]

omit [MeasurableSpace X] [Fintype α] in
private theorem commute_swapAt (S : X → X) {a b : α} (hab : a ≠ b) :
    Function.Commute (swapAt S a) (swapAt S b) := by
  intro x
  funext i
  by_cases ha : i = a
  · subst i
    simp [swapAt, hab]
  · by_cases hb : i = b
    · subst i
      simp [swapAt, hab.symm]
    · simp [swapAt, ha, hb]

omit [DecidableEq α] [SigmaFinite μ] in
private theorem singleCoordinate_memLp (c : X → ℝ) (hc : Measurable c)
    (hUnit : ∀ x, c x ^ 2 ≤ 1) (a : α) :
    MemLp (fun x : α → X ↦ (c (x a) : ℂ)) ∞ (Measure.pi fun _ : α ↦ μ) := by
  refine memLp_top_of_bound
    (Complex.continuous_ofReal.measurable.comp (hc.comp (measurable_pi_apply a))).aestronglyMeasurable
    1 (.of_forall fun x ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by
    simpa only [sq_abs, one_pow] using hUnit (x a))

omit [MeasurableSpace X] in
private theorem twoCycle_le_left (c d : X → ℝ) (h : ∀ x, c x ^ 2 + d x ^ 2 = 1) (x : X) :
    c x ^ 2 ≤ 1 := by linarith only [h x, sq_nonneg (d x)]

omit [MeasurableSpace X] in
private theorem twoCycle_le_right (c d : X → ℝ) (h : ∀ x, c x ^ 2 + d x ^ 2 = 1) (x : X) :
    d x ^ 2 ≤ 1 := by linarith only [h x, sq_nonneg (c x)]

variable (S : X → X) (hS : MeasurePreserving S μ μ) (hInv : Function.Involutive S)
  (c d : X → ℝ) (hc : Measurable c) (hd : Measurable d)
  (hEven : ∀ x, c (S x) = c x) (hOdd : ∀ x, d (S x) = -d x)
  (hUnit : ∀ x, c x ^ 2 + d x ^ 2 = 1)

/-- Apply the chart rotation to the specified coordinate in the labelled
product wave. All other coordinates keep their original positions. -/
def exchangeFillingRotateCoordinate (a : α) :
    Lp ℂ 2 (Measure.pi fun _ : α ↦ μ) →ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : α ↦ μ) :=
  twoCycleRotation (swapAt S a) (measurePreserving_swapAt S hS a) (involutive_swapAt S hInv a)
    (fun x ↦ c (x a)) (fun x ↦ d (x a))
    (singleCoordinate_memLp c hc (twoCycle_le_left c d hUnit) a)
    (singleCoordinate_memLp d hd (twoCycle_le_right c d hUnit) a)
    (fun x ↦ by simpa only [swapAt, ite_true] using hEven (x a))
    (fun x ↦ by simpa only [swapAt, ite_true] using hOdd (x a))
    (fun x ↦ hUnit (x a))

/-- One coordinate rotation has the prescribed pointwise mixing formula
on the full configuration space. -/
theorem exchangeFillingRotateCoordinate_ae (a : α) (u : Lp ℂ 2 (Measure.pi fun _ : α ↦ μ)) :
    exchangeFillingRotateCoordinate S hS hInv c d hc hd hEven hOdd hUnit a u =ᵐ[Measure.pi fun _ : α ↦ μ]
      fun x ↦ (c (x a) : ℂ) * u x + (d (x a) : ℂ) * u (swapAt S a x) :=
  twoCycleRotationMap_ae _ _ _ _ _ _ u

/-- Rotations of two different particle coordinates commute as operators
on the position Hilbert space. -/
theorem exchangeFillingRotateCoordinate_commute {a b : α} (hab : a ≠ b) :
    Function.Commute
      (exchangeFillingRotateCoordinate S hS hInv c d hc hd hEven hOdd hUnit a)
      (exchangeFillingRotateCoordinate S hS hInv c d hc hd hEven hOdd hUnit b) := by
  let R := exchangeFillingRotateCoordinate (α := α) S hS hInv c d hc hd hEven hOdd hUnit
  have hR := exchangeFillingRotateCoordinate_ae (α := α) S hS hInv c d hc hd hEven hOdd hUnit
  intro u
  apply Lp.ext
  filter_upwards [hR a (R b u), hR b (R a u), hR a u, hR b u,
    (measurePreserving_swapAt S hS a).quasiMeasurePreserving.ae (hR b u),
    (measurePreserving_swapAt S hS b).quasiMeasurePreserving.ae (hR a u)] with x ha hb hau hbu hba hab'
  change R a (R b u) x = R b (R a u) x
  change R a (R b u) x = (c (x a) : ℂ) * R b u x + (d (x a) : ℂ) * R b u (swapAt S a x) at ha
  change R b (R a u) x = (c (x b) : ℂ) * R a u x + (d (x b) : ℂ) * R a u (swapAt S b x) at hb
  change R a u x = (c (x a) : ℂ) * u x + (d (x a) : ℂ) * u (swapAt S a x) at hau
  change R b u x = (c (x b) : ℂ) * u x + (d (x b) : ℂ) * u (swapAt S b x) at hbu
  change R b u (swapAt S a x) = (c ((swapAt S a x) b) : ℂ) * u (swapAt S a x) +
    (d ((swapAt S a x) b) : ℂ) * u (swapAt S b (swapAt S a x)) at hba
  change R a u (swapAt S b x) = (c ((swapAt S b x) a) : ℂ) * u (swapAt S b x) +
    (d ((swapAt S b x) a) : ℂ) * u (swapAt S a (swapAt S b x)) at hab'
  rw [ha, hb, hau, hbu, hba, hab', (commute_swapAt S hab x)]
  simp only [swapAt, hab, hab.symm, ite_false]
  ring

/-- Compose the native coordinate rotations on the labelled position
wave, retaining an exact Hilbert-space isometry. -/
def exchangeFillingRotateCoordinates (order : List α) :
    Lp ℂ 2 (Measure.pi fun _ : α ↦ μ) →ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : α ↦ μ) :=
  order.foldr (fun a T ↦ (exchangeFillingRotateCoordinate S hS hInv c d hc hd hEven hOdd hUnit a).comp T)
    (LinearIsometry.id)

set_option maxHeartbeats 700000 in
/-- The native many-particle rotation does not depend on the order used
to enumerate the labels. -/
theorem exchangeFillingRotateCoordinates_eq_of_perm {xs ys : List α} (h : xs.Perm ys) :
    exchangeFillingRotateCoordinates S hS hInv c d hc hd hEven hOdd hUnit xs =
      exchangeFillingRotateCoordinates S hS hInv c d hc hd hEven hOdd hUnit ys := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
      simp only [exchangeFillingRotateCoordinates, List.foldr_cons] at ih ⊢
      rw [ih]
  | swap a b l =>
      by_cases hEq : a = b
      · subst b
        rfl
      apply LinearIsometry.ext
      intro u
      simp only [exchangeFillingRotateCoordinates, List.foldr_cons]
      exact exchangeFillingRotateCoordinate_commute S hS hInv c d hc hd hEven hOdd hUnit
        (Ne.symm hEq) _
  | trans _ _ i₁ i₂ => exact i₁.trans i₂

omit [DecidableEq α] in
private theorem measurePreserving_waveRelabel (p : Equiv.Perm α) :
    MeasurePreserving (fun x : α → X ↦ x ∘ p) (Measure.pi fun _ : α ↦ μ)
      (Measure.pi fun _ : α ↦ μ) :=
  (measurePreserving_piCongrLeft (fun _ : α ↦ μ) p).symm _

private abbrev waveRelabel (p : Equiv.Perm α) :
    Lp ℂ 2 (Measure.pi fun _ : α ↦ μ) →ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : α ↦ μ) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_waveRelabel p)

omit [DecidableEq α] in
private theorem waveRelabel_ae (p : Equiv.Perm α) (u : Lp ℂ 2 (Measure.pi fun _ : α ↦ μ)) :
    waveRelabel p u =ᵐ[Measure.pi fun _ : α ↦ μ] fun x ↦ u (x ∘ p) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_waveRelabel p)

set_option maxHeartbeats 700000 in
private theorem exchangeFillingRotateCoordinate_relabel (p : Equiv.Perm α) (a : α)
    (u : Lp ℂ 2 (Measure.pi fun _ : α ↦ μ)) :
    waveRelabel p (exchangeFillingRotateCoordinate S hS hInv c d hc hd hEven hOdd hUnit a u) =
      exchangeFillingRotateCoordinate S hS hInv c d hc hd hEven hOdd hUnit (p a) (waveRelabel p u) := by
  let R := exchangeFillingRotateCoordinate (α := α) S hS hInv c d hc hd hEven hOdd hUnit
  have hR := exchangeFillingRotateCoordinate_ae (α := α) S hS hInv c d hc hd hEven hOdd hUnit
  have hComm (x : α → X) : swapAt S a (x ∘ p) = swapAt S (p a) x ∘ p := by
    funext i
    by_cases h : i = a
    · simp [swapAt, h]
    · simp [swapAt, h, show p i ≠ p a from fun he ↦ h (p.injective he)]
  apply Lp.ext
  filter_upwards [waveRelabel_ae p (R a u), hR (p a) (waveRelabel p u), waveRelabel_ae p u,
    (measurePreserving_waveRelabel (μ := μ) p).quasiMeasurePreserving.ae (hR a u),
    (measurePreserving_swapAt S hS (p a)).quasiMeasurePreserving.ae (waveRelabel_ae p u)]
    with x h₁ h₂ h₃ h₄ h₅
  change waveRelabel p (R a u) x = R (p a) (waveRelabel p u) x
  change R a u (x ∘ p) = (c (x (p a)) : ℂ) * u (x ∘ p) +
    (d (x (p a)) : ℂ) * u (swapAt S a (x ∘ p)) at h₄
  change waveRelabel p u (swapAt S (p a) x) = u (swapAt S (p a) x ∘ p) at h₅
  rw [h₁, h₂, h₃, h₄, h₅, hComm]

private theorem exchangeFillingRotateCoordinates_relabel (p : Equiv.Perm α) (order : List α)
    (u : Lp ℂ 2 (Measure.pi fun _ : α ↦ μ)) :
    waveRelabel p (exchangeFillingRotateCoordinates S hS hInv c d hc hd hEven hOdd hUnit order u) =
      exchangeFillingRotateCoordinates S hS hInv c d hc hd hEven hOdd hUnit (order.map p)
        (waveRelabel p u) := by
  induction order with
  | nil => rfl
  | cons a tail ih =>
    let R := exchangeFillingRotateCoordinate (α := α) S hS hInv c d hc hd hEven hOdd hUnit
    let T := exchangeFillingRotateCoordinates (α := α) S hS hInv c d hc hd hEven hOdd hUnit
    change waveRelabel p (R a (T tail u)) = R (p a) (T (tail.map p) (waveRelabel p u))
    rw [exchangeFillingRotateCoordinate_relabel S hS hInv c d hc hd hEven hOdd hUnit p a (T tail u), ih]

/-- Rotating every label once preserves the permutation symmetry of the
input. The enumerating list may be permuted freely. -/
theorem exchangeFillingRotateCoordinates_preserves_symmetry (order : List α)
    (hOrder : ∀ p : Equiv.Perm α, (order.map p).Perm order)
    (u : Lp ℂ 2 (Measure.pi fun _ : α ↦ μ))
    (hSym : ∀ p : Equiv.Perm α, ∀ᵐ x ∂(Measure.pi fun _ : α ↦ μ), u (x ∘ p) = u x) :
    ∀ p : Equiv.Perm α, ∀ᵐ x ∂(Measure.pi fun _ : α ↦ μ),
      exchangeFillingRotateCoordinates S hS hInv c d hc hd hEven hOdd hUnit order u (x ∘ p) =
        exchangeFillingRotateCoordinates S hS hInv c d hc hd hEven hOdd hUnit order u x := by
  intro p
  let T := exchangeFillingRotateCoordinates (α := α) S hS hInv c d hc hd hEven hOdd hUnit
  have hInvariant : waveRelabel p u = u := Lp.ext ((waveRelabel_ae p u).trans (hSym p))
  have h := exchangeFillingRotateCoordinates_relabel S hS hInv c d hc hd hEven hOdd hUnit p order u
  change waveRelabel p (T order u) = T (order.map p) (waveRelabel p u) at h
  have hOrderEq : T (order.map p) = T order :=
    exchangeFillingRotateCoordinates_eq_of_perm S hS hInv c d hc hd hEven hOdd hUnit (hOrder p)
  rw [hInvariant, hOrderEq] at h
  have hWave := waveRelabel_ae p (T order u)
  rw [h] at hWave
  exact hWave.symm

/-- Rotate the actual labelled position space of two different tori
using their common chart. -/
def exchangeFillingLabelledChartRotation (L M : SideLength) (o : Torus L) (p : Torus M)
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hsupp : Function.support φ ⊆ localHalfOpenCube 0 H) (order : List α) :
    Lp ℂ 2 (Measure.pi fun _ : α ↦ localExchangeSumVolume L M) →ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.pi fun _ : α ↦ localExchangeSumVolume L M) := by
  let _ : IsFiniteMeasure (localExchangeSumVolume L M) := by
    unfold localExchangeSumVolume
    infer_instance
  have h := exchangeOneBodyCoefficients L M o p hL hM φ hφ hsupp
  exact exchangeFillingRotateCoordinates (localExchangeSwap L M o p H)
    (measurePreserving_localExchangeSwap L M o p hL hM) (localExchangeSwap_involutive L M o p hL hM)
    (exchangeOneBodyCosine L M o p φ) (exchangeOneBodySignedSine L M o p φ) h.1 h.2.1
    h.2.2.1 h.2.2.2.1 h.2.2.2.2 order

end
end BoseEinstein
