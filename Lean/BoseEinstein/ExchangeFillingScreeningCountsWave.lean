import BoseEinstein.CanonicalExchangeCollisionBudget
import BoseEinstein.ExchangeFillingKineticWave
import BoseEinstein.LocalExchangeScreeningTorus

/-!
# Discard and auxiliary number observables for the screened exchange

The discarded label is held fixed during rotation. On a full-exchange
plateau the auxiliary output count is the physical input count. The
difference in a larger region is bounded by its total input collar count.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped BigOperators Classical ENNReal

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The expected weighted discarded count, conditional on the input positions. -/
theorem sum_exchangeScreenAssignmentAmplitude_weighted_discarded
    (θ w : ι → ℝ) :
    (∑ d : ι → Bool, exchangeScreenAssignmentAmplitude θ d ^ 2 *
      ∑ i, if d i then w i else 0) = ∑ i, Real.sin (θ i) ^ 2 * w i := by
  simp_rw [exchangeScreenAssignmentAmplitude_sq, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let p (d : ι → Bool) := cuttingLabelProbability (fun a ↦ Real.sin (θ a) ^ 2) d
  have hTerm (d : ι → Bool) : (if d i then p d * w i else 0) =
      (if d i then p d else 0) * w i := by
    cases d i <;> simp
  change (∑ d : ι → Bool, if d i then p d * w i else 0) = _
  calc
    _ = ∑ d : ι → Bool, (if d i then p d else 0) * w i :=
      Finset.sum_congr rfl fun d _ ↦ hTerm d
    _ = _ := by rw [← Finset.sum_mul]; simp only [p, sum_cuttingLabelProbability_fixed]

/-- One component of the screened and rotated joint wave. The first label
records the particles in the discarded species, which are not rotated. -/
def localExchangeScreenedRotation (φ : ι → ℝ) (θ : (ι → Bool) → ι → ℝ)
    (ψ : (ι → Bool) → ℂ) (d r : ι → Bool) : ℂ :=
  localExchangeAmplitude (fun a ↦ if d a then 0 else φ a)
    (localExchangeScreenedWave θ ψ d) r

private theorem sum_localExchangeScreenedRotation_norm_sq_fixedDiscard
    (φ : ι → ℝ) (θ : (ι → Bool) → ι → ℝ) (ψ : (ι → Bool) → ℂ) (d : ι → Bool) :
    (∑ r, ‖localExchangeScreenedRotation φ θ ψ d r‖ ^ 2) =
      ∑ s, exchangeScreenAssignmentAmplitude (θ s) d ^ 2 * ‖ψ s‖ ^ 2 := by
  have h := sum_localExchangeAmplitude_weighted_norm_sq
    (fun a ↦ if d a then 0 else φ a) (localExchangeScreenedWave θ ψ d)
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
  simpa only [localExchangeScreenedRotation, one_mul, localExchangeScreenedWave,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using h

theorem sum_localExchangeScreenedRotation_norm_sq (φ : ι → ℝ)
    (θ : (ι → Bool) → ι → ℝ) (ψ : (ι → Bool) → ℂ) :
    (∑ d, ∑ r, ‖localExchangeScreenedRotation φ θ ψ d r‖ ^ 2) = ∑ s, ‖ψ s‖ ^ 2 := by
  simp_rw [sum_localExchangeScreenedRotation_norm_sq_fixedDiscard]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_exchangeScreenAssignmentAmplitude_sq, one_mul]

/-- Applying the species rotation leaves the weighted discarded marginal
equal to the sum of the one-label screening probabilities. -/
theorem sum_localExchangeScreenedRotation_discardedCount (φ : ι → ℝ)
    (θ : (ι → Bool) → ι → ℝ) (ψ : (ι → Bool) → ℂ) (w : ι → ℝ) :
    (∑ d, (∑ i, if d i then w i else 0) * ∑ r,
      ‖localExchangeScreenedRotation φ θ ψ d r‖ ^ 2) =
      ∑ s, (∑ i, Real.sin (θ s i) ^ 2 * w i) * ‖ψ s‖ ^ 2 := by
  simp_rw [sum_localExchangeScreenedRotation_norm_sq_fixedDiscard, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  calc
    _ = (∑ d : ι → Bool, exchangeScreenAssignmentAmplitude (θ s) d ^ 2 *
          ∑ i, if d i then w i else 0) * ‖ψ s‖ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun d _ ↦ by ring
    _ = _ := by rw [sum_exchangeScreenAssignmentAmplitude_weighted_discarded]

/-- The marginal weight of one auxiliary output label, with all discarded
and output species assignments summed over. -/
def localExchangeScreenedAuxiliaryMass (φ : ι → ℝ) (θ : (ι → Bool) → ι → ℝ)
    (ψ : (ι → Bool) → ℂ) (i : ι) : ℝ :=
  ∑ d, ∑ r, if d i = false ∧ r i = true then
    ‖localExchangeScreenedRotation φ θ ψ d r‖ ^ 2 else 0

/-- At a fully exchanged site every physical input label is transferred
to the auxiliary output. Screening may act on auxiliary inputs at this site. -/
theorem localExchangeScreenedAuxiliaryMass_plateau (φ : ι → ℝ)
    (θ : (ι → Bool) → ι → ℝ) (ψ : (ι → Bool) → ℂ) (i : ι)
    (hφ : φ i = Real.pi / 2) (hθ : ∀ s, s i = false → θ s i = 0) :
    localExchangeScreenedAuxiliaryMass φ θ ψ i =
      ∑ s, if s i = false then ‖ψ s‖ ^ 2 else 0 := by
  have hBranch (d : ι → Bool) :
      (∑ r, if d i = false ∧ r i = true then
        ‖localExchangeScreenedRotation φ θ ψ d r‖ ^ 2 else 0) =
        ∑ s, if s i = false then
          exchangeScreenAssignmentAmplitude (θ s) d ^ 2 * ‖ψ s‖ ^ 2 else 0 := by
    cases hd : d i with
    | false =>
        let ang (a : ι) := if d a then 0 else φ a
        have hAng : ang i = Real.pi / 2 := by simp [ang, hd, hφ]
        have h := sum_localExchangeAmplitude_weighted_norm_sq ang
          (localExchangeScreenedWave θ ψ d)
          (fun s ↦ if s i = false then 1 else 0) (fun r ↦ if r i = true then 1 else 0) (by
            intro r s hrs
            have hn : r i ≠ s i := fun he ↦ hrs
              (localExchangeTensor_eq_zero_of_plateau ang r s i hAng he)
            revert hn
            cases r i <;> cases s i <;> simp)
        simpa only [hd, true_and, ite_mul, one_mul, zero_mul, localExchangeScreenedRotation,
          localExchangeScreenedWave, ang, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using h
    | true =>
        simp only [Bool.true_eq_false, false_and, ite_false, Finset.sum_const_zero]
        symm
        apply Finset.sum_eq_zero
        intro s _
        by_cases hs : s i = false
        · have hZero : exchangeScreenAssignmentAmplitude (θ s) d = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hd, hθ s hs])
          simp [hs, hZero]
        · simp [hs]
  unfold localExchangeScreenedAuxiliaryMass
  simp_rw [hBranch]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : s i = false
  · simp [hs, ← Finset.sum_mul, sum_exchangeScreenAssignmentAmplitude_sq]
  · simp [hs]

/-- An auxiliary label's output marginal is between zero and the total
input mass, including for a partial rotation. -/
theorem localExchangeScreenedAuxiliaryMass_bounds (φ : ι → ℝ)
    (θ : (ι → Bool) → ι → ℝ) (ψ : (ι → Bool) → ℂ) (i : ι) :
    0 ≤ localExchangeScreenedAuxiliaryMass φ θ ψ i ∧
      localExchangeScreenedAuxiliaryMass φ θ ψ i ≤ ∑ s, ‖ψ s‖ ^ 2 := by
  unfold localExchangeScreenedAuxiliaryMass
  refine ⟨Finset.sum_nonneg fun d _ ↦ Finset.sum_nonneg fun r _ ↦ ?_, ?_⟩
  · split <;> positivity
  · rw [← sum_localExchangeScreenedRotation_norm_sq φ θ ψ]
    exact Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun r _ ↦ by
      split <;> first | exact le_rfl | positivity

/-- A weighted auxiliary count and the input physical count can differ
only on the collar. The bound uses the total unrotated collar occupation. -/
theorem abs_localExchangeScreenedAuxiliaryCount_sub_physicalCount_le_collar
    (φ : ι → ℝ) (θ : (ι → Bool) → ι → ℝ) (ψ : (ι → Bool) → ℂ)
    (inside collar : ι → ℝ) (hc : ∀ i, 0 ≤ collar i)
    (hφ : ∀ i, inside i ≠ 0 → φ i = Real.pi / 2)
    (hθ : ∀ s i, s i = false → θ s i = 0) :
    |(∑ i, (inside i + collar i) * localExchangeScreenedAuxiliaryMass φ θ ψ i) -
      ∑ i, (inside i + collar i) * ∑ s, if s i = false then ‖ψ s‖ ^ 2 else 0| ≤
      ∑ i, collar i * ∑ s, ‖ψ s‖ ^ 2 := by
  let input (i : ι) := ∑ s, if s i = false then ‖ψ s‖ ^ 2 else 0
  let output (i : ι) := localExchangeScreenedAuxiliaryMass φ θ ψ i
  let total := ∑ s, ‖ψ s‖ ^ 2
  change |(∑ i, (inside i + collar i) * output i) -
    ∑ i, (inside i + collar i) * input i| ≤ ∑ i, collar i * total
  have hInside (i : ι) : inside i * (output i - input i) = 0 := by
    by_cases hi : inside i = 0
    · simp [hi]
    · rw [show output i = input i from
        localExchangeScreenedAuxiliaryMass_plateau φ θ ψ i (hφ i hi) (fun s ↦ hθ s i)]
      ring
  rw [← Finset.sum_sub_distrib]
  have hTerm (i : ι) : (inside i + collar i) * output i -
      (inside i + collar i) * input i = collar i * (output i - input i) := by
    linarith only [hInside i]
  simp_rw [hTerm]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have hIn₀ : 0 ≤ input i := Finset.sum_nonneg fun _ _ ↦ by split <;> positivity
  have hIn₁ : input i ≤ total := Finset.sum_le_sum fun _ _ ↦ by
    split <;> first | exact le_rfl | positivity
  obtain ⟨hOut₀, hOut₁⟩ := localExchangeScreenedAuxiliaryMass_bounds φ θ ψ i
  rw [abs_mul, abs_of_nonneg (hc i)]
  apply mul_le_mul_of_nonneg_left _ (hc i)
  exact abs_le.mpr ⟨by linarith only [hIn₁, hOut₀], by linarith only [hIn₀, hOut₁]⟩

/-- The same collar estimate for mean counts under the input position law. -/
theorem abs_integral_localExchangeScreenedAuxiliaryCount_sub_physicalCount_le_collar
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : Ω → ι → ℝ) (θ : Ω → (ι → Bool) → ι → ℝ) (ψ : Ω → (ι → Bool) → ℂ)
    (inside collar : Ω → ι → ℝ) (hc : ∀ ω i, 0 ≤ collar ω i)
    (hφ : ∀ ω i, inside ω i ≠ 0 → φ ω i = Real.pi / 2)
    (hθ : ∀ ω s i, s i = false → θ ω s i = 0) :
    let out (ω : Ω) := ∑ i, (inside ω i + collar ω i) *
      localExchangeScreenedAuxiliaryMass (φ ω) (θ ω) (ψ ω) i
    let input (ω : Ω) := ∑ i, (inside ω i + collar ω i) *
      ∑ s, if s i = false then ‖ψ ω s‖ ^ 2 else 0
    let err (ω : Ω) := ∑ i, collar ω i * ∑ s, ‖ψ ω s‖ ^ 2
    Integrable out μ → Integrable input μ → Integrable err μ →
      |(∫ ω, out ω ∂μ) - (∫ ω, input ω ∂μ)| ≤ ∫ ω, err ω ∂μ := by
  intro out input err hOut hIn hErr
  rw [← integral_sub hOut hIn]
  exact abs_integral_le_integral_abs.trans (integral_mono (hOut.sub hIn).abs hErr
    (fun ω ↦ abs_localExchangeScreenedAuxiliaryCount_sub_physicalCount_le_collar
      (φ ω) (θ ω) (ψ ω) (inside ω) (collar ω) (hc ω) (hφ ω) (hθ ω)))

section CrossScreen

variable {X : Type*}

/-- Physical-to-auxiliary screening in one chart. The physical targets
lie in the enlargement `W` of the support of the auxiliary cutoff. -/
def localExchangeCrossScreenAngle (L : SideLength) (W : Set X) (center : X → Torus L)
    (r : ℝ) (zone : Torus L → ℝ) (x : CoherentPositionConfiguration X)
    (y : Torus L) : ℝ := by
  classical
  exact exchangeScreenAngle (Finset.univ.filter fun i : Fin x.1 ↦ x.2 i ∈ W)
    (fun i ↦ exchangeTorusPairTest L r zone (center (x.2 i)) y)

/-- Close physical targets fully screen auxiliary labels wherever the
spatial cutoff is complete. -/
theorem cos_localExchangeCrossScreenAngle_eq_zero (L : SideLength) (W : Set X)
    (center : X → Torus L) {r : ℝ} (hr : 0 < r) (zone : Torus L → ℝ)
    (x : CoherentPositionConfiguration X) (y : Torus L) (i : Fin x.1)
    (hi : x.2 i ∈ W) (hz : zone y = 1)
    (hNear : torusDistance L y (center (x.2 i)) ≤ 2 * r) :
    Real.cos (localExchangeCrossScreenAngle L W center r zone x y) = 0 := by
  classical
  exact exchangeTorusPair_cos_eq_zero _ L hr zone _ y
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) hz hNear

/-- The conditional mean discarded count charges each auxiliary label
at most once per close physical target. -/
theorem localExchangeCrossScreenAngle_loss_le (L : SideLength) (W : Set X)
    (center : X → Torus L) {r : ℝ} (hr : 0 < r) (zone : Torus L → ℝ)
    (p : CoherentPositionConfiguration X × CoherentPositionConfiguration (Torus L)) :
    ENNReal.ofReal (∑ j : Fin p.2.1,
      Real.sin (localExchangeCrossScreenAngle L W center r zone p.1 (p.2.2 j)) ^ 2) ≤
      localExchangeCrossCollision (localExchangeCollisionRegion L W center (3 * r)) p := by
  classical
  let R := localExchangeCollisionRegion L W center (3 * r)
  let a (i : Fin p.1.1) (j : Fin p.2.1) : ℝ := if (p.1.2 i, p.2.2 j) ∈ R then 1 else 0
  have ha (i : Fin p.1.1) (j : Fin p.2.1) : 0 ≤ a i j := by
    unfold a
    split <;> norm_num
  have hPoint (j : Fin p.2.1) :
      Real.sin (localExchangeCrossScreenAngle L W center r zone p.1 (p.2.2 j)) ^ 2 ≤
      ∑ i, a i j := by
    unfold localExchangeCrossScreenAngle
    refine (exchangeScreenAngle_loss_le _ _ (fun i ↦ (p.1.2 i, p.2.2 j) ∈ R)
      (fun i hi hNear ↦ ?_)).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun i _ _ ↦ ha i j))
    have hiW := (Finset.mem_filter.mp hi).2
    have hFar : 3 * r ≤ torusDistance L (p.2.2 j) (center (p.1.2 i)) := by
      apply le_of_lt
      rw [torusDistance_comm L]
      exact lt_of_not_ge (fun hd ↦ hNear ⟨hiW, hd⟩)
    exact exchangeTorusPairTest_eq_zero L hr zone hFar
  apply (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun j _ ↦ hPoint j)).trans_eq
  rw [Finset.sum_comm, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ha i j)]
  unfold localExchangeCrossCollision
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ ha i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : (p.1.2 i, p.2.2 j) ∈ R <;> simp [a, R, h]

private theorem localExchangeCountIndicator_ne_top {Z : Type*} (S : Set Z) (z : Z) :
    S.indicator (fun _ : Z ↦ (1 : ℝ≥0∞)) z ≠ ⊤ := by
  by_cases hz : z ∈ S <;> simp [hz]

private theorem localExchangeCrossCollision_ne_top {Y : Type*}
    (R : Set (X × Y))
    (p : CoherentPositionConfiguration X × CoherentPositionConfiguration Y) :
    localExchangeCrossCollision R p ≠ ⊤ := by
  unfold localExchangeCrossCollision
  exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦
    localExchangeCountIndicator_ne_top _ _

/-- The screening gradient and the first-intensity estimate count the
same pair incidences, with the two finite sums taken in reverse order. -/
theorem exchangeScreenCollisionCount_cross_eq_toReal {Y : Type*} (R : Set (X × Y))
    (p : CoherentPositionConfiguration X × CoherentPositionConfiguration Y)
    (W : Set X) (hW : ∀ x y, (x, y) ∈ R → x ∈ W) :
    exchangeScreenCollisionCount
      (fun _ : Fin p.2.1 ↦ Finset.univ.filter fun i : Fin p.1.1 ↦ p.1.2 i ∈ W)
      (fun j i ↦ (p.1.2 i, p.2.2 j) ∈ R) = (localExchangeCrossCollision R p).toReal := by
  let ind (i : Fin p.1.1) (j : Fin p.2.1) : ℝ≥0∞ :=
    R.indicator (fun _ ↦ 1) (p.1.2 i, p.2.2 j)
  have hInd (i : Fin p.1.1) (j : Fin p.2.1) : ind i j ≠ ⊤ :=
    localExchangeCountIndicator_ne_top _ _
  change (∑ j : Fin p.2.1, ∑ i ∈ Finset.univ.filter (fun i : Fin p.1.1 ↦ p.1.2 i ∈ W),
    if (p.1.2 i, p.2.2 j) ∈ R then (1 : ℝ) else 0) = (∑ i, ∑ j, ind i j).toReal
  have hRow (i : Fin p.1.1) : (∑ j, ind i j).toReal = ∑ j, (ind i j).toReal :=
    ENNReal.toReal_sum (fun j _ ↦ hInd i j)
  rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.sum_ne_top.mpr (fun j _ ↦ hInd i j))]
  simp_rw [hRow]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin p.1.1)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : (p.1.2 i, p.2.2 j) ∈ R
  · simp [ind, h, hW _ _ h]
  · simp [ind, h]

/-- Pairwise Cartesian derivative bounds yield a kinetic error controlled
by the same cross-collision observable as the discard bound. -/
theorem sum_exchangeScreenAngle_deriv_sq_le_crossCollision {Y κ : Type*} [Fintype κ]
    (R : Set (X × Y)) (p : CoherentPositionConfiguration X × CoherentPositionConfiguration Y)
    (W : Set X) (hW : ∀ x y, (x, y) ∈ R → x ∈ W)
    (q : Fin p.2.1 → Fin p.1.1 → κ → ℝ → ℝ) (dq : Fin p.2.1 → Fin p.1.1 → κ → ℝ)
    (t : κ → ℝ) (M : ℝ) :
    let targets := Finset.univ.filter (fun i : Fin p.1.1 ↦ p.1.2 i ∈ W)
    (∀ j i k, i ∈ targets → 0 ≤ q j i k (t k)) →
    (∀ j i k, i ∈ targets → q j i k (t k) ≤ 1) →
    (∀ j i k, i ∈ targets → HasDerivAt (q j i k) (dq j i k) (t k)) →
    (∀ j i, i ∈ targets → (∑ k, dq j i k ^ 2) ≤
      if (p.1.2 i, p.2.2 j) ∈ R then M else 0) →
    (∑ j, ∑ k, deriv (fun z ↦ exchangeScreenAngle targets (fun i ↦ q j i k z)) (t k) ^ 2) ≤
      Real.pi ^ 2 * M * (localExchangeCrossCollision R p).toReal := by
  intro targets h₀ h₁ hd hLocal
  rw [← exchangeScreenCollisionCount_cross_eq_toReal R p W hW]
  exact sum_exchangeScreenAngle_deriv_sq_le_collisionCount (fun _ ↦ targets) q dq t
    (fun j i ↦ (p.1.2 i, p.2.2 j) ∈ R) M h₀ h₁ hd hLocal

variable [MeasurableSpace X]

private theorem lintegral_localExchangeCrossCollision_torus_le [Nonempty X]
    (L : SideLength) (P : Measure (CoherentPositionConfiguration X)) [SFinite P]
    (Q : Measure (CoherentPositionConfiguration (Torus L))) [SFinite Q]
    {W : Set X} (hW : MeasurableSet W) {center : X → Torus L} (hcenter : Measurable center)
    {r : ℝ} (hr : 0 < r) {C : ℝ≥0∞}
    (hFirst : ∀ S : Set (Torus L), MeasurableSet S →
      (∫⁻ z, localExchangePositionCount S z ∂Q) ≤ C * volume S) :
    (∫⁻ p, localExchangeCrossCollision (localExchangeCollisionRegion L W center (3 * r)) p
      ∂P.prod Q) ≤ (C * ENNReal.ofReal (4 * Real.pi * (3 * r) ^ 3)) *
        (∫⁻ x, localExchangePositionCount W x ∂P) := by
  have hR := measurableSet_localExchangeCollisionRegion L hW hcenter (3 * r)
  refine lintegral_localExchangeCrossCollision_le P Q volume hW hR hFirst
    (fun _ _ h ↦ h.1) (fun x ↦ ?_)
  have hBall : (fun y ↦ (x, y)) ⁻¹' localExchangeCollisionRegion L W center (3 * r) ⊆
      deletionTorusExclusionBall L (center x) (3 * r) := fun _ hy ↦ hy.2
  have hBound := ENNReal.ofReal_le_ofReal
    (volume_deletionTorusExclusionBall_le L (center x) (show 0 ≤ 3 * r by positivity))
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hBound
  exact (measure_mono hBall).trans hBound

/-- The physical-only screening of the filling exchange needs only the
auxiliary first intensity. The volume of the individual proximity ball
appears as a cubic prefactor multiplying the physical collar count. -/
theorem lintegral_localExchangeCrossScreenAngle_loss_le [Nonempty X]
    (L : SideLength) (P : Measure (CoherentPositionConfiguration X)) [SFinite P]
    (Q : Measure (CoherentPositionConfiguration (Torus L))) [SFinite Q]
    {W : Set X} (hW : MeasurableSet W) {center : X → Torus L} (hcenter : Measurable center)
    {r : ℝ} (hr : 0 < r) (zone : Torus L → ℝ) {C : ℝ≥0∞}
    (hFirst : ∀ S : Set (Torus L), MeasurableSet S →
      (∫⁻ z, localExchangePositionCount S z ∂Q) ≤ C * volume S) :
    (∫⁻ p, ENNReal.ofReal (∑ j : Fin p.2.1,
      Real.sin (localExchangeCrossScreenAngle L W center r zone p.1 (p.2.2 j)) ^ 2)
      ∂P.prod Q) ≤ (C * ENNReal.ofReal (4 * Real.pi * (3 * r) ^ 3)) *
        (∫⁻ x, localExchangePositionCount W x ∂P) :=
  (lintegral_mono (localExchangeCrossScreenAngle_loss_le L W center hr zone)).trans
    (lintegral_localExchangeCrossCollision_torus_le L P Q hW hcenter hr hFirst)

/-- The real expected number of screened cross pairs is finite as soon as
the physical collar has finite mean count and the auxiliary first intensity
is bounded. This is the count appearing in the angular kinetic estimate. -/
theorem integral_localExchangeCrossCollision_torus_le [Nonempty X]
    (L : SideLength) (P : Measure (CoherentPositionConfiguration X)) [SFinite P]
    (Q : Measure (CoherentPositionConfiguration (Torus L))) [SFinite Q]
    {W : Set X} (hW : MeasurableSet W) {center : X → Torus L} (hcenter : Measurable center)
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hFirst : ∀ S : Set (Torus L), MeasurableSet S →
      (∫⁻ z, localExchangePositionCount S z ∂Q) ≤ ENNReal.ofReal C * volume S)
    (hPhysicalFinite : (∫⁻ x, localExchangePositionCount W x ∂P) ≠ ⊤) :
    let count (p : CoherentPositionConfiguration X × CoherentPositionConfiguration (Torus L)) :=
      (localExchangeCrossCollision (localExchangeCollisionRegion L W center (3 * r)) p).toReal
    Integrable count (P.prod Q) ∧
      (∫ p, count p ∂P.prod Q) ≤ 108 * Real.pi * C * r ^ 3 *
        (∫ x, (localExchangePositionCount W x).toReal ∂P) := by
  dsimp only
  have hM := (measurable_localExchangeCrossCollision
    (measurableSet_localExchangeCollisionRegion L hW hcenter (3 * r))).aemeasurable (μ := P.prod Q)
  have hCross := lintegral_localExchangeCrossCollision_torus_le L P Q hW hcenter hr hFirst
  have hFinite : ENNReal.ofReal C * ENNReal.ofReal (4 * Real.pi * (3 * r) ^ 3) *
      (∫⁻ x, localExchangePositionCount W x ∂P) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hPhysicalFinite
  refine ⟨integrable_toReal_of_lintegral_ne_top hM
    (ne_of_lt (hCross.trans_lt hFinite.lt_top)), ?_⟩
  have hNPoint (x : CoherentPositionConfiguration X) : localExchangePositionCount W x ≠ ⊤ := by
    unfold localExchangePositionCount
    exact ENNReal.sum_ne_top.mpr fun i _ ↦ localExchangeCountIndicator_ne_top W (x.2 i)
  rw [integral_toReal hM (Filter.Eventually.of_forall fun p ↦
    (localExchangeCrossCollision_ne_top _ p).lt_top),
    integral_toReal (measurable_localExchangePositionCount hW).aemeasurable
      (Filter.Eventually.of_forall fun x ↦ (hNPoint x).lt_top)]
  refine (ENNReal.toReal_mono hFinite hCross).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    ENNReal.toReal_ofReal (show 0 ≤ 4 * Real.pi * (3 * r) ^ 3 by positivity)]
  ring

end CrossScreen

end
end BoseEinstein
