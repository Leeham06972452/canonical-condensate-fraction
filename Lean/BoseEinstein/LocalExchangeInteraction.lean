import BoseEinstein.LocalParticleExchangeKinetic

/-!
# Interaction of screened species rotations

The pair observable sums over assignments with both labels in one output.
The sum over spectator species is essential: it cancels every term joining
different spectator assignments. Fixed physical number then cancels the
remaining coherence between a physical pair and an auxiliary pair.
-/

namespace BoseEinstein

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability weight for a given pair to be in one output species. -/
def localExchangePairMass (i j : ι) (b : Bool) (ψ : (ι → Bool) → ℂ) : ℝ :=
  ∑ r, if r i = b ∧ r j = b then ‖ψ r‖ ^ 2 else 0

private theorem localExchangeCoefficient_orthogonal (θ : ℝ) (s t : Bool) :
    (∑ r : Bool, localExchangeCoefficient θ r s * localExchangeCoefficient θ r t) =
      if s = t then 1 else 0 := by
  have h := Real.sin_sq_add_cos_sq θ
  cases s <;> cases t <;> simp [localExchangeCoefficient] <;> nlinarith

private theorem localExchange_pairKernel (θ : ι → ℝ) (i j : ι) (b : Bool)
    (s t : ι → Bool) :
    (∑ r : ι → Bool, if r i = b ∧ r j = b then
      localExchangeTensor θ r s * localExchangeTensor θ r t else 0) =
      ∏ k, if k = i ∨ k = j then
        (localExchangeCoefficient (θ k) b (s k) * localExchangeCoefficient (θ k) b (t k) : ℂ)
      else if s k = t k then 1 else 0 := by
  let f (k : ι) (r : Bool) : ℂ :=
    if (k = i ∨ k = j) ∧ r ≠ b then 0 else
      ↑(localExchangeCoefficient (θ k) r (s k) * localExchangeCoefficient (θ k) r (t k))
  calc
    _ = ∑ r : ι → Bool, ∏ k, f k (r k) := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : r i = b ∧ r j = b
      · rw [ite_eq_left h, localExchangeTensor, localExchangeTensor, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro k _
        by_cases hk : k = i ∨ k = j
        · rcases hk with rfl | rfl <;> simp [f, h.1, h.2, Complex.ofReal_mul]
        · simp [f, hk, Complex.ofReal_mul]
      · rw [ite_eq_right h]
        push Not at h
        by_cases hi : r i = b
        · exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [f, h hi])).symm
        · exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hi])).symm
    _ = ∏ k, ∑ r : Bool, f k r := (Fintype.prod_sum f).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : k = i ∨ k = j
      · rw [ite_eq_left hk, Finset.sum_eq_single b]
        · simp [f, hk, Complex.ofReal_mul]
        · intro r _ hr
          simp [f, hk, hr]
        · simp
      · simp only [f, hk, false_and, ite_false, ← Complex.ofReal_sum,
          localExchangeCoefficient_orthogonal]
        split <;> simp

private theorem localExchangePhysicalCount_pair_split {i j : ι} (hij : i ≠ j) (s : ι → Bool) :
    localExchangePhysicalCount s =
      (∑ k ∈ (Finset.univ.erase i).erase j, if s k then 0 else 1) +
        (if s j then 0 else 1) + (if s i then 0 else 1) := by
  rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
    Finset.sum_erase_add _ _ (Finset.mem_univ _), localExchangePhysicalCount]

private theorem eq_of_same_pair_of_physicalCount {i j : ι} (hij : i ≠ j)
    {s t : ι → Bool} (hs : s i = s j) (ht : t i = t j)
    (hcount : localExchangePhysicalCount s = localExchangePhysicalCount t)
    (hrest : ∀ k, k ≠ i → k ≠ j → s k = t k) : s = t := by
  have hsum : (∑ k ∈ (Finset.univ.erase i).erase j, if s k then (0 : ℕ) else 1) =
      ∑ k ∈ (Finset.univ.erase i).erase j, if t k then 0 else 1 := by
    apply Finset.sum_congr rfl
    intro k hk
    have h := Finset.mem_erase.mp hk
    rw [hrest k (Finset.ne_of_mem_erase h.2) h.1]
  rw [localExchangePhysicalCount_pair_split hij s, localExchangePhysicalCount_pair_split hij t,
    hsum, ← hs, ← ht] at hcount
  have hi : s i = t i := by
    cases hsi : s i <;> cases hti : t i <;> simp [hsi, hti] at hcount ⊢ <;> omega
  funext k
  by_cases hki : k = i
  · rwa [hki]
  by_cases hkj : k = j
  · rwa [hkj, ← hs, ← ht]
  exact hrest k hki hkj

private theorem localExchangeAmplitude_pair_eq_of_mixed_screening (θ : ι → ℝ)
    (i j : ι) (b : Bool) (ψ : (ι → Bool) → ℂ)
    (hMixed : ∀ s, s i ≠ s j → ψ s ≠ 0 →
      localExchangeCoefficient (θ i) b (s i) * localExchangeCoefficient (θ j) b (s j) = 0)
    (r : ι → Bool) (hr : r i = b ∧ r j = b) :
    localExchangeAmplitude θ ψ r =
      localExchangeAmplitude θ (fun s ↦ if s i = s j then ψ s else 0) r := by
  unfold localExchangeAmplitude
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s i = s j
  · simp [hs]
  by_cases hψ : ψ s = 0
  · simp [hψ]
  rcases mul_eq_zero.mp (hMixed s hs hψ) with h | h
  · have hzero : localExchangeTensor θ r s = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hr.1, h])
    simp [hzero]
  · have hzero : localExchangeTensor θ r s = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hr.2, h])
    simp [hzero]

private theorem localExchange_pairKernel_diag (θ : ι → ℝ) {i j : ι} (hij : i ≠ j)
    (b : Bool) (s : ι → Bool) :
    (∏ k, if k = i ∨ k = j then
      (localExchangeCoefficient (θ k) b (s k) * localExchangeCoefficient (θ k) b (s k) : ℂ)
      else if s k = s k then 1 else 0) =
      (((localExchangeCoefficient (θ i) b (s i) * localExchangeCoefficient (θ j) b (s j)) ^ 2 : ℝ) : ℂ) := by
  let f (k : ι) : ℂ := if k = i ∨ k = j then
    (localExchangeCoefficient (θ k) b (s k) * localExchangeCoefficient (θ k) b (s k) : ℂ)
    else if s k = s k then 1 else 0
  change ∏ k, f k = _
  rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset ι)) (f := f)]
  · simp [f, hij, Finset.prod_insert]
    ring
  · intro k _ hk
    have h : ¬(k = i ∨ k = j) := by simpa using hk
    simp [f, h]

/-- A screened pair's marginal has a diagonal expression in the input
species at fixed physical number. The hypothesis tests precisely whether a
mixed input pair can enter the chosen output. -/
theorem localExchangePairMass_rotate (θ : ι → ℝ) {i j : ι} (hij : i ≠ j) (b : Bool)
    (ψ : (ι → Bool) → ℂ) (n : ℕ)
    (hNumber : ∀ s, ψ s ≠ 0 → localExchangePhysicalCount s = n)
    (hMixed : ∀ s, s i ≠ s j → ψ s ≠ 0 →
      localExchangeCoefficient (θ i) b (s i) * localExchangeCoefficient (θ j) b (s j) = 0) :
    localExchangePairMass i j b (localExchangeAmplitude θ ψ) =
      ∑ s, if s i = s j then
        (localExchangeCoefficient (θ i) b (s i) * localExchangeCoefficient (θ j) b (s j)) ^ 2 *
          ‖ψ s‖ ^ 2 else 0 := by
  let χ (s : ι → Bool) := if s i = s j then ψ s else 0
  have hχ (s : ι → Bool) (hs : χ s ≠ 0) : s i = s j ∧ localExchangePhysicalCount s = n := by
    by_cases he : s i = s j
    · exact ⟨he, hNumber s (by simpa [χ, he] using hs)⟩
    · simp [χ, he] at hs
  let K (s t : ι → Bool) : ℂ := ∏ k, if k = i ∨ k = j then
    (localExchangeCoefficient (θ k) b (s k) * localExchangeCoefficient (θ k) b (t k) : ℂ)
    else if s k = t k then 1 else 0
  have hOff {s t : ι → Bool} (hne : t ≠ s) : K s t * (χ s * star (χ t)) = 0 := by
    by_cases hs : χ s = 0
    · simp [hs]
    by_cases ht : χ t = 0
    · simp [ht]
    have hDiff : ∃ k, k ≠ i ∧ k ≠ j ∧ s k ≠ t k := by
      by_contra h
      push Not at h
      exact hne ((eq_of_same_pair_of_physicalCount hij (hχ s hs).1 (hχ t ht).1
        ((hχ s hs).2.trans (hχ t ht).2.symm) h).symm)
    obtain ⟨k, hki, hkj, hst⟩ := hDiff
    have hzero : K s t = 0 := by
      unfold K
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hki, hkj, hst])
    simp [hzero]
  have hStar (r s : ι → Bool) : star (localExchangeTensor θ r s) = localExchangeTensor θ r s := by
    simp [localExchangeTensor]
  have hNorm (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj z
  apply Complex.ofReal_injective
  calc
    _ = ∑ r : ι → Bool, ∑ s : ι → Bool, ∑ t : ι → Bool,
        (if r i = b ∧ r j = b then localExchangeTensor θ r s * localExchangeTensor θ r t else 0) *
          (χ s * star (χ t)) := by
      unfold localExchangePairMass
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r i = b ∧ r j = b
      · rw [ite_eq_left hr, localExchangeAmplitude_pair_eq_of_mixed_screening θ i j b ψ hMixed r hr,
          ← hNorm]
        simp only [ite_eq_left hr, localExchangeAmplitude, star_sum, star_mul, hStar]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        dsimp only [χ]
        ring
      · simp [hr]
    _ = ∑ s : ι → Bool, ∑ t : ι → Bool, K s t * (χ s * star (χ t)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, localExchange_pairKernel, K]
    _ = ∑ s : ι → Bool, K s s * (χ s * star (χ s)) := by
      apply Finset.sum_congr rfl
      intro s _
      exact Finset.sum_eq_single s (fun t _ ht ↦ hOff ht) (by simp)
    _ = _ := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [show K s s = _ from localExchange_pairKernel_diag θ hij b s, hNorm]
      by_cases hs : s i = s j <;> simp [hs, χ, Complex.ofReal_mul]

/-- The sum of the two probabilities that an input pair stays together. -/
theorem sum_localExchange_sameOutput_probability_le (a d : ℝ) (s t : Bool) :
    (∑ b : Bool, (localExchangeCoefficient a b s * localExchangeCoefficient d b t) ^ 2) ≤ 1 := by
  have hOne (x : ℝ) (s : Bool) : (∑ b : Bool, localExchangeCoefficient x b s ^ 2) = 1 := by
    simpa [pow_two] using localExchangeCoefficient_orthogonal x s s
  have hSq (b : Bool) : localExchangeCoefficient d b t ^ 2 ≤ 1 := by
    rw [← hOne d t]
    exact Finset.single_le_sum (f := fun x : Bool ↦ localExchangeCoefficient d x t ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)
  calc
    _ ≤ ∑ b : Bool, localExchangeCoefficient a b s ^ 2 := by
      apply Finset.sum_le_sum
      intro b _
      rw [mul_pow]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hSq b) (sq_nonneg _)
    _ = 1 := hOne a s

private theorem localExchangePairMass_weighted (i j : ι) (ψ : (ι → Bool) → ℂ)
    (v : Bool → ℝ) :
    (∑ b, v b * localExchangePairMass i j b ψ) =
      ∑ s, if s i = s j then v (s i) * ‖ψ s‖ ^ 2 else 0 := by
  simp only [localExchangePairMass, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s i = s j
  · rw [ite_eq_left h, Finset.sum_eq_single (s i)]
    · simp [h]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro b _
    have hn : ¬ (s i = b ∧ s j = b) := fun hb ↦ h (hb.1.trans hb.2.symm)
    simp [hn]

variable [LinearOrder ι]

/-- Pair energy obtained from the two reduced species. The labels `i < j`
count each unordered pair once. The other output assignments are summed in
`localExchangePairMass`. -/
def localExchangeInteractionEnergy (v : Bool → ι → ι → ℝ) (ψ : (ι → Bool) → ℂ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
    ∑ b, v b i j * localExchangePairMass i j b ψ

/-- Taking the two diagonal species marginals gives the expectation of
the two interactions on the joint wave. -/
theorem localExchangeInteractionEnergy_eq_sum_assignments (v : Bool → ι → ι → ℝ)
    (ψ : (ι → Bool) → ℂ) :
    localExchangeInteractionEnergy v ψ =
      ∑ s, (∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        if s i = s j then v (s i) i j else 0) * ‖ψ s‖ ^ 2 := by
  unfold localExchangeInteractionEnergy
  simp_rw [localExchangePairMass_weighted]
  calc
    _ = ∑ i, ∑ s : ι → Bool, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        if s i = s j then v (s i) i j * ‖ψ s‖ ^ 2 else 0 := by
      exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
    _ = ∑ s : ι → Bool, ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        if s i = s j then v (s i) i j * ‖ψ s‖ ^ 2 else 0 := Finset.sum_comm
    _ = _ := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hs : s i = s j <;> simp [hs]

/-- The rotation energy, expressed in the diagonal input species weights.
A zero output potential imposes no screening requirement for that output. -/
theorem localExchangeInteractionEnergy_rotate (θ : ι → ℝ) (ψ : (ι → Bool) → ℂ)
    (v : Bool → ι → ι → ℝ) (n : ℕ)
    (hNumber : ∀ s, ψ s ≠ 0 → localExchangePhysicalCount s = n)
    (hMixed : ∀ i j, i < j → ∀ b, v b i j ≠ 0 → ∀ s, s i ≠ s j → ψ s ≠ 0 →
      localExchangeCoefficient (θ i) b (s i) * localExchangeCoefficient (θ j) b (s j) = 0) :
    localExchangeInteractionEnergy v (localExchangeAmplitude θ ψ) =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), ∑ s,
        if s i = s j then
          (∑ b, v b i j * (localExchangeCoefficient (θ i) b (s i) *
            localExchangeCoefficient (θ j) b (s j)) ^ 2) * ‖ψ s‖ ^ 2 else 0 := by
  unfold localExchangeInteractionEnergy
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j hj
  have hij := (Finset.mem_filter.mp hj).2
  have hPair (b : Bool) : v b i j * localExchangePairMass i j b (localExchangeAmplitude θ ψ) =
      v b i j * ∑ s, if s i = s j then
        (localExchangeCoefficient (θ i) b (s i) * localExchangeCoefficient (θ j) b (s j)) ^ 2 *
          ‖ψ s‖ ^ 2 else 0 := by
    by_cases hv : v b i j = 0
    · simp [hv]
    · rw [localExchangePairMass_rotate θ hij.ne b ψ n hNumber (hMixed i j hij b hv)]
  simp only [hPair, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s i = s j
  · simp only [ite_eq_left hs, Finset.sum_mul, mul_assoc]
  · simp [hs]

/-- An unordered pair budget suffices for the total energy of both reduced
outputs. It only needs to hold on same-species input pairs with nonzero
amplitude. -/
theorem localExchangeInteractionEnergy_rotate_le (θ : ι → ℝ) (ψ : (ι → Bool) → ℂ)
    (vin vout : Bool → ι → ι → ℝ) (n : ℕ)
    (hNumber : ∀ s, ψ s ≠ 0 → localExchangePhysicalCount s = n)
    (hMixed : ∀ i j, i < j → ∀ b, vout b i j ≠ 0 → ∀ s, s i ≠ s j → ψ s ≠ 0 →
      localExchangeCoefficient (θ i) b (s i) * localExchangeCoefficient (θ j) b (s j) = 0)
    (hBudget : ∀ i j, i < j → ∀ s, s i = s j → ψ s ≠ 0 →
      (∑ b, vout b i j * (localExchangeCoefficient (θ i) b (s i) *
        localExchangeCoefficient (θ j) b (s j)) ^ 2) ≤ vin (s i) i j) :
    localExchangeInteractionEnergy vout (localExchangeAmplitude θ ψ) ≤
      localExchangeInteractionEnergy vin ψ := by
  rw [localExchangeInteractionEnergy_rotate θ ψ vout n hNumber hMixed]
  unfold localExchangeInteractionEnergy
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j hj
  rw [localExchangePairMass_weighted]
  apply Finset.sum_le_sum
  intro s _
  by_cases he : s i = s j
  · by_cases hψ : ψ s = 0
    · simp [hψ]
    · simp only [ite_eq_left he]
      exact mul_le_mul_of_nonneg_right (hBudget i j (Finset.mem_filter.mp hj).2 s he hψ) (sq_nonneg _)
  · simp [he]

/-- With the same nonnegative potential on both inputs and both outputs,
the total pair energy can only decrease. -/
theorem localExchangeInteractionEnergy_rotate_le_same (θ : ι → ℝ) (ψ : (ι → Bool) → ℂ)
    (v : ι → ι → ℝ) (n : ℕ) (hv : ∀ i j, 0 ≤ v i j)
    (hNumber : ∀ s, ψ s ≠ 0 → localExchangePhysicalCount s = n)
    (hMixed : ∀ i j, i < j → ∀ b, v i j ≠ 0 → ∀ s, s i ≠ s j → ψ s ≠ 0 →
      localExchangeCoefficient (θ i) b (s i) * localExchangeCoefficient (θ j) b (s j) = 0) :
    localExchangeInteractionEnergy (fun _ ↦ v) (localExchangeAmplitude θ ψ) ≤
      localExchangeInteractionEnergy (fun _ ↦ v) ψ := by
  apply localExchangeInteractionEnergy_rotate_le θ ψ _ _ n hNumber hMixed
  intro i j _ s _ _
  rw [← Finset.mul_sum]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (sum_localExchange_sameOutput_probability_le (θ i) (θ j) (s i) (s j)) (hv i j)

/-- The physical interaction, with an ideal auxiliary output. -/
def localExchangePhysicalInteractionEnergy (v : ι → ι → ℝ) (ψ : (ι → Bool) → ℂ) : ℝ :=
  localExchangeInteractionEnergy (fun b i j ↦ if b = false then v i j else 0) ψ

/-- When the retained auxiliary pairs contribute no physical interaction,
physical input pairs on a full-exchange plateau save their entire energy. -/
theorem localExchangePhysicalInteraction_rotate_add_saved_le (θ : ι → ℝ)
    (ψ : (ι → Bool) → ℂ) (v : ι → ι → ℝ) (n : ℕ) (hv : ∀ i j, 0 ≤ v i j)
    (saved : ι → ι → Prop) [DecidableRel saved]
    (hPlateau : ∀ i j, saved i j → θ i = Real.pi / 2 ∧ θ j = Real.pi / 2)
    (hNumber : ∀ s, ψ s ≠ 0 → localExchangePhysicalCount s = n)
    (hMixed : ∀ i j, i < j → v i j ≠ 0 → ∀ s, s i ≠ s j → ψ s ≠ 0 →
      localExchangeCoefficient (θ i) false (s i) * localExchangeCoefficient (θ j) false (s j) = 0)
    (hAux : ∀ i j, i < j → v i j ≠ 0 → ∀ s, s i = true → s j = true → ψ s ≠ 0 →
      localExchangeCoefficient (θ i) false true * localExchangeCoefficient (θ j) false true = 0) :
    localExchangePhysicalInteractionEnergy v (localExchangeAmplitude θ ψ) +
        localExchangePhysicalInteractionEnergy (fun i j ↦ if saved i j then v i j else 0) ψ ≤
      localExchangePhysicalInteractionEnergy v ψ := by
  let vrest (i j : ι) := if saved i j then 0 else v i j
  let vsaved (i j : ι) := if saved i j then v i j else 0
  have hOut : localExchangePhysicalInteractionEnergy v (localExchangeAmplitude θ ψ) ≤
      localExchangePhysicalInteractionEnergy vrest ψ := by
    unfold localExchangePhysicalInteractionEnergy
    apply localExchangeInteractionEnergy_rotate_le θ ψ _ _ n hNumber
    · intro i j hij b hb s hs hψ
      cases b
      · exact hMixed i j hij (by simpa using hb) s hs hψ
      · simp at hb
    · intro i j hij s hs hψ
      simp only [Fintype.sum_bool, Bool.true_eq_false, ite_false, ite_true, zero_mul, zero_add]
      by_cases hV : v i j = 0
      · simp [vrest, hV]
      cases hsi : s i
      · by_cases h : saved i j
        · simp [vrest, h, hsi, ← hs, (hPlateau i j h).1, localExchangeCoefficient, Real.cos_pi_div_two]
        · have hProb : (localExchangeCoefficient (θ i) false (s i) *
              localExchangeCoefficient (θ j) false (s j)) ^ 2 ≤ 1 := by
            refine le_trans (Finset.single_le_sum (f := fun b : Bool ↦
              (localExchangeCoefficient (θ i) b (s i) * localExchangeCoefficient (θ j) b (s j)) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ false)) ?_
            exact sum_localExchange_sameOutput_probability_le (θ i) (θ j) (s i) (s j)
          simpa [vrest, h, hsi] using mul_le_mul_of_nonneg_left hProb (hv i j)
      · have hz := hAux i j hij hV s hsi (hs.symm.trans hsi) hψ
        simp [hsi, ← hs, hz]
  have hSplit : localExchangePhysicalInteractionEnergy vrest ψ +
      localExchangePhysicalInteractionEnergy vsaved ψ = localExchangePhysicalInteractionEnergy v ψ := by
    unfold localExchangePhysicalInteractionEnergy localExchangeInteractionEnergy
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    cases b <;> by_cases h : saved i j <;> simp [vrest, vsaved, h]
  exact (add_le_add hOut (le_refl (localExchangePhysicalInteractionEnergy vsaved ψ))).trans_eq hSplit

end
end BoseEinstein
