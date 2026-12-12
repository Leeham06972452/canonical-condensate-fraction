import BoseEinstein.LocalCellSelection
import BoseEinstein.LocalGridOverlap
import BoseEinstein.LocalTorusPositionChart
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Local particle-number tails from multiple occupation
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical Topology

noncomputable section

/-- The number of particle labels in a region. -/
def localNumber {X ι : Type*} [Fintype ι] (Q : Set X) (z : ι → X) : ℕ :=
  (localCellLabels Q z).card

/-- The contribution of an occupation count to its upper tail. -/
def numberTail (M N : ℕ) : ℝ := if M < N then (N : ℝ) else 0

theorem localNumber_eq_sum {X ι C : Type*} [Fintype ι] [Fintype C]
    (Q : C → Set X) (hQ : Pairwise (fun c d ↦ Disjoint (Q c) (Q d))) (z : ι → X) :
    localNumber (⋃ c, Q c) z = ∑ c, localNumber (Q c) z := by
  classical
  have hLabels : localCellLabels (⋃ c, Q c) z =
      Finset.univ.biUnion (fun c ↦ localCellLabels (Q c) z) := by
    ext i
    simp
  unfold localNumber
  rw [hLabels, Finset.card_biUnion]
  intro c _ d _ hcd
  exact pairwise_disjoint_localCellLabels Q hQ z hcd

/-- Each cell contributes at most one particle outside the multiple count. -/
theorem localNumber_le_card_add_sum_multiple {X ι C : Type*} [Fintype ι] [Fintype C]
    (Q : C → Set X) (hQ : Pairwise (fun c d ↦ Disjoint (Q c) (Q d))) (z : ι → X) :
    localNumber (⋃ c, Q c) z ≤ Fintype.card C + ∑ c, localMultipleCount (Q c) z := by
  have hCard : (∑ _ : C, (1 : ℕ)) = Fintype.card C := by simp
  rw [localNumber_eq_sum Q hQ, ← hCard, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  unfold localNumber localMultipleCount
  split <;> omega

/-- Above twice the number of subcells, at least half the particles are in multiply occupied cells. -/
theorem numberTail_localNumber_le_two_mul_sum_multiple {X ι C : Type*} [Fintype ι] [Fintype C]
    (Q : C → Set X) (hQ : Pairwise (fun c d ↦ Disjoint (Q c) (Q d))) (z : ι → X)
    {M : ℕ} (hM : 2 * Fintype.card C ≤ M) :
    numberTail M (localNumber (⋃ c, Q c) z) ≤ 2 * ∑ c, (localMultipleCount (Q c) z : ℝ) := by
  unfold numberTail
  split
  · have hCount := localNumber_le_card_add_sum_multiple Q hQ z
    exact_mod_cast (show localNumber (⋃ c, Q c) z ≤ 2 * ∑ c, localMultipleCount (Q c) z by omega)
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun c _ ↦ Nat.cast_nonneg _))

theorem localNumber_le_card {X ι : Type*} [Fintype ι] (Q : Set X) (z : ι → X) :
    localNumber Q z ≤ Fintype.card ι :=
  Finset.card_le_univ _

theorem localMultipleCount_le_localNumber {X ι : Type*} [Fintype ι] (Q : Set X) (z : ι → X) :
    localMultipleCount Q z ≤ localNumber Q z := by
  unfold localMultipleCount localNumber
  split <;> omega

theorem measurable_localNumber {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {Q : Set X} (hQ : MeasurableSet Q) : Measurable (localNumber Q : (ι → X) → ℕ) := by
  classical
  have hEq : (localNumber Q : (ι → X) → ℕ) = fun z ↦ ∑ i, if z i ∈ Q then 1 else 0 := by
    funext z
    simp [localNumber, localCellLabels]
  rw [hEq]
  exact Finset.measurable_fun_sum _ (fun i _ ↦
    Measurable.ite ((measurable_pi_apply i) hQ) measurable_const measurable_const)

theorem measurable_localMultipleCount {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {Q : Set X} (hQ : MeasurableSet Q) : Measurable (localMultipleCount Q : (ι → X) → ℕ) := by
  exact (measurable_of_countable (fun n : ℕ ↦ if 2 ≤ n then n else 0)).comp (measurable_localNumber hQ)

theorem measurable_numberTail (M : ℕ) : Measurable (numberTail M) := measurable_of_countable _

theorem numberTail_nonneg (M N : ℕ) : 0 ≤ numberTail M N := by
  unfold numberTail
  split
  · exact Nat.cast_nonneg _
  · rfl

theorem numberTail_le_coe (M N : ℕ) : numberTail M N ≤ (N : ℝ) := by
  unfold numberTail
  split
  · rfl
  · exact Nat.cast_nonneg _

theorem numberTail_antitone (N : ℕ) : Antitone (fun M ↦ numberTail M N) := by
  intro M M' hMM'
  by_cases h : M' < N
  · simp only [numberTail, ite_eq_left h, ite_eq_left (hMM'.trans_lt h), le_refl]
  · simp only [numberTail, ite_eq_right h]
    exact numberTail_nonneg M N

private theorem integrable_mul_of_nonneg_le_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f w : Ω → ℝ} (hf : Measurable f) (hw : Integrable w μ) {C : ℝ}
    (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ C) :
    Integrable (fun x ↦ f x * w x) μ := by
  apply (hw.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hw.aestronglyMeasurable)
  filter_upwards with x
  change ‖f x * w x‖ ≤ C * ‖w x‖
  rw [norm_mul, Real.norm_of_nonneg (h₀ x)]
  exact mul_le_mul_of_nonneg_right (h₁ x) (norm_nonneg _)

/-- The multiple count remains integrable after weighting by any integrable density. -/
theorem integrable_localMultipleCount_mul {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure (ι → X)} {Q : Set X} (hQ : MeasurableSet Q) {w : (ι → X) → ℝ}
    (hw : Integrable w μ) : Integrable (fun z ↦ (localMultipleCount Q z : ℝ) * w z) μ := by
  apply integrable_mul_of_nonneg_le_const ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
    (measurable_localMultipleCount hQ)) hw (C := Fintype.card ι) (fun z ↦
      show 0 ≤ (localMultipleCount Q z : ℝ) from Nat.cast_nonneg _)
  intro z
  change (localMultipleCount Q z : ℝ) ≤ _
  exact_mod_cast (localMultipleCount_le_localNumber Q z).trans (localNumber_le_card Q z)

theorem integrable_numberTail_localNumber_mul {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure (ι → X)} {Q : Set X} (hQ : MeasurableSet Q) {w : (ι → X) → ℝ}
    (hw : Integrable w μ) (M : ℕ) : Integrable (fun z ↦ numberTail M (localNumber Q z) * w z) μ := by
  apply integrable_mul_of_nonneg_le_const ((measurable_numberTail M).comp (measurable_localNumber hQ))
    hw (C := Fintype.card ι) (fun _ ↦ numberTail_nonneg _ _)
  intro z
  exact (numberTail_le_coe _ _).trans (by exact_mod_cast localNumber_le_card Q z)

/-- The tail expectation on a local region is bounded by the subcell multiple counts. -/
theorem integral_numberTail_localNumber_le_two_mul_sum_multiple {X ι C : Type*}
    [MeasurableSpace X] [Fintype ι] [Fintype C] {μ : Measure (ι → X)}
    (Q : C → Set X) (hQ : ∀ c, MeasurableSet (Q c))
    (hDisj : Pairwise (fun c d ↦ Disjoint (Q c) (Q d))) {w : (ι → X) → ℝ}
    (hw : Integrable w μ) (hw₀ : 0 ≤ᵐ[μ] w) {M : ℕ} (hM : 2 * Fintype.card C ≤ M) :
    (∫ z, numberTail M (localNumber (⋃ c, Q c) z) * w z ∂μ) ≤
      2 * ∑ c, ∫ z, (localMultipleCount (Q c) z : ℝ) * w z ∂μ := by
  have hInt (c) := integrable_localMultipleCount_mul (hQ c) hw
  rw [← integral_finsetSum Finset.univ (fun c _ ↦ hInt c), ← integral_const_mul]
  apply integral_mono_ae (integrable_numberTail_localNumber_mul (MeasurableSet.iUnion hQ) hw M)
    ((integrable_finsetSum Finset.univ (fun c _ ↦ hInt c)).const_mul 2)
  filter_upwards [hw₀] with z hz
  rw [← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (numberTail_localNumber_le_two_mul_sum_multiple Q hDisj z hM) hz

/-- Applying a position equivalence to all the labels preserves the multiple count in the image cell. -/
theorem localMultipleCount_image_equiv {X Y ι : Type*} [Fintype ι]
    (e : X ≃ Y) (Q : Set X) (z : ι → X) :
    localMultipleCount (e '' Q) (fun i ↦ e (z i)) = localMultipleCount Q z := by
  have hLabels : localCellLabels (e '' Q) (fun i ↦ e (z i)) = localCellLabels Q z := by
    ext i
    simp only [mem_localCellLabels, Set.mem_image]
    exact ⟨fun ⟨x, hx, he⟩ ↦ e.injective he ▸ hx, fun hi ↦ ⟨z i, hi, rfl⟩⟩
  simp only [localMultipleCount, hLabels]

/-- Apply the same measurable equivalence to every position coordinate. -/
def localNumberConfigurationEquiv {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) : (ι → X) ≃ᵐ (ι → Y) where
  toEquiv := Equiv.piCongrRight (fun _ ↦ e.toEquiv)
  measurable_toFun := Measurable.of_eval (fun i ↦ e.measurable.comp (measurable_pi_apply i))
  measurable_invFun := Measurable.of_eval (fun i ↦ e.symm.measurable.comp (measurable_pi_apply i))

/-- A weighted configuration law invariant under a coordinatewise translation gives equal
multiple-count expectations in the original and translated cells. -/
theorem integral_localMultipleCount_mul_image_eq {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure (ι → X)} (e : X ≃ᵐ X) (Q : Set X) (w : (ι → X) → ℝ)
    (he : MeasurePreserving (localNumberConfigurationEquiv (ι := ι) e) μ μ)
    (hw : ∀ᵐ z ∂μ, w (localNumberConfigurationEquiv e z) = w z) :
    (∫ z, (localMultipleCount (e '' Q) z : ℝ) * w z ∂μ) =
      ∫ z, (localMultipleCount Q z : ℝ) * w z ∂μ := by
  rw [← he.integral_comp (localNumberConfigurationEquiv (ι := ι) e).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [hw] with z hz
  rw [hz]
  change (localMultipleCount (e.toEquiv '' Q) (fun i ↦ e.toEquiv (z i)) : ℝ) * w z = _
  rw [localMultipleCount_image_equiv]

/-- If the local subcells are translates of the global cells, their total multiple count is the
corresponding fraction of the global sum. The equality of expectations is supplied by the
coordinatewise invariance of the configuration law. -/
theorem integral_numberTail_localNumber_le_global_multiple {X ι C D : Type*}
    [MeasurableSpace X] [Fintype ι] [Fintype C] [Fintype D] [Nonempty D]
    {μ : Measure (ι → X)} (Q : C → Set X) (R : D → Set X) (hQ : ∀ c, MeasurableSet (Q c))
    (hDisj : Pairwise (fun c d ↦ Disjoint (Q c) (Q d))) {w : (ι → X) → ℝ}
    (hw : Integrable w μ) (hw₀ : 0 ≤ᵐ[μ] w)
    (hEq : ∀ c d, (∫ z, (localMultipleCount (Q c) z : ℝ) * w z ∂μ) =
      ∫ z, (localMultipleCount (R d) z : ℝ) * w z ∂μ)
    {M : ℕ} (hM : 2 * Fintype.card C ≤ M) :
    (∫ z, numberTail M (localNumber (⋃ c, Q c) z) * w z ∂μ) ≤
      (2 * (Fintype.card C : ℝ) / Fintype.card D) *
        ∑ d, ∫ z, (localMultipleCount (R d) z : ℝ) * w z ∂μ := by
  let A (c : C) := ∫ z, (localMultipleCount (Q c) z : ℝ) * w z ∂μ
  let B := ∑ d, ∫ z, (localMultipleCount (R d) z : ℝ) * w z ∂μ
  have hA (c : C) : A c = B / Fintype.card D := by
    apply (eq_div_iff (by exact_mod_cast Fintype.card_ne_zero)).2
    change A c * _ = ∑ d, ∫ z, (localMultipleCount (R d) z : ℝ) * w z ∂μ
    simp_rw [← hEq c]
    change A c * _ = ∑ _ : D, A c
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  refine (integral_numberTail_localNumber_le_two_mul_sum_multiple Q hQ hDisj hw hw₀ hM).trans_eq ?_
  change 2 * ∑ c, A c = (2 * (Fintype.card C : ℝ) / Fintype.card D) * B
  simp only [hA, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem tendsto_integral_numberTail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℕ} (hN : Measurable N) (hInt : Integrable (fun z ↦ (N z : ℝ)) μ) :
    Tendsto (fun M : ℕ ↦ ∫ z, numberTail M (N z) ∂μ) atTop (𝓝 0) := by
  have hMeas (M : ℕ) : AEStronglyMeasurable (fun z ↦ numberTail M (N z)) μ :=
    ((measurable_numberTail M).comp hN).aestronglyMeasurable
  have hBound (M : ℕ) (z : Ω) : ‖numberTail M (N z)‖ ≤ (N z : ℝ) := by
    rw [Real.norm_of_nonneg (numberTail_nonneg _ _)]
    exact numberTail_le_coe _ _
  have hLim (z : Ω) : Tendsto (fun M ↦ numberTail M (N z)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (N z)] with M hM
    simp [numberTail, not_lt_of_ge hM]
  simpa only [integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence (fun z ↦ (N z : ℝ))
      (Eventually.of_forall hMeas) (Eventually.of_forall (fun M ↦ Eventually.of_forall (hBound M)))
      hInt (Eventually.of_forall hLim))

private theorem integral_numberTail_antitone {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℕ} (hN : Measurable N) (hInt : Integrable (fun z ↦ (N z : ℝ)) μ) :
    Antitone (fun M ↦ ∫ z, numberTail M (N z) ∂μ) := by
  have hTail (M : ℕ) : Integrable (fun z ↦ numberTail M (N z)) μ :=
    hInt.mono' ((measurable_numberTail M).comp hN).aestronglyMeasurable
      (Eventually.of_forall (fun z ↦ by
        rw [Real.norm_of_nonneg (numberTail_nonneg _ _)]
        exact numberTail_le_coe _ _))
  intro M M' hMM'
  exact integral_mono (hTail M') (hTail M) (fun z ↦ numberTail_antitone (N z) hMM')

/-- If arbitrarily small tail expectations hold eventually along the sequence, then its counts
are uniformly integrable. Individual integrability controls the finitely many excluded terms. -/
theorem exists_uniform_integral_numberTail_lt {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) (N : (n : ℕ) → Ω n → ℕ)
    (hN : ∀ n, Measurable (N n)) (hInt : ∀ n, Integrable (fun z ↦ (N n z : ℝ)) (μ n))
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ᶠ n in atTop, (∫ z, numberTail M (N n z) ∂μ n) < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n, (∫ z, numberTail M (N n z) ∂μ n) < ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := hTail ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.1 hM
  have hIndividual (n : ℕ) : ∃ M : ℕ, (∫ z, numberTail M (N n z) ∂μ n) < ε :=
    ((tendsto_integral_numberTail (hN n) (hInt n)).eventually_lt_const hε).exists
  choose cutoff hCutoff using hIndividual
  refine ⟨max M (∑ n ∈ Finset.range K, cutoff n), fun n ↦ ?_⟩
  by_cases hn : K ≤ n
  · exact (integral_numberTail_antitone (hN n) (hInt n) (le_max_left _ _)).trans_lt (hK n hn)
  · have hCut : cutoff n ≤ max M (∑ j ∈ Finset.range K, cutoff j) :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_of_not_ge hn))).trans
        (le_max_right _ _)
    exact (integral_numberTail_antitone (hN n) (hInt n) hCut).trans_lt (hCutoff n)

/-- The mesh can be refined after taking the large-system bound at each fixed mesh size. -/
theorem exists_uniform_integral_numberTail_lt_of_mesh {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : (n : ℕ) → Measure (Ω n)) (N : (n : ℕ) → Ω n → ℕ)
    (hN : ∀ n, Measurable (N n)) (hInt : ∀ n, Integrable (fun z ↦ (N n z : ℝ)) (μ n))
    (cutoff : ℕ → ℕ) (bound : ℕ → ℝ) (hBound : Tendsto bound atTop (𝓝 0))
    (hMesh : ∀ m, ∀ᶠ n in atTop, (∫ z, numberTail (cutoff m) (N n z) ∂μ n) ≤ bound m) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n, (∫ z, numberTail M (N n z) ∂μ n) < ε := by
  apply exists_uniform_integral_numberTail_lt μ N hN hInt
  intro ε hε
  obtain ⟨m, hm⟩ := (hBound.eventually_lt_const hε).exists
  exact ⟨cutoff m, (hMesh m).mono (fun _ hn ↦ hn.trans_lt hm)⟩

/-- Embed the finite cubical grid into the lattice indexing the energy estimate. -/
def localSubdivisionIndex (m : ℕ) : (Fin 3 → Fin m) ↪ (Fin 3 → ℤ) where
  toFun k j := (k j : ℕ)
  inj' := by
    intro k k' h
    funext j
    apply Fin.ext
    have hj := congrFun h j
    change ((k j : ℕ) : ℤ) = ((k' j : ℕ) : ℤ) at hj
    exact_mod_cast hj

@[simp] theorem localSubdivisionIndex_apply (m : ℕ) (k : Fin 3 → Fin m) (j : Fin 3) :
    localSubdivisionIndex m k j = (k j : ℕ) := rfl

theorem iUnion_localHalfOpenCube_subdivision (base : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) (m : ℕ) :
    (⋃ k : Fin 3 → Fin m, localHalfOpenCube (localGridOrigin base l (localSubdivisionIndex m k)) l) =
      localHalfOpenCube base (l * m) := by
  ext x
  constructor
  · intro hx j hj
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
    have hk' : base j + l * (k j : ℕ) ≤ x j ∧ x j < base j + l * (k j : ℕ) + l := by
      simpa [localGridOrigin] using hk j hj
    have hK₀ : 0 ≤ ((k j : ℕ) : ℝ) := Nat.cast_nonneg _
    have hK₁ : ((k j : ℕ) : ℝ) + 1 ≤ m := by
      exact_mod_cast (show (k j : ℕ) + 1 ≤ m from (k j).isLt)
    have hMul := mul_le_mul_of_nonneg_left hK₁ hl.le
    exact ⟨by nlinarith only [hk'.1, mul_nonneg hl.le hK₀], by nlinarith only [hk'.2, hMul]⟩
  · intro hx
    let t (j : Fin 3) := (x j - base j) / l
    have hT (j : Fin 3) : 0 ≤ t j ∧ t j < m := by
      have hj := hx j (mem_univ j)
      refine ⟨div_nonneg (sub_nonneg.mpr hj.1) hl.le, (div_lt_iff₀ hl).2 ?_⟩
      linarith only [hj.2, mul_comm l (m : ℝ)]
    let k (j : Fin 3) : Fin m := ⟨⌊t j⌋₊, (Nat.floor_lt (hT j).1).2 (hT j).2⟩
    refine Set.mem_iUnion.2 ⟨k, fun j _ ↦ ?_⟩
    have hLower : ((k j : ℕ) : ℝ) ≤ t j := Nat.floor_le (hT j).1
    have hUpper : t j < ((k j : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hId : t j * l = x j - base j := div_mul_cancel₀ _ hl.ne'
    have hL := mul_le_mul_of_nonneg_right hLower hl.le
    have hU := mul_lt_mul_of_pos_right hUpper hl
    have hCell : base j + l * (k j : ℕ) ≤ x j ∧ x j < base j + l * (k j : ℕ) + l :=
      ⟨by nlinarith only [hId, hL], by nlinarith only [hId, hU]⟩
    simpa [localGridOrigin] using hCell

theorem pairwise_disjoint_localHalfOpenCube_subdivision (base : Fin 3 → ℝ) {l : ℝ}
    (hl : 0 < l) (m : ℕ) : Pairwise (fun k k' : Fin 3 → Fin m ↦
      Disjoint (localHalfOpenCube (localGridOrigin base l (localSubdivisionIndex m k)) l)
        (localHalfOpenCube (localGridOrigin base l (localSubdivisionIndex m k')) l)) :=
  fun _ _ h ↦ pairwise_disjoint_localGridCells base hl ((localSubdivisionIndex m).injective.ne h)

/-- Translating a cell within the fundamental cube agrees with translating its torus preimage. -/
theorem image_add_right_localTorusCell (L : SideLength) (a b : Fin 3 → ℝ) (l : ℝ)
    (ha : localHalfOpenCube a l ⊆ localHalfOpenCube 0 L.val)
    (hb : localHalfOpenCube b l ⊆ localHalfOpenCube 0 L.val) :
    (fun x : Torus L ↦ x + localTorusPositionProject L (b - a)) ''
        (localTorusPositionLift L ⁻¹' localHalfOpenCube a l) =
      localTorusPositionLift L ⁻¹' localHalfOpenCube b l := by
  have hShift (p q x : Fin 3 → ℝ) (hx : x ∈ localHalfOpenCube p l) :
      x + (q - p) ∈ localHalfOpenCube q l := by
    intro j hj
    have h := hx j hj
    change q j ≤ x j + (q j - p j) ∧ x j + (q j - p j) < q j + l
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hMem := hShift a b (localTorusPositionLift L x) hx
    have hProj : localTorusPositionProject L (localTorusPositionLift L x + (b - a)) =
        x + localTorusPositionProject L (b - a) := by
      rw [localTorusPositionProject_add, localTorusPositionProject_lift]
    change localTorusPositionLift L (x + localTorusPositionProject L (b - a)) ∈ localHalfOpenCube b l
    rwa [← hProj, localTorusPositionLift_project_of_mem L _ (hb hMem)]
  · intro hy
    have hMem := hShift b a (localTorusPositionLift L y) hy
    refine ⟨localTorusPositionProject L (localTorusPositionLift L y + (a - b)), ?_, ?_⟩
    · change localTorusPositionLift L (localTorusPositionProject L (localTorusPositionLift L y + (a - b))) ∈
        localHalfOpenCube a l
      rwa [localTorusPositionLift_project_of_mem L _ (ha hMem)]
    · change localTorusPositionProject L (localTorusPositionLift L y + (a - b)) +
        localTorusPositionProject L (b - a) = y
      rw [← localTorusPositionProject_add, add_assoc, show a - b + (b - a) = 0 by abel,
        add_zero, localTorusPositionProject_lift]

/-- Translation invariance identifies the expectations of any two equal-side torus cells
whose Cartesian charts fit in the fundamental cube. -/
theorem integral_localMultipleCount_mul_torusCell_eq {ι : Type*} [Fintype ι]
    (L : SideLength) (a b : Fin 3 → ℝ) (l : ℝ)
    (ha : localHalfOpenCube a l ⊆ localHalfOpenCube 0 L.val)
    (hb : localHalfOpenCube b l ⊆ localHalfOpenCube 0 L.val)
    {μ : Measure (ι → Torus L)} (w : (ι → Torus L) → ℝ)
    (hμ : ∀ t : Torus L, MeasurePreserving (fun z : ι → Torus L ↦ fun i ↦ z i + t) μ μ)
    (hw : ∀ t : Torus L, ∀ᵐ z ∂μ, w (fun i ↦ z i + t) = w z) :
    (∫ z, (localMultipleCount (localTorusPositionLift L ⁻¹' localHalfOpenCube a l) z : ℝ) * w z ∂μ) =
      ∫ z, (localMultipleCount (localTorusPositionLift L ⁻¹' localHalfOpenCube b l) z : ℝ) * w z ∂μ := by
  let t := localTorusPositionProject L (b - a)
  let e : Torus L ≃ᵐ Torus L := MeasurableEquiv.addRight t
  have h := integral_localMultipleCount_mul_image_eq e
    (localTorusPositionLift L ⁻¹' localHalfOpenCube a l) w (hμ t) (hw t)
  change (∫ z, (localMultipleCount ((fun x : Torus L ↦ x + t) ''
    (localTorusPositionLift L ⁻¹' localHalfOpenCube a l)) z : ℝ) * w z ∂μ) = _ at h
  rw [image_add_right_localTorusCell L a b l ha hb] at h
  exact h.symm

/-- The fixed local cube tail is at most twice the volume fraction of a regular global
grid times the sum of its multiple-count expectations. -/
theorem integral_numberTail_torusCube_le_grid {ι : Type*} [Fintype ι]
    (L : SideLength) (a base : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) (p m : ℕ) [NeZero m]
    (hLocal : localHalfOpenCube a (l * p) ⊆ localHalfOpenCube 0 L.val)
    (hGlobal : ∀ k : Fin 3 → Fin m,
      localHalfOpenCube (localGridOrigin base l (localSubdivisionIndex m k)) l ⊆ localHalfOpenCube 0 L.val)
    {μ : Measure (ι → Torus L)} {w : (ι → Torus L) → ℝ} (hwInt : Integrable w μ) (hw₀ : 0 ≤ᵐ[μ] w)
    (hμ : ∀ t : Torus L, MeasurePreserving (fun z : ι → Torus L ↦ fun i ↦ z i + t) μ μ)
    (hw : ∀ t : Torus L, ∀ᵐ z ∂μ, w (fun i ↦ z i + t) = w z)
    {M : ℕ} (hM : 2 * p ^ 3 ≤ M) :
    (∫ z, numberTail M (localNumber (localTorusPositionLift L ⁻¹' localHalfOpenCube a (l * p)) z) * w z ∂μ) ≤
      (2 * (p : ℝ) ^ 3 / (m : ℝ) ^ 3) * ∑ k : Fin 3 → Fin m, ∫ z,
        (localMultipleCount (localTorusPositionLift L ⁻¹'
          localHalfOpenCube (localGridOrigin base l (localSubdivisionIndex m k)) l) z : ℝ) * w z ∂μ := by
  let C (k : Fin 3 → Fin p) := localHalfOpenCube (localGridOrigin a l (localSubdivisionIndex p k)) l
  let D (k : Fin 3 → Fin m) := localHalfOpenCube (localGridOrigin base l (localSubdivisionIndex m k)) l
  let Q (k : Fin 3 → Fin p) := localTorusPositionLift L ⁻¹' C k
  let R (k : Fin 3 → Fin m) := localTorusPositionLift L ⁻¹' D k
  have hC : (⋃ k, C k) = localHalfOpenCube a (l * p) := iUnion_localHalfOpenCube_subdivision a hl p
  have hQ : (⋃ k, Q k) = localTorusPositionLift L ⁻¹' localHalfOpenCube a (l * p) := by
    change (⋃ k, localTorusPositionLift L ⁻¹' C k) = _
    rw [← preimage_iUnion, hC]
  have hP : Pairwise (fun c d ↦ Disjoint (Q c) (Q d)) := by
    intro c d hcd
    exact Set.disjoint_left.2 (fun _ hx hy ↦
      Set.disjoint_left.1 (pairwise_disjoint_localHalfOpenCube_subdivision a hl p hcd) hx hy)
  have hSub (k) : C k ⊆ localHalfOpenCube 0 L.val := by
    intro x hx
    apply hLocal
    rw [← hC]
    exact Set.mem_iUnion.2 ⟨k, hx⟩
  have hEq (k d) : (∫ z, (localMultipleCount (Q k) z : ℝ) * w z ∂μ) =
      ∫ z, (localMultipleCount (R d) z : ℝ) * w z ∂μ :=
    integral_localMultipleCount_mul_torusCell_eq L _ _ l (hSub k) (hGlobal d) w hμ hw
  have hCard (n : ℕ) : Fintype.card (Fin 3 → Fin n) = n ^ 3 := by simp
  have h := integral_numberTail_localNumber_le_global_multiple Q R
    (fun k ↦ (measurePreserving_localTorusPositionLift L).measurable (measurableSet_localHalfOpenCube _ _))
    hP hwInt hw₀ hEq (M := M) (by simpa only [hCard] using hM)
  rw [hQ] at h
  simpa only [hCard, Nat.cast_pow] using h

/-- A grid covering a fixed fraction of the box fits even after allowing the larger sets
needed in the kinetic estimate. -/
theorem exists_localTorusGrid_packing (L : SideLength) {l : ℝ} (hl : 0 < l)
    (hL : 14 * l ≤ L.val) : ∃ m : ℕ, 0 < m ∧ L.val ≤ 2 * l * (m : ℝ) ∧
      ∀ k : Fin 3 → Fin m, localGridEnlargedCube
        (localGridOrigin (fun _ ↦ 3 * l) l (localSubdivisionIndex m k)) l ⊆ localHalfOpenCube 0 L.val := by
  let t := L.val / l
  have ht : (14 : ℝ) ≤ t := (le_div_iff₀ hl).2 hL
  have ht₀ : 0 ≤ t := by linarith only [ht]
  let r := ⌊t⌋₊
  have hr : 14 ≤ r := (Nat.le_floor_iff ht₀).2 ht
  let m := r - 6
  have hmr : m + 6 = r := Nat.sub_add_cancel (by omega)
  have hm : 8 ≤ m := by omega
  have hRel : (m : ℝ) + 6 = (r : ℝ) := by exact_mod_cast hmr
  have hLow : (r : ℝ) ≤ t := Nat.floor_le ht₀
  have hHigh : t < (r : ℝ) + 1 := Nat.lt_floor_add_one t
  have hm₈ : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hId : t * l = L.val := div_mul_cancel₀ _ hl.ne'
  have hMul := mul_le_mul_of_nonneg_right (show t ≤ 2 * (m : ℝ) by linarith only [hHigh, hRel, hm₈]) hl.le
  refine ⟨m, by omega, by nlinarith only [hMul, hId], ?_⟩
  intro k x hx j hj
  have hx' : 3 * l + l * (k j : ℕ) - 3 * l ≤ x j ∧ x j ≤ 3 * l + l * (k j : ℕ) + 3 * l := by
    simpa [localGridOrigin] using hx j hj
  have hK : ((k j : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (k j).isLt
  have hK₀ : 0 ≤ ((k j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hUpper := mul_lt_mul_of_pos_right (show ((k j : ℕ) : ℝ) + 6 < t by
    linarith only [hK, hRel, hLow]) hl
  have hBounds : 0 ≤ x j ∧ x j < L.val :=
    ⟨by nlinarith only [hx'.1, mul_nonneg hl.le hK₀], by nlinarith only [hx'.2, hUpper, hId]⟩
  simpa using hBounds

/-- A density bound on such a global grid gives a local tail bound proportional to the
volume of the fixed cube. -/
theorem integral_numberTail_torusCube_le_of_density {ι : Type*} [Fintype ι]
    (L : SideLength) (a base : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) (p m : ℕ) [NeZero m]
    (hLocal : localHalfOpenCube a (l * p) ⊆ localHalfOpenCube 0 L.val)
    (hGlobal : ∀ k : Fin 3 → Fin m,
      localHalfOpenCube (localGridOrigin base l (localSubdivisionIndex m k)) l ⊆ localHalfOpenCube 0 L.val)
    (hSize : L.val ≤ 2 * l * (m : ℝ))
    {μ : Measure (ι → Torus L)} {w : (ι → Torus L) → ℝ} (hwInt : Integrable w μ) (hw₀ : 0 ≤ᵐ[μ] w)
    (hμ : ∀ t : Torus L, MeasurePreserving (fun z : ι → Torus L ↦ fun i ↦ z i + t) μ μ)
    (hw : ∀ t : Torus L, ∀ᵐ z ∂μ, w (fun i ↦ z i + t) = w z)
    {E : ℝ} (hE : 0 ≤ E)
    (hDensity : (∑ k : Fin 3 → Fin m, ∫ z,
      (localMultipleCount (localTorusPositionLift L ⁻¹'
        localHalfOpenCube (localGridOrigin base l (localSubdivisionIndex m k)) l) z : ℝ) * w z ∂μ) ≤ E * L.val ^ 3)
    {M : ℕ} (hM : 2 * p ^ 3 ≤ M) :
    (∫ z, numberTail M (localNumber (localTorusPositionLift L ⁻¹' localHalfOpenCube a (l * p)) z) * w z ∂μ) ≤
      16 * E * (l * p) ^ 3 := by
  refine (integral_numberTail_torusCube_le_grid L a base hl p m hLocal hGlobal hwInt hw₀ hμ hw hM).trans ?_
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  refine (mul_le_mul_of_nonneg_left hDensity (by positivity)).trans ?_
  have hSize' : L.val ^ 3 ≤ (2 * l * (m : ℝ)) ^ 3 := pow_le_pow_left₀ L.property.le hSize _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSize' hE) (by positivity)).trans_eq ?_
  field_simp [hm.ne']
  ring

/-- A fixed-mesh multiple-occupation density bound of order `l²` implies uniform
integrability of the particle number in any fixed local cube. -/
theorem exists_uniform_torus_localNumber_tail {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (L : ℕ → SideLength) (a : Fin 3 → ℝ) {A : ℝ} (hA : 0 < A)
    (μ : (n : ℕ) → Measure (ι n → Torus (L n))) [∀ n, IsFiniteMeasure (μ n)]
    (hμ : ∀ n (t : Torus (L n)), MeasurePreserving (fun z : ι n → Torus (L n) ↦ fun i ↦ z i + t)
      (μ n) (μ n))
    (hLocal : ∀ᶠ n in atTop, localHalfOpenCube a A ⊆ localHalfOpenCube 0 (L n).val)
    {C : ℝ} (hC : 0 ≤ C)
    (hDensity : ∀ l > 0, l < 1 → ∀ᶠ n in atTop, ∃ (base : Fin 3 → ℝ) (m : ℕ),
      0 < m ∧ (L n).val ≤ 2 * l * (m : ℝ) ∧
      (∀ k : Fin 3 → Fin m, localHalfOpenCube (localGridOrigin base l (localSubdivisionIndex m k)) l ⊆
        localHalfOpenCube 0 (L n).val) ∧
      (∑ k : Fin 3 → Fin m, ∫ z, (localMultipleCount (localTorusPositionLift (L n) ⁻¹'
        localHalfOpenCube (localGridOrigin base l (localSubdivisionIndex m k)) l) z : ℝ) ∂μ n) ≤
        (C * l ^ 2) * (L n).val ^ 3) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n,
      (∫ z, numberTail M (localNumber (localTorusPositionLift (L n) ⁻¹' localHalfOpenCube a A) z) ∂μ n) < ε := by
  let N (n : ℕ) (z : ι n → Torus (L n)) :=
    localNumber (localTorusPositionLift (L n) ⁻¹' localHalfOpenCube a A) z
  have hMeas (n : ℕ) : Measurable (N n) := measurable_localNumber
    ((measurePreserving_localTorusPositionLift (L n)).measurable (measurableSet_localHalfOpenCube a A))
  have hInt (n : ℕ) : Integrable (fun z ↦ (N n z : ℝ)) (μ n) := by
    refine (integrable_const (Fintype.card (ι n) : ℝ)).mono'
      (((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp (hMeas n)).aestronglyMeasurable) ?_
    filter_upwards with z
    change ‖(N n z : ℝ)‖ ≤ Fintype.card (ι n)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast localNumber_le_card _ z
  obtain ⟨p₀, hp₀⟩ := exists_nat_gt A
  let p (j : ℕ) := j + p₀
  have hp (j : ℕ) : A < (p j : ℝ) := hp₀.trans_le (by
    exact_mod_cast (show p₀ ≤ p j by dsimp [p]; omega))
  let l (j : ℕ) := A / (p j : ℝ)
  have hl (j : ℕ) : 0 < l j := div_pos hA (hA.trans (hp j))
  have hl₁ (j : ℕ) : l j < 1 := (div_lt_one (hA.trans (hp j))).2 (hp j)
  have hzero : Tendsto l atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat A).comp (tendsto_add_atTop_nat p₀)
  let bound (j : ℕ) := 16 * (C * l j ^ 2) * A ^ 3
  have hBound : Tendsto bound atTop (𝓝 0) := by
    simpa [bound] using (((tendsto_const_nhds (x := (16 : ℝ))).mul
      ((tendsto_const_nhds (x := C)).mul (hzero.pow 2))).mul (tendsto_const_nhds (x := A ^ 3)))
  refine exists_uniform_integral_numberTail_lt_of_mesh μ N hMeas hInt (fun j ↦ 2 * (p j) ^ 3)
    bound hBound (fun j ↦ ?_)
  have hSide : l j * (p j : ℝ) = A := div_mul_cancel₀ _ (hA.trans (hp j)).ne'
  filter_upwards [hLocal, hDensity (l j) (hl j) (hl₁ j)] with n hn h
  obtain ⟨base, m, hm, hSize, hGrid, hCount⟩ := h
  let _ : NeZero m := ⟨hm.ne'⟩
  have h := integral_numberTail_torusCube_le_of_density (L n) a base (hl j) (p j) m
    (hSide.symm ▸ hn) hGrid hSize (μ := μ n) (w := fun _ ↦ 1) (integrable_const _)
    (Eventually.of_forall (fun _ ↦ zero_le_one)) (hμ n) (fun _ ↦ Eventually.of_forall (fun _ ↦ rfl))
    (mul_nonneg hC (sq_nonneg _)) (by simpa only [mul_one] using hCount) (M := 2 * (p j) ^ 3) le_rfl
  simpa only [hSide, mul_one] using h

end
end BoseEinstein
