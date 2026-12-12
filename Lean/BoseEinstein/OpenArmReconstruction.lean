import BoseEinstein.HalfPeriodBranchMarginal

/-!
# Forgetting the assignments of free arms

The incoming and outgoing assignments are two separate bijections. The
variable at the distinguished label is restored on each side independently.
Phase-zero avoidance of the distinguished label applies separately to the
two restored endpoints.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

variable {M I O Ω X : Type*}

/-- Restore the distinguished phase-zero coordinate to its original label. -/
def restoreFreeMark (m : M) (positions : {j : M // j ≠ m} → X) (x : X) (j : M) : X := by
  classical
  exact if h : j = m then x else positions ⟨j, h⟩

@[simp] theorem restoreFreeMark_self (m : M) (positions : {j : M // j ≠ m} → X) (x : X) :
    restoreFreeMark m positions x m = x := by
  simp [restoreFreeMark]

@[simp] theorem restoreFreeMark_other (m : M) (positions : {j : M // j ≠ m} → X) (x : X)
    (j : {j : M // j ≠ m}) : restoreFreeMark m positions x j.val = positions j := by
  simp [restoreFreeMark, j.property]

variable [MeasurableSpace Ω] [MeasurableSpace X]

theorem measurable_restoreFreeMark (m : M) (positions : Ω → {j : M // j ≠ m} → X)
    (hpositions : ∀ j, Measurable (fun ω ↦ positions ω j)) (j : M) :
    Measurable (fun p : Ω × X ↦ restoreFreeMark m (positions p.1) p.2 j) := by
  by_cases h : j = m
  · simpa [restoreFreeMark, h] using
      (measurable_snd : Measurable (Prod.snd : Ω × X → X))
  · have hp : Measurable (fun p : Ω × X ↦ positions p.1 ⟨j, h⟩) :=
      (hpositions ⟨j, h⟩).comp measurable_fst
    simpa [restoreFreeMark, h] using hp

/-- An endpoint passes its phase-zero exclusions if it passes the fixed
exclusions and avoids every other free mark position. -/
def freeMarkEndpointAllowed (m : M) (positions : Ω → {j : M // j ≠ m} → X)
    (fixedAllowed : Set (Ω × X)) (separated : Set (X × X)) : Set (Ω × X) :=
  fixedAllowed ∩ ⋂ j, {p | (p.2, positions p.1 j) ∈ separated}

theorem measurableSet_freeMarkEndpointAllowed (m : M)
    [Finite M]
    (positions : Ω → {j : M // j ≠ m} → X)
    (hpositions : ∀ j, Measurable (fun ω ↦ positions ω j)) {fixedAllowed : Set (Ω × X)}
    {separated : Set (X × X)} (hfixed : MeasurableSet fixedAllowed)
    (hseparated : MeasurableSet separated) :
    MeasurableSet (freeMarkEndpointAllowed m positions fixedAllowed separated) := by
  classical
  exact hfixed.inter (MeasurableSet.iInter (fun j ↦
    (measurable_snd.prodMk ((hpositions j).comp measurable_fst)) hseparated))

/-- The path integrals on one side for a specific bijection from names
to arms. The kernels can depend on the completely recorded environment. -/
def openArmAssignmentWeight [Fintype M] (m : M) (positions : Ω → {j : M // j ≠ m} → X)
    (k : I → Ω → X → ℝ) (assignment : M ≃ I) (p : Ω × X) : ℝ :=
  ∏ j, k (assignment j) p.1 (restoreFreeMark m (positions p.1) p.2 j)

theorem measurable_openArmAssignmentWeight [Fintype M] (m : M) (positions : Ω → {j : M // j ≠ m} → X)
    (hpositions : ∀ j, Measurable (fun ω ↦ positions ω j)) (k : I → Ω → X → ℝ)
    (hk : ∀ i, Measurable (fun p : Ω × X ↦ k i p.1 p.2)) (a : M ≃ I) :
    Measurable (openArmAssignmentWeight m positions k a) :=
  Finset.measurable_prod _ (fun j _ ↦
    (hk (a j)).comp (measurable_fst.prodMk (measurable_restoreFreeMark m positions hpositions j)))

omit [MeasurableSpace Ω] [MeasurableSpace X] in
theorem openArmAssignmentWeight_nonneg [Fintype M] (m : M) (positions : Ω → {j : M // j ≠ m} → X)
    (k : I → Ω → X → ℝ) (hk : ∀ i ω x, 0 ≤ k i ω x) (a : M ≃ I) (p : Ω × X) :
    0 ≤ openArmAssignmentWeight m positions k a p :=
  Finset.prod_nonneg fun j _ ↦ hk (a j) _ _

variable [Fintype M] [Fintype (M ≃ I)] [Fintype (M ≃ O)]

/-- The sum over all assignments on one side, including the exclusion
indicator for its distinguished endpoint. -/
def openArmSideDensity (m : M) (positions : Ω → {j : M // j ≠ m} → X)
    (allowed : Set (Ω × X)) (k : I → Ω → X → ℝ) (p : Ω × X) : ℝ :=
  allowed.indicator (fun q ↦ ∑ a : M ≃ I, openArmAssignmentWeight m positions k a q) p

theorem measurable_openArmSideDensity (m : M) (positions : Ω → {j : M // j ≠ m} → X)
    (hpositions : ∀ j, Measurable (fun ω ↦ positions ω j))
    (allowed : Set (Ω × X)) (hallowed : MeasurableSet allowed) (k : I → Ω → X → ℝ)
    (hk : ∀ i, Measurable (fun p : Ω × X ↦ k i p.1 p.2)) :
    Measurable (openArmSideDensity m positions allowed k) :=
  (Finset.measurable_sum _ (fun a _ ↦
    measurable_openArmAssignmentWeight m positions hpositions k hk a)).indicator hallowed

omit [MeasurableSpace Ω] [MeasurableSpace X] in
theorem openArmSideDensity_nonneg (m : M) (positions : Ω → {j : M // j ≠ m} → X)
    (allowed : Set (Ω × X)) (k : I → Ω → X → ℝ) (hk : ∀ i ω x, 0 ≤ k i ω x) (p : Ω × X) :
    0 ≤ openArmSideDensity m positions allowed k p := by
  classical
  exact Set.indicator_nonneg (fun q _ ↦
    Finset.sum_nonneg (fun a _ ↦ openArmAssignmentWeight_nonneg m positions k hk a q)) _

omit [MeasurableSpace Ω] [MeasurableSpace X] in
/-- Restoring the split endpoints and forgetting both bijections gives
the product of the two one-sided sums. The two tests concern distinct
arm sides at the same distinguished label. -/
theorem openArm_sum_assignments (m : M) (positions : Ω → {j : M // j ≠ m} → X)
    (allowed : Set (Ω × X)) (k : I → Ω → X → ℝ) (l : O → Ω → X → ℝ)
    (ω : Ω) (x y : X) :
    (∑ a : M ≃ I, ∑ b : M ≃ O, allowed.indicator
        (openArmAssignmentWeight m positions k a) (ω, x) * allowed.indicator
        (openArmAssignmentWeight m positions l b) (ω, y)) =
      openArmSideDensity m positions allowed k (ω, x) *
        openArmSideDensity m positions allowed l (ω, y) := by
  classical
  by_cases hx : (ω, x) ∈ allowed <;> by_cases hy : (ω, y) ∈ allowed
  · simp only [openArmSideDensity, Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  · simp [openArmSideDensity, hy]
  · simp [openArmSideDensity, hx]
  · simp [openArmSideDensity, hx, hy]

/-- The closed density with a restriction on the two assigned arms,
such as requiring the distinguished pair to be retained at a given site.
The restriction can depend on the recorded environment. -/
def openArmRestrictedClosedDensity (m : M) (positions : Ω → {j : M // j ≠ m} → X)
    (allowed : Set (Ω × X)) (k : I → Ω → X → ℝ) (l : O → Ω → X → ℝ)
    (keep : (M ≃ I) → (M ≃ O) → Set Ω) (p : Ω × X) : ℝ :=
  ∑ a : M ≃ I, ∑ b : M ≃ O, (Prod.fst ⁻¹' keep a b).indicator (fun q ↦
    allowed.indicator (openArmAssignmentWeight m positions k a) q *
      allowed.indicator (openArmAssignmentWeight m positions l b) q) p

theorem measurable_openArmRestrictedClosedDensity (m : M)
    (positions : Ω → {j : M // j ≠ m} → X)
    (hpositions : ∀ j, Measurable (fun ω ↦ positions ω j))
    (allowed : Set (Ω × X)) (hallowed : MeasurableSet allowed)
    (k : I → Ω → X → ℝ) (l : O → Ω → X → ℝ)
    (hk : ∀ i, Measurable (fun p : Ω × X ↦ k i p.1 p.2))
    (hl : ∀ i, Measurable (fun p : Ω × X ↦ l i p.1 p.2))
    (keep : (M ≃ I) → (M ≃ O) → Set Ω) (hkeep : ∀ a b, MeasurableSet (keep a b)) :
    Measurable (openArmRestrictedClosedDensity m positions allowed k l keep) := by
  apply Finset.measurable_sum
  intro a _
  apply Finset.measurable_sum
  intro b _
  exact (((measurable_openArmAssignmentWeight m positions hpositions k hk a).indicator hallowed).mul
    ((measurable_openArmAssignmentWeight m positions hpositions l hl b).indicator hallowed)).indicator
    (measurable_fst (hkeep a b))

omit [MeasurableSpace Ω] [MeasurableSpace X] in
theorem openArmRestrictedClosedDensity_bounds (m : M)
    (positions : Ω → {j : M // j ≠ m} → X) (allowed : Set (Ω × X))
    (k : I → Ω → X → ℝ) (l : O → Ω → X → ℝ)
    (hk : ∀ i ω x, 0 ≤ k i ω x) (hl : ∀ i ω x, 0 ≤ l i ω x)
    (keep : (M ≃ I) → (M ≃ O) → Set Ω) (ω : Ω) (x : X) :
    0 ≤ openArmRestrictedClosedDensity m positions allowed k l keep (ω, x) ∧
      openArmRestrictedClosedDensity m positions allowed k l keep (ω, x) ≤
        openArmSideDensity m positions allowed k (ω, x) *
          openArmSideDensity m positions allowed l (ω, x) := by
  classical
  have hweight (a : M ≃ I) (b : M ≃ O) : 0 ≤
      (allowed.indicator (openArmAssignmentWeight m positions k a) (ω, x) *
        allowed.indicator (openArmAssignmentWeight m positions l b) (ω, x)) :=
    mul_nonneg
      (Set.indicator_nonneg (fun p _ ↦ openArmAssignmentWeight_nonneg m positions k hk a p) _)
      (Set.indicator_nonneg (fun p _ ↦ openArmAssignmentWeight_nonneg m positions l hl b p) _)
  constructor
  · apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro b _
    by_cases hp : ω ∈ keep a b
    · simpa [hp] using hweight a b
    · simp [hp]
  · rw [← openArm_sum_assignments m positions allowed k l ω x x]
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    by_cases hp : ω ∈ keep a b <;> simp [hp, hweight a b]

/-- The contribution of a common remainder law to the split kernel. -/
def openArmRemainderKernel (κ : Measure Ω) (A B : Ω × X → ℝ) (x y : X) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (A (ω, x) * B (ω, y)) ∂κ

theorem measurable_openArmRemainderKernel (κ : Measure Ω) [SFinite κ]
    {A B : Ω × X → ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun p : X × X ↦ openArmRemainderKernel κ A B p.1 p.2) := by
  have ha : Measurable (fun p : (X × X) × Ω ↦ A (p.2, p.1.1)) :=
    hA.comp (measurable_snd.prodMk measurable_fst.fst)
  have hb : Measurable (fun p : (X × X) × Ω ↦ B (p.2, p.1.2)) :=
    hB.comp (measurable_snd.prodMk measurable_fst.snd)
  exact (ha.mul hb).ennreal_ofReal.lintegral_prod_right'

/-- The two restricted closed densities can be used at different endpoints
of the symmetric kernel. A restriction may therefore be imposed after
symmetrizing, even if its definition depends on both assignments. -/
theorem affinity_le_of_openArmRemainderKernel (κ : Measure Ω)
    {A B f g : Ω × X → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hA₀ : ∀ p, 0 ≤ A p) (hB₀ : ∀ p, 0 ≤ B p)
    (hg₀ : ∀ p, 0 ≤ g p)
    (hf : ∀ p, f p ≤ A p * B p) (hg : ∀ p, g p ≤ A p * B p)
    (K : X × X → ℝ≥0∞) {x y : X} (hSymm : K (y, x) = K (x, y))
    (hxy : openArmRemainderKernel κ A B x y ≤ K (x, y))
    (hyx : openArmRemainderKernel κ A B y x ≤ K (y, x)) :
    ENNReal.ofReal (∫ ω, Real.sqrt (f (ω, x) * g (ω, y)) ∂κ) ≤ K (x, y) := by
  let U (ω : Ω) := A (ω, x) * B (ω, y)
  let V (ω : Ω) := A (ω, y) * B (ω, x)
  have hU : Measurable U :=
    (hA.comp measurable_prodMk_right).mul (hB.comp measurable_prodMk_right)
  have hV : Measurable V :=
    (hA.comp measurable_prodMk_right).mul (hB.comp measurable_prodMk_right)
  have hU₀ (ω : Ω) : 0 ≤ U ω := mul_nonneg (hA₀ _) (hB₀ _)
  have hV₀ (ω : Ω) : 0 ≤ V ω := mul_nonneg (hA₀ _) (hB₀ _)
  have hAM (ω : Ω) : Real.sqrt (f (ω, x) * g (ω, y)) ≤ (1 / 2 : ℝ) * (U ω + V ω) := by
    have hMul := mul_le_mul (hf (ω, x)) (hg (ω, y)) (hg₀ (ω, y))
      (mul_nonneg (hA₀ (ω, x)) (hB₀ (ω, x)))
    calc
      _ ≤ Real.sqrt (U ω * V ω) := by
        apply Real.sqrt_le_sqrt
        simpa only [U, V, mul_left_comm, mul_comm, mul_assoc] using hMul
      _ ≤ _ := by
        apply (Real.sqrt_le_iff).2
        constructor
        · exact mul_nonneg (by norm_num) (add_nonneg (hU₀ ω) (hV₀ ω))
        · nlinarith only [sq_nonneg (U ω - V ω)]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.sqrt (f (ω, x) * g (ω, y))) ∂κ := by
      by_cases h : Integrable (fun ω ↦ Real.sqrt (f (ω, x) * g (ω, y))) κ
      · exact (ofReal_integral_eq_lintegral_ofReal h
          (Filter.Eventually.of_forall (fun _ ↦ Real.sqrt_nonneg _))).le
      · rw [integral_undef h, ENNReal.ofReal_zero]
        exact bot_le
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((1 / 2 : ℝ) * (U ω + V ω)) ∂κ :=
      lintegral_mono (fun ω ↦ ENNReal.ofReal_le_ofReal (hAM ω))
    _ = ENNReal.ofReal (1 / 2 : ℝ) *
        (openArmRemainderKernel κ A B x y + openArmRemainderKernel κ A B y x) := by
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_add (hU₀ _) (hV₀ _)]
      have hUV : Measurable (fun ω ↦ ENNReal.ofReal (U ω) + ENNReal.ofReal (V ω)) :=
        hU.ennreal_ofReal.add hV.ennreal_ofReal
      rw [lintegral_const_mul _ hUV, lintegral_add_left hU.ennreal_ofReal]
      rfl
    _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * (K (x, y) + K (x, y)) := by
      rw [hSymm] at hyx
      exact mul_le_mul' le_rfl (add_le_add hxy hyx)
    _ = K (x, y) := by
      rw [← two_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
      norm_num

/-- After forgetting the two assignments and deleting the distinguished
coordinate, the common remainder measure has the endpoint-averaged closed
density. The endpoint measure may already be normalized to a terminal cube. -/
theorem map_openArmClosedWeight_fst (κ : Measure Ω) (μ : Measure X) [SFinite μ]
    {C : Ω × X → ℝ} (hC : Measurable C) :
    ((κ.prod μ).withDensity (fun p ↦ ENNReal.ofReal (C p))).map Prod.fst =
      κ.withDensity (fun ω ↦ ∫⁻ x, ENNReal.ofReal (C (ω, x)) ∂μ) :=
  map_fst_withDensity_prod hC.ennreal_ofReal

/-- For integrable nonnegative densities the same pushforward has the
ordinary endpoint integral as its density. -/
theorem map_openArmClosedWeight_fst_eq_integral (κ : Measure Ω) (μ : Measure X) [SFinite μ]
    {C : Ω × X → ℝ} (hC : Measurable C) (hC₀ : ∀ p, 0 ≤ C p)
    (hInt : ∀ ω, Integrable (fun x ↦ C (ω, x)) μ) :
    ((κ.prod μ).withDensity (fun p ↦ ENNReal.ofReal (C p))).map Prod.fst =
      κ.withDensity (fun ω ↦ ENNReal.ofReal (∫ x, C (ω, x) ∂μ)) := by
  rw [map_openArmClosedWeight_fst κ μ hC]
  congr 1
  funext ω
  symm
  apply ofReal_integral_eq_lintegral_ofReal (hInt ω)
  exact Filter.Eventually.of_forall (fun x ↦ hC₀ (ω, x))

end
end BoseEinstein
