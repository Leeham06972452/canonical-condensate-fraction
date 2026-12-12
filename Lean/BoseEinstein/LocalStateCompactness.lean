import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Sequences

/-!
# Local state compactness

Represent trace-class states by their expectations on bounded observables. The
norm of such a functional tests the state against all observables of norm at
most one. For spectral mixtures this representation is given by a norm-convergent
sum of vector expectations.
-/

namespace BoseEinstein

open scoped ENNReal InnerProductSpace Topology

noncomputable section

variable {H F ι : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bounded complex-linear expectation on the bounded observables of a Hilbert space. -/
abbrev LocalExpectation (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  (H →L[ℂ] H) →L[ℂ] ℂ

/-- The expectation of a bounded observable in a single vector. -/
def vectorExpectation (u : H) : LocalExpectation H :=
  (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H u)

@[simp] theorem vectorExpectation_apply (u : H) (A : H →L[ℂ] H) :
    vectorExpectation u A = ⟪u, A u⟫_ℂ := rfl

theorem norm_vectorExpectation_le (u : H) : ‖vectorExpectation u‖ ≤ ‖u‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro A
  rw [vectorExpectation_apply]
  calc
    ‖⟪u, A u⟫_ℂ‖ ≤ ‖u‖ * ‖A u‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖A‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left (A.le_opNorm u) (norm_nonneg _)
    _ = ‖u‖ ^ 2 * ‖A‖ := by ring

/-- The expectation of a mixed state given by its real weights and vectors.
The definition also permits subnormalized vectors, as needed for cutoffs. -/
def mixedLocalExpectation (p : ι → ℝ) (u : ι → H) : LocalExpectation H :=
  ∑' i, (p i : ℂ) • vectorExpectation (u i)

private theorem norm_weightedVectorExpectation_le (p : ι → ℝ) (u : ι → H)
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, ‖u i‖ ≤ 1) (i : ι) :
    ‖(p i : ℂ) • vectorExpectation (u i)‖ ≤ p i := by
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i)]
  have h : ‖vectorExpectation (u i)‖ ≤ 1 :=
    (norm_vectorExpectation_le (u i)).trans (by nlinarith [hu i, norm_nonneg (u i)])
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (hp i)

set_option maxHeartbeats 1000000 in
private theorem mixedLocalExpectation_summable (p : ι → ℝ) (u : ι → H)
    (hp : ∀ i, 0 ≤ p i) (hP : Summable p) (hu : ∀ i, ‖u i‖ ≤ 1) :
    Summable (fun i ↦ (p i : ℂ) • vectorExpectation (u i)) :=
  Summable.of_norm_bounded (E := LocalExpectation H)
    (f := fun i ↦ (p i : ℂ) • vectorExpectation (u i)) hP
    (norm_weightedVectorExpectation_le p u hp hu)

private theorem norm_tsum_le_of_norm_le {E : Type*} [SeminormedAddCommGroup E]
    {f : ι → E} {g : ι → ℝ} (hg : Summable g) (hfg : ∀ i, ‖f i‖ ≤ g i) :
    ‖∑' i, f i‖ ≤ ∑' i, g i := by
  have hS := hg.of_nonneg_of_le (fun i ↦ norm_nonneg (f i)) hfg
  exact (norm_tsum_le_tsum_norm hS).trans (hS.tsum_le_tsum hfg hg)

theorem norm_mixedLocalExpectation_le (p : ι → ℝ) (u : ι → H)
    (hp : ∀ i, 0 ≤ p i) (hP : HasSum p 1) (hu : ∀ i, ‖u i‖ ≤ 1) :
    ‖mixedLocalExpectation p u‖ ≤ 1 := by
  unfold mixedLocalExpectation
  rw [← hP.tsum_eq]
  exact norm_tsum_le_of_norm_le (E := LocalExpectation H) hP.summable
    (norm_weightedVectorExpectation_le p u hp hu)

theorem norm_vectorExpectation_sub_le (u v : H) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖vectorExpectation u - vectorExpectation v‖ ≤ 2 * ‖u - v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (norm_nonneg _))
  intro A
  change ‖⟪u, A u⟫_ℂ - ⟪v, A v⟫_ℂ‖ ≤ 2 * ‖u - v‖ * ‖A‖
  rw [show ⟪u, A u⟫_ℂ - ⟪v, A v⟫_ℂ = ⟪u - v, A u⟫_ℂ + ⟪v, A (u - v)⟫_ℂ by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring]
  have hA : ‖A u‖ ≤ ‖A‖ := (A.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
  have hB : ‖v‖ * ‖A (u - v)‖ ≤ ‖A‖ * ‖u - v‖ :=
    (mul_le_of_le_one_left (norm_nonneg _) hv).trans (A.le_opNorm _)
  calc
    _ ≤ ‖⟪u - v, A u⟫_ℂ‖ + ‖⟪v, A (u - v)⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖u - v‖ * ‖A u‖ + ‖v‖ * ‖A (u - v)‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖u - v‖ * ‖A‖ + ‖A‖ * ‖u - v‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hA (norm_nonneg _)) hB
    _ = _ := by ring

/-- A uniform bound for the loss of a mixed-state expectation under vector
approximation. Choosing `δ` to be the square root of the averaged squared
error gives the square-root cutoff estimate. -/
theorem norm_mixedLocalExpectation_sub_le (p : ι → ℝ) (u v : ι → H)
    (hp : ∀ i, 0 ≤ p i) (hP : HasSum p 1) (hu : ∀ i, ‖u i‖ ≤ 1)
    (hv : ∀ i, ‖v i‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ‖mixedLocalExpectation p u - mixedLocalExpectation p v‖ ≤
      δ + (∑' i, p i * ‖u i - v i‖ ^ 2) / δ := by
  have hS : Summable (fun i ↦ p i * ‖u i - v i‖ ^ 2) := by
    apply (hP.summable.mul_right 4).of_nonneg_of_le
      (fun i ↦ mul_nonneg (hp i) (sq_nonneg _))
    intro i
    have h := (norm_sub_le (u i) (v i)).trans (add_le_add (hu i) (hv i))
    exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (u i - v i)]) (hp i)
  have hB : Summable (fun i ↦ p i * δ + (p i * ‖u i - v i‖ ^ 2) / δ) :=
    (hP.summable.mul_right δ).add (hS.div_const δ)
  have hUV (i : ι) : 2 * ‖u i - v i‖ ≤ δ + ‖u i - v i‖ ^ 2 / δ := by
    rw [add_div' _ _ _ hδ.ne']
    apply (le_div_iff₀ hδ).2
    nlinarith [sq_nonneg (‖u i - v i‖ - δ)]
  unfold mixedLocalExpectation
  rw [← (mixedLocalExpectation_summable p u hp hP.summable hu).tsum_sub
    (mixedLocalExpectation_summable p v hp hP.summable hv)]
  calc
    _ ≤ ∑' i, (p i * δ + (p i * ‖u i - v i‖ ^ 2) / δ) := by
      apply norm_tsum_le_of_norm_le (E := LocalExpectation H) hB
      intro i
      rw [← smul_sub (p i : ℂ) (vectorExpectation (u i)) (vectorExpectation (v i))]
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i)]
      calc
        _ ≤ p i * (2 * ‖u i - v i‖) :=
          mul_le_mul_of_nonneg_left (norm_vectorExpectation_sub_le _ _ (hu i) (hv i)) (hp i)
        _ ≤ p i * (δ + ‖u i - v i‖ ^ 2 / δ) := mul_le_mul_of_nonneg_left (hUV i) (hp i)
        _ = _ := by ring
    _ = _ := by
      rw [(hP.summable.mul_right δ).tsum_add (hS.div_const δ), tsum_mul_right, tsum_div_const,
        hP.tsum_eq, one_mul]




/-- The mixed-state norm changes by at most twice the square root of the
mean squared approximation error. -/
theorem norm_mixedLocalExpectation_sub_le_sqrt (p : ι → ℝ) (u v : ι → H)
    (hp : ∀ i, 0 ≤ p i) (hP : HasSum p 1) (hu : ∀ i, ‖u i‖ ≤ 1)
    (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖mixedLocalExpectation p u - mixedLocalExpectation p v‖ ≤
      2 * Real.sqrt (∑' i, p i * ‖u i - v i‖ ^ 2) := by
  let t := ∑' i, p i * ‖u i - v i‖ ^ 2
  have ht : 0 ≤ t := tsum_nonneg (fun i ↦ mul_nonneg (hp i) (sq_nonneg _))
  change _ ≤ 2 * Real.sqrt t
  rcases ht.eq_or_lt with hzero | hpos
  · rw [← hzero, Real.sqrt_zero, mul_zero]
    by_contra! h
    have h' := norm_mixedLocalExpectation_sub_le p u v hp hP hu hv (half_pos h)
    change _ ≤ ‖mixedLocalExpectation p u - mixedLocalExpectation p v‖ / 2 +
      t / (‖mixedLocalExpectation p u - mixedLocalExpectation p v‖ / 2) at h'
    rw [← hzero, zero_div, add_zero] at h'
    linarith only [h, h']
  · have hd := Real.sqrt_pos.2 hpos
    have h := norm_mixedLocalExpectation_sub_le p u v hp hP hu hv hd
    change _ ≤ Real.sqrt t + t / Real.sqrt t at h
    have hdiv : t / Real.sqrt t = Real.sqrt t :=
      (div_eq_iff hd.ne').2 (by simpa only [pow_two] using (Real.sq_sqrt ht).symm)
    rw [hdiv, ← two_mul] at h
    exact h

/-- Expectation of a bounded observable under a summable vector mixture. -/
theorem mixedLocalExpectation_apply (p : ι → ℝ) (u : ι → H)
    (hp : ∀ i, 0 ≤ p i) (hS : Summable p) (hu : ∀ i, ‖u i‖ ≤ 1) (A : H →L[ℂ] H) :
    mixedLocalExpectation p u A = ∑' i, (p i : ℂ) * ⟪u i, A (u i)⟫_ℂ := by
  let eval : LocalExpectation H →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ A
  change eval (∑' i, (p i : ℂ) • vectorExpectation (u i)) = _
  exact (eval.map_tsum (mixedLocalExpectation_summable p u hp hS hu))

/-- The trace-class subspace of the bounded-observable dual, described as
the norm-closed span of finite-rank vector expectations. -/
def localTraceClassSubspace : Submodule ℂ (LocalExpectation H) :=
  (Submodule.span ℂ (Set.range (vectorExpectation (H := H)))).topologicalClosure

theorem mixedLocalExpectation_mem_localTraceClassSubspace (p : ι → ℝ) (u : ι → H)
    (hp : ∀ i, 0 ≤ p i) (hS : Summable p) (hu : ∀ i, ‖u i‖ ≤ 1) :
    mixedLocalExpectation p u ∈ localTraceClassSubspace := by
  change mixedLocalExpectation p u ∈ closure
    (Submodule.span ℂ (Set.range (vectorExpectation (H := H))) : Set (LocalExpectation H))
  refine mem_closure_of_tendsto (mixedLocalExpectation_summable p u hp hS hu).hasSum
    (Filter.Eventually.of_forall (fun s ↦ ?_))
  exact Submodule.sum_mem _ (fun i _ ↦ Submodule.smul_mem _ (p i : ℂ)
    (Submodule.subset_span (Set.mem_range_self (u i))))


variable [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Compression of observables to the range of an orthogonal cutoff.
`P` maps to cutoff coordinates and `P.adjoint` maps back. -/
def compressLocalObservable (P : H →L[ℂ] F) :
    (H →L[ℂ] H) →L[ℂ] (F →L[ℂ] F) :=
  (ContinuousLinearMap.compL ℂ F H F P).comp
    ((ContinuousLinearMap.compL ℂ F H H).flip P.adjoint)

@[simp] theorem compressLocalObservable_apply (P : H →L[ℂ] F) (A : H →L[ℂ] H) :
    compressLocalObservable P A = P.comp (A.comp P.adjoint) := rfl

/-- Lift an expectation on the cutoff space to the full observable space. -/
def liftLocalExpectation (P : H →L[ℂ] F) : LocalExpectation F →L[ℂ] LocalExpectation H :=
  (ContinuousLinearMap.compL ℂ (H →L[ℂ] H) (F →L[ℂ] F) ℂ).flip
    (compressLocalObservable P)

omit [CompleteSpace H] [CompleteSpace F] in
private theorem norm_apply_le_one_of_norm_le_one (P : H →L[ℂ] F) (hP : ‖P‖ ≤ 1)
    {u : H} (hu : ‖u‖ ≤ 1) : ‖P u‖ ≤ 1 :=
  (P.le_opNorm u).trans ((mul_le_mul hP hu (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

@[simp] theorem liftLocalExpectation_vector (P : H →L[ℂ] F) (x : F) :
    liftLocalExpectation P (vectorExpectation x) = vectorExpectation (P.adjoint x) := by
  ext A
  change ⟪x, P (A (P.adjoint x))⟫_ℂ = ⟪P.adjoint x, A (P.adjoint x)⟫_ℂ
  exact (P.adjoint_inner_left _ _).symm

theorem liftLocalExpectation_mixed (P : H →L[ℂ] F) (hP : ‖P‖ ≤ 1)
    (p : ι → ℝ) (u : ι → H) (hp : ∀ i, 0 ≤ p i) (hS : Summable p)
    (hu : ∀ i, ‖u i‖ ≤ 1) :
    liftLocalExpectation P (mixedLocalExpectation p (fun i ↦ P (u i))) =
      mixedLocalExpectation p (fun i ↦ P.adjoint (P (u i))) := by
  unfold mixedLocalExpectation
  rw [(liftLocalExpectation P).map_tsum
    (mixedLocalExpectation_summable p _ hp hS
      (fun i ↦ norm_apply_le_one_of_norm_le_one P hP (hu i)))]
  simp only [map_smul, liftLocalExpectation_vector]

private theorem isCompact_closure_range_of_compact_approximation {α X : Type*}
    [MetricSpace X] [CompleteSpace X] (f : α → X)
    (h : ∀ ε > (0 : ℝ), ∃ K : Set X, IsCompact K ∧
      ∀ a, ∃ y ∈ K, dist (f a) y < ε) :
    IsCompact (closure (Set.range f)) := by
  refine isCompact_iff_totallyBounded_isComplete.2 ⟨TotallyBounded.closure ?_, isClosed_closure.isComplete⟩
  refine Metric.totallyBounded_iff.2 (fun ε hε ↦ ?_)
  have hε₂ : 0 < ε / 2 := half_pos hε
  obtain ⟨K, hK, happrox⟩ := h (ε / 2) hε₂
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.1 hK.totallyBounded (ε / 2) hε₂
  refine ⟨t, ht, ?_⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨y, hy, hd⟩ := happrox a
  obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.1 (hcover hy)
  refine Set.mem_iUnion₂.2 ⟨z, hz, Metric.mem_ball.2 ?_⟩
  have hD := dist_triangle (f a) y z
  have hyz' := Metric.mem_ball.1 hyz
  linarith only [hD, hd, hyz']

/-- If the mean squared vector tail can be made uniformly small by a finite
dimensional cutoff, the mixed-state expectations have compact norm closure. -/
theorem isCompact_closure_range_mixedLocalExpectation_of_cutoffs
    {α : Type*} {I : α → Type*}
    (p : (a : α) → I a → ℝ) (u : (a : α) → I a → H)
    (hp : ∀ a i, 0 ≤ p a i) (hMass : ∀ a, HasSum (p a) 1)
    (hu : ∀ a i, ‖u a i‖ ≤ 1)
    (hCutoff : ∀ η > (0 : ℝ), ∃ V : Submodule ℂ H, ∃ hV : FiniteDimensional ℂ V,
      letI := hV
      ∀ a, (∑' i, p a i * ‖u a i - V.starProjection (u a i)‖ ^ 2) ≤ η) :
    IsCompact (closure (Set.range (fun a ↦ mixedLocalExpectation (p a) (u a)))) := by
  refine isCompact_closure_range_of_compact_approximation
    (fun a ↦ mixedLocalExpectation (p a) (u a)) ?_
  intro ε hε
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨V, hV, htail⟩ := hCutoff (δ ^ 2) (sq_pos_of_pos hδ)
  let := hV
  let P := V.orthogonalProjectionOnto
  have hP : ‖P‖ ≤ 1 := V.orthogonalProjectionOnto_norm_le
  let : FiniteDimensional ℂ (V →L[ℂ] V) := ContinuousLinearMap.finiteDimensional
  let : FiniteDimensional ℂ (LocalExpectation V) := ContinuousLinearMap.finiteDimensional
  let : ProperSpace (LocalExpectation V) := FiniteDimensional.proper ℂ (LocalExpectation V)
  have hBall : IsCompact (Metric.closedBall (0 : LocalExpectation V) 1) :=
    isCompact_closedBall _ _
  refine ⟨liftLocalExpectation P '' Metric.closedBall 0 1,
    hBall.image (liftLocalExpectation P).continuous, fun a ↦ ?_⟩
  let ω := mixedLocalExpectation (p a) (fun i ↦ P (u a i))
  have hω : ω ∈ Metric.closedBall (0 : LocalExpectation V) 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm ω (0 : LocalExpectation V), sub_zero]
    exact norm_mixedLocalExpectation_le _ _ (hp a) (hMass a)
      (fun i ↦ norm_apply_le_one_of_norm_le_one P hP (hu a i))
  refine ⟨liftLocalExpectation P ω, ⟨ω, hω, rfl⟩, ?_⟩
  rw [dist_eq_norm (mixedLocalExpectation (p a) (u a)) (liftLocalExpectation P ω),
    liftLocalExpectation_mixed P hP _ _ (hp a) (hMass a).summable (hu a)]
  have hAdj : ‖P.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hP
  have h := norm_mixedLocalExpectation_sub_le_sqrt (p a) (u a)
    (fun i ↦ P.adjoint (P (u a i))) (hp a) (hMass a) (hu a)
    (fun i ↦ norm_apply_le_one_of_norm_le_one P.adjoint hAdj
      (norm_apply_le_one_of_norm_le_one P hP (hu a i)))
  have hProj (x : H) : P.adjoint (P x) = V.starProjection x := by
    change V.orthogonalProjectionOnto.adjoint (V.orthogonalProjectionOnto x) = _
    rw [V.adjoint_orthogonalProjectionOnto]
    rfl
  simp_rw [hProj] at h ⊢
  have ht := Real.sqrt_le_sqrt (htail a)
  rw [Real.sqrt_sq hδ.le] at ht
  dsimp only [δ] at ht h
  linarith only [hε, ht, h]

/-- The energy of a wave for a nonnegative diagonal Hamiltonian. -/
def diagonalWaveEnergy {κ : Type*} (B : HilbertBasis κ ℂ H) (e : κ → ℝ) (u : H) : ℝ :=
  ∑' k, e k * ‖B.repr u k‖ ^ 2

/-- The finite-dimensional span of the indicated spectral modes. -/
def spectralCutoffSpace {κ : Type*} (B : HilbertBasis κ ℂ H) (s : Finset κ) :
    Submodule ℂ H :=
  Submodule.span ℂ (B '' (s : Set κ))

instance spectralCutoffSpace_finiteDimensional {κ : Type*} (B : HilbertBasis κ ℂ H)
    (s : Finset κ) : FiniteDimensional ℂ (spectralCutoffSpace B s) :=
  FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image B)

omit [CompleteSpace H] in
/-- The discarded spectral mass of a wave is bounded by its energy
divided by the cutoff threshold. -/
theorem spectralCutoff_energy_bound {κ : Type*} (B : HilbertBasis κ ℂ H)
    (e : κ → ℝ) (he : ∀ k, 0 ≤ e k) (s : Finset κ) (u : H)
    {E : ℝ} (hCut : ∀ k ∉ s, E ≤ e k)
    (hS : Summable (fun k ↦ e k * ‖B.repr u k‖ ^ 2)) :
    E * ‖u - (spectralCutoffSpace B s).starProjection u‖ ^ 2 ≤ diagonalWaveEnergy B e u := by
  classical
  let V := spectralCutoffSpace B s
  let v := u - V.starProjection u
  have hs : HasSum (fun k ↦ ‖B.repr v k‖ ^ 2) (‖v‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map]
      using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr v)
  have hk (k : κ) : E * ‖B.repr v k‖ ^ 2 ≤ e k * ‖B.repr u k‖ ^ 2 := by
    by_cases h : k ∈ s
    · have hmem : B k ∈ V := Submodule.subset_span ⟨k, h, rfl⟩
      have hperp : v ∈ Vᗮ := V.sub_starProjection_mem_orthogonal u
      have hz := (Submodule.mem_orthogonal _ _).1 hperp _ hmem
      rw [HilbertBasis.repr_apply_apply, hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact mul_nonneg (he k) (sq_nonneg _)
    · have hle : V ≤ (ℂ ∙ B k)ᗮ := by
        apply Submodule.span_le.2
        rintro y ⟨j, hj, rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.2
          (B.orthonormal.inner_eq_zero (fun hEq ↦ h (hEq ▸ hj)))
      have hz' := inner_eq_zero_symm.mp (Submodule.mem_orthogonal_singleton_iff_inner_left.1
        (hle (V.starProjection_apply_mem u)))
      simp only [HilbertBasis.repr_apply_apply, v, inner_sub_right, hz', sub_zero]
      exact mul_le_mul_of_nonneg_right (hCut k h) (sq_nonneg _)
  change E * ‖v‖ ^ 2 ≤ _
  rw [← (hs.mul_left E).tsum_eq]
  exact (hs.mul_left E).summable.tsum_le_tsum hk hS

/-- A uniform bound on the averaged energy of a diagonal Hamiltonian with
finite spectral sublevels gives compactness in the local state norm. -/
theorem isCompact_closure_range_mixedLocalExpectation_of_energy
    {α κ : Type*} {I : α → Type*} (B : HilbertBasis κ ℂ H)
    (e : κ → ℝ) (he : ∀ k, 0 ≤ e k) (hFinite : ∀ E : ℝ, {k | e k ≤ E}.Finite)
    (p : (a : α) → I a → ℝ) (u : (a : α) → I a → H)
    (hp : ∀ a i, 0 ≤ p a i) (hMass : ∀ a, HasSum (p a) 1)
    (hu : ∀ a i, ‖u a i‖ ≤ 1)
    (hS : ∀ a i, Summable (fun k ↦ e k * ‖B.repr (u a i) k‖ ^ 2))
    (hEnergy : ∀ a, Summable (fun i ↦ p a i * diagonalWaveEnergy B e (u a i)))
    {M : ℝ} (hBound : ∀ a, (∑' i, p a i * diagonalWaveEnergy B e (u a i)) ≤ M) :
    IsCompact (closure (Set.range (fun a ↦ mixedLocalExpectation (p a) (u a)))) := by
  classical
  refine isCompact_closure_range_mixedLocalExpectation_of_cutoffs p u hp hMass hu ?_
  intro η hη
  let E := max 1 (M / η)
  have hE : 0 < E := zero_lt_one.trans_le (le_max_left _ _)
  have hME : M / E ≤ η := (div_le_iff₀ hE).2 <| by
    rw [mul_comm]
    exact (div_le_iff₀ hη).1 (le_max_right _ _)
  let s := (hFinite E).toFinset
  have hCut (k : κ) (hk : k ∉ s) : E ≤ e k := by
    apply le_of_not_ge
    simpa [s] using hk
  refine ⟨spectralCutoffSpace B s, inferInstance, fun a ↦ ?_⟩
  have hle (i : I a) :
      p a i * ‖u a i - (spectralCutoffSpace B s).starProjection (u a i)‖ ^ 2 ≤
        (p a i * diagonalWaveEnergy B e (u a i)) / E := by
    have hh := spectralCutoff_energy_bound B e he s (u a i) hCut (hS a i)
    apply (le_div_iff₀ hE).2
    rw [mul_assoc, mul_comm (‖_‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left hh (hp a i)
  have hB := (hEnergy a).div_const E
  have ht := hB.of_nonneg_of_le (fun i ↦ mul_nonneg (hp a i) (sq_nonneg _)) hle
  refine (ht.tsum_le_tsum hle hB).trans ?_
  rw [tsum_div_const]
  exact (div_le_div_of_nonneg_right (hBound a) hE.le).trans hME

/-- The diagonal energy of a bosonic occupation of one-particle modes. -/
def fockOccupationEnergy {κ : Type*} (e : κ → ℝ) (n : κ →₀ ℕ) : ℝ :=
  n.sum (fun k m ↦ (m : ℝ) * e k)

/-- A positive one-particle gap and finite one-particle spectral sublevels
give finite spectral sublevels on bosonic Fock space. -/
theorem finite_fockOccupationEnergy_sublevel {κ : Type*}
    (e : κ → ℝ) (he : ∀ k, 1 ≤ e k) (hFin : ∀ E : ℝ, {k | e k ≤ E}.Finite) (E : ℝ) :
    {n | fockOccupationEnergy e n ≤ E}.Finite := by
  classical
  let S := {n | fockOccupationEnergy e n ≤ E}
  let K := {k | e k ≤ E}
  have hK : K.Finite := hFin E
  let := hK.to_subtype
  obtain ⟨N, hN⟩ := exists_nat_gt E
  have hterm (n : S) (k : κ) : ((n.1 k : ℕ) : ℝ) * e k ≤ E := by
    by_cases hz : n.1 k = 0
    · simp only [hz, Nat.cast_zero, zero_mul]
      exact (Finset.sum_nonneg (s := n.1.support) (f := fun j ↦ (n.1 j : ℝ) * e j)
        (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (he j)))).trans n.2
    · exact (Finset.single_le_sum
        (f := fun j ↦ (n.1 j : ℝ) * e j)
        (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (he j)))
        (Finsupp.mem_support_iff.2 hz)).trans n.2
  have hcount (n : S) (k : κ) : n.1 k < N := by
    have hcast : ((n.1 k : ℕ) : ℝ) < (N : ℝ) :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (he k)).trans_lt ((hterm n k).trans_lt hN)
    exact_mod_cast hcast
  let f (n : S) (k : K) : Fin N := ⟨n.1 k.1, hcount n k.1⟩
  have hf : Function.Injective f := by
    intro n m h
    apply Subtype.ext
    ext k
    by_cases hk : k ∈ K
    · exact congrArg Fin.val (congrFun h ⟨k, hk⟩)
    · have hzero (n : S) : n.1 k = 0 := by
        by_contra hz
        have hn : (1 : ℝ) ≤ n.1 k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hz
        have hh := (le_mul_of_one_le_left (zero_le_one.trans (he k)) hn).trans (hterm n k)
        exact hk hh
      rw [hzero n, hzero m]
  exact Set.finite_coe_iff.1 (Finite.of_injective f hf)


/-- Fock-space compactness for a diagonal one-particle Hamiltonian with
finite spectral sublevels and a one-particle gap at least one. -/
theorem isCompact_closure_range_mixedLocalExpectation_of_fock_energy
    {α κ : Type*} {I : α → Type*} (B : HilbertBasis (κ →₀ ℕ) ℂ H)
    (e : κ → ℝ) (he : ∀ k, 1 ≤ e k) (hFinite : ∀ E : ℝ, {k | e k ≤ E}.Finite)
    (p : (a : α) → I a → ℝ) (u : (a : α) → I a → H)
    (hp : ∀ a i, 0 ≤ p a i) (hMass : ∀ a, HasSum (p a) 1)
    (hu : ∀ a i, ‖u a i‖ ≤ 1)
    (hS : ∀ a i, Summable (fun n ↦ fockOccupationEnergy e n * ‖B.repr (u a i) n‖ ^ 2))
    (hEnergy : ∀ a, Summable (fun i ↦ p a i * diagonalWaveEnergy B (fockOccupationEnergy e) (u a i)))
    {M : ℝ} (hBound : ∀ a, (∑' i, p a i * diagonalWaveEnergy B (fockOccupationEnergy e) (u a i)) ≤ M) :
    IsCompact (closure (Set.range (fun a ↦ mixedLocalExpectation (p a) (u a)))) := by
  apply isCompact_closure_range_mixedLocalExpectation_of_energy B (fockOccupationEnergy e) _
    (finite_fockOccupationEnergy_sublevel e he hFinite) p u hp hMass hu hS hEnergy hBound
  intro n
  exact Finset.sum_nonneg (fun k _ ↦ mul_nonneg (Nat.cast_nonneg (n k)) (zero_le_one.trans (he k)))

/-- A single subsequence gives convergence in each member of a countable family
of precompact sequences. -/
theorem exists_common_subsequence_of_compact_closures {X : ℕ → Type*}
    [∀ k, MetricSpace (X k)] (ω : (k : ℕ) → ℕ → X k)
    (h : ∀ k, IsCompact (closure (Set.range (ω k)))) :
    ∃ v : (k : ℕ) → X k, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, v k ∈ closure (Set.range (ω k)) ∧
        Filter.Tendsto (fun n ↦ ω k (φ n)) Filter.atTop (𝓝 (v k)) := by
  let K (k : ℕ) := closure (Set.range (ω k))
  let x (n : ℕ) (k : ℕ) := ω k n
  have hK : IsCompact {v : (k : ℕ) → X k | ∀ k, v k ∈ K k} := isCompact_pi_infinite h
  have hx (n : ℕ) : x n ∈ {v : (k : ℕ) → X k | ∀ k, v k ∈ K k} :=
    fun k ↦ subset_closure (Set.mem_range_self n)
  obtain ⟨v, hv, φ, hφ, hlim⟩ := hK.tendsto_subseq hx
  exact ⟨v, φ, hφ, fun k ↦ ⟨hv k, tendsto_pi_nhds.1 hlim k⟩⟩

/-- Number of particles in the cells that have at least two occupants. -/
def multiplyOccupiedParticles {J : Type*} (s : Finset J) (n : J → ℕ) : ℕ :=
  ∑ j ∈ s, if 2 ≤ n j then n j else 0

/-- When the total count exceeds twice the number of cells, at least half
of the particles lie in multiply occupied cells. -/
theorem localParticleTail_le_twice_multiplyOccupied {J : Type*}
    (s : Finset J) (n : J → ℕ) {M : ℕ} (hM : 2 * s.card ≤ M) :
    (if M < ∑ j ∈ s, n j then ∑ j ∈ s, n j else 0) ≤
      2 * multiplyOccupiedParticles s n := by
  have hcount : ∑ j ∈ s, n j ≤ s.card + multiplyOccupiedParticles s n := calc
    _ ≤ ∑ j ∈ s, (1 + (if 2 ≤ n j then n j else 0)) := by
      apply Finset.sum_le_sum
      intro j _
      split <;> omega
    _ = _ := by simp [multiplyOccupiedParticles, Finset.sum_add_distrib]
  split <;> omega

end

end BoseEinstein
