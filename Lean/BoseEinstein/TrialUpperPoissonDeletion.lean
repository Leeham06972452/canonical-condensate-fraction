import BoseEinstein.CoherentPoissonPositionMixture
import BoseEinstein.ScatteringTrialListDeletion
import BoseEinstein.ScatteringTrialCutoffProfiles
import BoseEinstein.ScatteringTrialPeriodicProfile
import BoseEinstein.TrialUpperMarkedPairs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Poisson insertion and scattering-trial normalization

The insertion loss in a fixed sector is controlled by the pair deficit
times the partition sum on the remaining particles. Summing the loss
along the intensity parameter gives the logarithmic normalization bound.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal
open private scatteringTorusCoxKernel measurable_scatteringTorusCoxKernel
  from BoseEinstein.ScatteringTrialFullGaussianPosition

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSub₂ E]

/-- The squared scattering multiplier on labelled configurations. -/
def trialUpperPoissonWeight (f : E → ℝ) (z : CoherentPositionConfiguration E) : ℝ :=
  scatteringTrialFactor f z.2 ^ 2

theorem measurable_trialUpperPoissonWeight {f : E → ℝ} (hf : Measurable f) :
    Measurable (trialUpperPoissonWeight f) := by
  refine measurable_coherentPosition_of_sectors fun n ↦ ?_
  change Measurable (fun x : Fin n → E ↦ scatteringTrialFactor f x ^ 2)
  unfold scatteringTrialFactor scatteringTrialDeletedFactor
  exact (Finset.measurable_fun_prod _ fun p _ ↦
    hf.comp ((measurable_pi_apply p.1).sub (measurable_pi_apply p.2))).pow_const 2

omit [MeasurableSpace E] [MeasurableSub₂ E] in
theorem trialUpperPoissonWeight_mem_Icc {f : E → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (z : CoherentPositionConfiguration E) :
    trialUpperPoissonWeight f z ∈ Icc (0 : ℝ) 1 := by
  have h := scatteringTrialDeletedFactor_mem_Icc hf z.2 ∅
  exact ⟨sq_nonneg _, pow_le_one₀ h.1 h.2⟩

omit [MeasurableSpace E] [MeasurableSub₂ E] in
private theorem trialUpperScatteringFactor_split {f : E → ℝ} (heven : ∀ x, f (-x) = f x)
    {n : ℕ} (X : Fin (n + 1) → E) (i : Fin (n + 1)) :
    scatteringTrialFactor f X =
      scatteringTrialFactor f (X ∘ i.succAbove) * ∏ j : Fin n, f (X i - X (i.succAbove j)) := by
  classical
  have hUpdate := scatteringTrialFactor_update heven X i (X i)
  rw [Function.update_eq_self] at hUpdate
  have hImage : (Finset.univ.image i.succAboveEmb)ᶜ = {i} := by
    ext j
    simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    change j ∉ Set.range i.succAbove ↔ j = i
    simp
  have hDel := scatteringTrialFactor_comp_embedding_eq_deletedFactor heven X i.succAboveEmb
  rw [hImage] at hDel
  rw [hUpdate, ← hDel]
  congr 1
  symm
  refine Finset.prod_bij (fun j _ ↦ i.succAbove j) (fun j _ ↦ by simp [Fin.succAbove_ne]) ?_ ?_ ?_
  · intro a _ b _ h
    exact i.succAboveEmb.injective h
  · intro j hj
    have h : j ∈ Set.range i.succAbove := by
      rw [Fin.range_succAbove]
      simpa using (Finset.mem_erase.mp hj).1
    obtain ⟨k, hk⟩ := h
    exact ⟨k, Finset.mem_univ k, hk⟩
  · intro j _
    rfl

omit [MeasurableSpace E] [MeasurableSub₂ E] in
/-- Inserting a point adds exactly its pair factors with the original particles. -/
theorem trialUpperPoissonWeight_split {f : E → ℝ} (heven : ∀ x, f (-x) = f x)
    {n : ℕ} (X : Fin (n + 1) → E) (i : Fin (n + 1)) :
    trialUpperPoissonWeight f ⟨n + 1, X⟩ =
      trialUpperPoissonWeight f ⟨n, X ∘ i.succAbove⟩ *
        ∏ j : Fin n, f (X i - X (i.succAbove j)) ^ 2 := by
  change scatteringTrialFactor f X ^ 2 = _
  rw [trialUpperScatteringFactor_split heven X i, mul_pow, Finset.prod_pow]
  rfl

private theorem trialUpperPoisson_integrable {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] {g : A → ℝ} (hg : Measurable g) (hRange : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (hRange x).1]
      using (hRange x).2)

private theorem trialUpperPoisson_one_sub_prod {I : Type*} [Fintype I] {c : I → ℝ}
    (hc : ∀ i, c i ∈ Icc (0 : ℝ) 1) :
    1 - ∏ i, c i ≤ ∑ i, (1 - c i) := by
  classical
  suffices ∀ s : Finset I, 1 - ∏ i ∈ s, c i ≤ ∑ i ∈ s, (1 - c i) by exact this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hProd : ∏ j ∈ s, c j ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ ↦ (hc j).1) (fun j _ ↦ (hc j).2)
    calc
      _ = (1 - c i) + c i * (1 - ∏ j ∈ s, c j) := by ring
      _ ≤ (1 - c i) + (1 - ∏ j ∈ s, c j) :=
        add_le_add_right (mul_le_of_le_one_left (sub_nonneg.mpr hProd) (hc i).2) _
      _ ≤ _ := add_le_add_right ih _

/-- The ordered-pair deficit integrated against the candidate intensity. -/
def trialUpperPoissonPairDeficit (ν : Measure E) (f : E → ℝ) : ℝ :=
  ∫ q : E × E, (1 - f (q.1 - q.2) ^ 2) ∂ν.prod ν

private def trialUpperPoissonSector (ν : Measure E) (f : E → ℝ) (n : ℕ) : ℝ :=
  ∫ X : Fin n → E, trialUpperPoissonWeight f ⟨n, X⟩ ∂Measure.pi (fun _ ↦ ν)

private theorem trialUpperPoissonSector_bounds (ν : Measure E) [IsFiniteMeasure ν]
    {f : E → ℝ} (hf : Measurable f) (hRange : ∀ x, f x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    trialUpperPoissonSector ν f n ∈ Icc (0 : ℝ) (ν.real univ ^ n) := by
  refine ⟨integral_nonneg (fun x ↦ (trialUpperPoissonWeight_mem_Icc hRange ⟨n, x⟩).1), ?_⟩
  have hm := (measurable_trialUpperPoissonWeight hf).comp (measurable_coherentPosition_mk n)
  have h := integral_mono (trialUpperPoisson_integrable (μ := Measure.pi (fun _ : Fin n ↦ ν)) hm
    (fun x ↦ trialUpperPoissonWeight_mem_Icc hRange ⟨n, x⟩)) (integrable_const (1 : ℝ))
    (fun x ↦ (trialUpperPoissonWeight_mem_Icc hRange ⟨n, x⟩).2)
  simpa [trialUpperPoissonSector, integral_const, measureReal_def, Measure.pi_univ, ENNReal.toReal_pow]
    using h

omit [MeasurableSub₂ E] in
private theorem trialUpperPoissonSector_zero (ν : Measure E) [IsFiniteMeasure ν] (f : E → ℝ) :
    trialUpperPoissonSector ν f 0 = 1 := by
  have hPairs : scatteringTrialPairs (Fin 0) = ∅ := by
    ext p
    exact Fin.elim0 p.1
  simp [trialUpperPoissonSector, trialUpperPoissonWeight, scatteringTrialFactor,
    scatteringTrialDeletedFactor, hPairs, measureReal_def]

omit [MeasurableSub₂ E] in
private theorem trialUpperPoissonSector_one (ν : Measure E) [IsFiniteMeasure ν] (f : E → ℝ) :
    trialUpperPoissonSector ν f 1 = ν.real univ := by
  have hPairs : scatteringTrialPairs (Fin 1) = ∅ := by
    ext p
    have h₁ : p.1 = 0 := Subsingleton.elim _ _
    have h₂ : p.2 = 0 := Subsingleton.elim _ _
    simp [scatteringTrialPairs, h₁, h₂]
  simp [trialUpperPoissonSector, trialUpperPoissonWeight, scatteringTrialFactor,
    scatteringTrialDeletedFactor, hPairs, measureReal_def, Measure.pi_univ]

omit [NormedAddCommGroup E] [MeasurableSub₂ E] in
private theorem trialUpperPoisson_split_integral (ν : Measure E) [IsFiniteMeasure ν] {n : ℕ}
    (i : Fin (n + 1)) (g : E × (Fin n → E) → ℝ) :
    (∫ X : Fin (n + 1) → E, g (X i, X ∘ i.succAbove) ∂Measure.pi (fun _ ↦ ν)) =
      ∫ q, g q ∂ν.prod (Measure.pi (fun _ : Fin n ↦ ν)) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) i).integral_comp' g

private theorem trialUpperPoisson_pairDeficit_integral (ν : Measure E)
    [IsFiniteMeasure ν] {f : E → ℝ} (hf : Measurable f)
    (hRange : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    (∫ x, ∫ y, (1 - f (x - y) ^ 2) ∂ν ∂ν) = trialUpperPoissonPairDeficit ν f := by
  refine (integral_prod (fun q : E × E ↦ 1 - f (q.1 - q.2) ^ 2)
    (trialUpperPoisson_integrable (μ := ν.prod ν) ?_ ?_)).symm
  · exact measurable_const.sub ((hf.comp (measurable_fst.sub measurable_snd)).pow_const 2)
  · exact fun q ↦ ⟨sub_nonneg.mpr (pow_le_one₀ (hRange _).1 (hRange _).2),
      sub_le_self _ (sq_nonneg _)⟩

private theorem trialUpperPoissonSector_succ_loss (ν : Measure E) [IsFiniteMeasure ν]
    {f : E → ℝ} (hf : Measurable f) (hRange : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (heven : ∀ x, f (-x) = f x) (n : ℕ) :
    ν.real univ * trialUpperPoissonSector ν f (n + 1) -
      trialUpperPoissonSector ν f (n + 2) ≤
        (n + 1 : ℝ) * trialUpperPoissonPairDeficit ν f * trialUpperPoissonSector ν f n := by
  let P (m : ℕ) := Measure.pi (fun _ : Fin m ↦ ν)
  let wt (m : ℕ) (X : Fin m → E) := trialUpperPoissonWeight f ⟨m, X⟩
  let w (q : E × (Fin (n + 1) → E)) := wt (n + 1) q.2
  let wNew (q : E × (Fin (n + 1) → E)) :=
    w q * ∏ j : Fin (n + 1), f (q.1 - q.2 j) ^ 2
  let d (x y : E) := 1 - f (x - y) ^ 2
  let cost (j : Fin (n + 1)) (q : E × (Fin (n + 1) → E)) :=
    d q.1 (q.2 j) * wt n (q.2 ∘ j.succAbove)
  have hWt (m : ℕ) : Measurable (wt m) :=
    (measurable_trialUpperPoissonWeight hf).comp (measurable_coherentPosition_mk m)
  have hRangeWt (m : ℕ) (X : Fin m → E) : wt m X ∈ Icc (0 : ℝ) 1 :=
    trialUpperPoissonWeight_mem_Icc hRange ⟨m, X⟩
  have hSq (x : E) : f x ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, pow_le_one₀ (hRange x).1 (hRange x).2⟩
  have hD (x y : E) : d x y ∈ Icc (0 : ℝ) 1 := by
    exact ⟨sub_nonneg.mpr (hSq _).2, sub_le_self _ (hSq _).1⟩
  have hWi : Integrable w (ν.prod (P (n + 1))) :=
    trialUpperPoisson_integrable ((hWt _).comp measurable_snd) (fun q ↦ hRangeWt _ q.2)
  have hNewi : Integrable wNew (ν.prod (P (n + 1))) := by
    apply trialUpperPoisson_integrable
    · exact ((hWt _).comp measurable_snd).mul (Finset.measurable_fun_prod _ fun j _ ↦
        (hf.comp (measurable_fst.sub ((measurable_pi_apply j).comp measurable_snd))).pow_const 2)
    · intro q
      exact ⟨mul_nonneg (hRangeWt _ _).1 (Finset.prod_nonneg fun j _ ↦ (hSq _).1),
        (mul_le_of_le_one_right (hRangeWt _ _).1
          (Finset.prod_le_one₀ (fun j _ ↦ (hSq _).1) (fun j _ ↦ (hSq _).2))).trans
          (hRangeWt _ _).2⟩
  have hCostMeas (j : Fin (n + 1)) : Measurable (cost j) :=
    (measurable_const.sub ((hf.comp (measurable_fst.sub
      ((measurable_pi_apply j).comp measurable_snd))).pow_const 2)).mul
      ((hWt _).comp (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply (j.succAbove k)).comp measurable_snd))
  have hCosti (j : Fin (n + 1)) : Integrable (cost j) (ν.prod (P (n + 1))) :=
    trialUpperPoisson_integrable (hCostMeas j) (fun q ↦
      ⟨mul_nonneg (hD _ _).1 (hRangeWt _ _).1,
        (mul_le_of_le_one_right (hD _ _).1 (hRangeWt _ _).2).trans (hD _ _).2⟩)
  have hW : (∫ q, w q ∂ν.prod (P (n + 1))) = ν.real univ * trialUpperPoissonSector ν f (n + 1) := by
    simpa [w, wt, P, trialUpperPoissonSector] using
      (integral_prod_mul (μ := ν) (ν := P (n + 1)) (fun _ ↦ (1 : ℝ)) (wt (n + 1)))
  have hNew : (∫ q, wNew q ∂ν.prod (P (n + 1))) = trialUpperPoissonSector ν f (n + 2) := by
    rw [← trialUpperPoisson_split_integral ν 0 wNew]
    exact integral_congr_ae (Eventually.of_forall fun X ↦ (trialUpperPoissonWeight_split heven X 0).symm)
  have hPoint (q : E × (Fin (n + 1) → E)) : w q - wNew q ≤ ∑ j, cost j q := by
    change wt (n + 1) q.2 - wt (n + 1) q.2 * _ ≤ _
    rw [← mul_one_sub]
    calc
      _ ≤ wt (n + 1) q.2 * ∑ j, d q.1 (q.2 j) :=
        mul_le_mul_of_nonneg_left (trialUpperPoisson_one_sub_prod (fun j ↦ hSq _)) (hRangeWt _ _).1
      _ ≤ _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hDel : wt (n + 1) q.2 ≤ wt n (q.2 ∘ j.succAbove) := by
          change trialUpperPoissonWeight f ⟨n + 1, q.2⟩ ≤ _
          rw [trialUpperPoissonWeight_split heven _ j]
          exact mul_le_of_le_one_right (hRangeWt _ _).1
            (Finset.prod_le_one₀ (fun k _ ↦ (hSq _).1) (fun k _ ↦ (hSq _).2))
        simpa [cost, mul_comm] using mul_le_mul_of_nonneg_left hDel (hD q.1 (q.2 j)).1
  have hCost (j : Fin (n + 1)) : (∫ q, cost j q ∂ν.prod (P (n + 1))) =
      trialUpperPoissonPairDeficit ν f * trialUpperPoissonSector ν f n := by
    rw [integral_prod _ (hCosti j)]
    simp only [cost]
    have hSplit (x : E) :
        (∫ X : Fin (n + 1) → E, d x (X j) * wt n (X ∘ j.succAbove) ∂P (n + 1)) =
          (∫ y, d x y ∂ν) * (∫ X, wt n X ∂P n) :=
      (trialUpperPoisson_split_integral ν j (fun q ↦ d x q.1 * wt n q.2)).trans
        (integral_prod_mul (d x) (wt n))
    simp_rw [hSplit]
    change (∫ x, (∫ y, d x y ∂ν) * trialUpperPoissonSector ν f n ∂ν) = _
    rw [integral_mul_const, trialUpperPoisson_pairDeficit_integral ν hf hRange]
  have h := integral_mono (hWi.sub hNewi)
    (integrable_finsetSum Finset.univ (fun j _ ↦ hCosti j)) hPoint
  simp only [Pi.sub_apply, integral_sub hWi hNewi, integral_finsetSum Finset.univ (fun j _ ↦ hCosti j),
    hW, hNew, hCost, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at h
  exact h.trans_eq (by ring)


private theorem trialUpperPoisson_summable {a : ℕ → ℝ} {M : ℝ}
    (ha : ∀ n, a n ∈ Icc (0 : ℝ) (M ^ n)) (t : ℝ) (k : ℕ) :
    Summable fun n : ℕ ↦ t ^ n / n.factorial * a (n + k) := by
  have hSum := (Real.summable_pow_div_factorial (|t| * M)).mul_right (M ^ k)
  refine Summable.of_norm_bounded hSum fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n.factorial),
    abs_of_nonneg (ha (n + k)).1, mul_pow]
  calc
    _ ≤ |t| ^ n / n.factorial * (M ^ (n + k)) :=
      mul_le_mul_of_nonneg_left (ha (n + k)).2 (by positivity)
    _ = _ := by rw [pow_add]; ring

private theorem trialUpperPoisson_hasDerivAt_series {a : ℕ → ℝ} {M : ℝ}
    (ha : ∀ n, a n ∈ Icc (0 : ℝ) (M ^ n))
    {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt (fun s : ℝ ↦ ∑' n : ℕ, s ^ n / n.factorial * a n)
      (∑' n : ℕ, t ^ n / n.factorial * a (n + 1)) t := by
  let d (n : ℕ) (s : ℝ) := match n with
    | 0 => 0
    | n + 1 => s ^ n / n.factorial * a (n + 1)
  let u (n : ℕ) : ℝ := match n with
    | 0 => 0
    | n + 1 => (2 : ℝ) ^ n / n.factorial * a (n + 1)
  have hu : Summable u := (summable_nat_add_iff 1).mp
    (trialUpperPoisson_summable ha 2 1)
  have hDer (n : ℕ) (s : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ n / n.factorial * a n) (d n s) s := by
    cases n with
    | zero => simpa [d] using (hasDerivAt_const s (a 0))
    | succ n =>
      convert (((hasDerivAt_pow (n + 1) s).div_const (↑(n + 1).factorial : ℝ)).mul_const (a (n + 1))) using 1
      push_cast
      rw [Nat.factorial_succ]
      push_cast
      dsimp [d]
      have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      field_simp
  have hBound (n : ℕ) (s : ℝ) (hs : s ∈ Ioo (-2 : ℝ) 2) : ‖d n s‖ ≤ u n := by
    cases n with
    | zero => simp [d, u]
    | succ n =>
      have haS : |s| ≤ 2 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
      simp only [d, u, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_nonneg (ha (n + 1)).1, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n.factorial)]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg s) haS n) (by positivity))
        (ha (n + 1)).1
  have hDsum : Summable (fun n ↦ d n t) :=
    (summable_nat_add_iff 1).mp (trialUpperPoisson_summable ha t 1)
  have hDS : (∑' n, d n t) = ∑' n : ℕ, t ^ n / n.factorial * a (n + 1) := by
    rw [hDsum.tsum_eq_zero_add]
    simp [d]
  rw [← hDS]
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun n s _ ↦ hDer n s) hBound (show (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num)
    (by simpa using trialUpperPoisson_summable ha 0 0) ht

private theorem trialUpperPoisson_log_series {a : ℕ → ℝ} {M B : ℝ}
    (ha : ∀ n, a n ∈ Icc (0 : ℝ) (M ^ n))
    (h0 : a 0 = 1) (h1 : a 1 = M)
    (hloss : ∀ n : ℕ, M * a (n + 1) - a (n + 2) ≤ (n + 1 : ℝ) * B * a n) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      Real.exp (-(t ^ 2 * B / 2)) ≤
        Real.exp (-M * t) * ∑' n : ℕ, t ^ n / n.factorial * a n := by
  let term (k n : ℕ) (s : ℝ) := s ^ n / n.factorial * a (n + k)
  let P (s : ℝ) := ∑' n, term 0 n s
  let P' (s : ℝ) := ∑' n, term 1 n s
  let Z (s : ℝ) := Real.exp (-M * s) * P s
  have hS (k : ℕ) (s : ℝ) : Summable (fun n ↦ term k n s) :=
    trialUpperPoisson_summable ha s k
  have hT (s : ℝ) (hs : 0 ≤ s) (k n : ℕ) : 0 ≤ term k n s := by
    exact mul_nonneg (div_nonneg (pow_nonneg hs _) (by positivity)) (ha (n + k)).1
  have hPpos (s : ℝ) (hs : 0 ≤ s) : 0 < P s := by
    have h := (hS 0 s).le_tsum 0 (fun n _ ↦ hT s hs 0 n)
    have hZ : term 0 0 s = 1 := by simp [term, h0]
    rw [hZ] at h
    exact zero_lt_one.trans_le h
  have hZpos (s : ℝ) (hs : 0 ≤ s) : 0 < Z s :=
    mul_pos (Real.exp_pos _) (hPpos s hs)
  have hP0 : P 0 = 1 := by
    unfold P
    rw [(hS 0 0).tsum_eq_zero_add]
    simp [term, h0]
  have hDerP (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt P (P' s) s := by
    have hs' : s ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simpa [P, P', term] using trialUpperPoisson_hasDerivAt_series ha hs'
  have hDerZ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt Z (Real.exp (-M * s) * (P' s - M * P s)) s := by
    have hExp : HasDerivAt (fun t ↦ Real.exp (-M * t)) (-M * Real.exp (-M * s)) s := by
      simpa [mul_comm] using (((hasDerivAt_id s).const_mul (-M)).exp)
    convert hExp.mul (hDerP s hs) using 1
    ring
  have hLossSum (s : ℝ) (hs : 0 ≤ s) : M * P s - P' s ≤ s * B * P s := by
    let L (n : ℕ) := M * term 0 n s - term 1 n s
    let R (n : ℕ) := s * B * term 0 n s
    have hLS : Summable L := ((hS 0 s).mul_left M).sub (hS 1 s)
    have hRS : Summable R := (hS 0 s).mul_left (s * B)
    have h0L : L 0 = 0 := by simp [L, term, h0, h1]
    have hL : (∑' n, L n) = M * P s - P' s :=
      (((hS 0 s).hasSum.mul_left M).sub (hS 1 s).hasSum).tsum_eq
    have hR : (∑' n, R n) = s * B * P s := tsum_mul_left
    have hTerm (n : ℕ) : L (n + 1) ≤ R n := by
      have hN : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      have hNS : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos (n + 1)
      have h := mul_le_mul_of_nonneg_left (hloss n)
        (show 0 ≤ s ^ (n + 1) / ((n + 1).factorial : ℝ) by positivity)
      have hLeft : L (n + 1) =
          s ^ (n + 1) / ((n + 1).factorial : ℝ) * (M * a (n + 1) - a (n + 2)) := by
        dsimp [L, term]
        ring
      have hRight : R n =
          s ^ (n + 1) / ((n + 1).factorial : ℝ) * ((n + 1 : ℝ) * B * a n) := by
        dsimp [R, term]
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        field_simp
      rw [hLeft, hRight]
      exact h
    rw [← hL, ← hR, hLS.tsum_eq_zero_add, h0L, zero_add]
    exact Summable.tsum_le_tsum hTerm ((summable_nat_add_iff 1).mpr hLS) hRS
  let H (s : ℝ) := -(Real.log (Z s)) - s ^ 2 * B / 2
  have hHD (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt H ((M * P s - P' s) / P s - s * B) s := by
    have hLog := (hDerZ s hs).log (hZpos s hs.1).ne'
    have hQuad := (((hasDerivAt_pow 2 s).mul_const B).div_const 2)
    have hEq : -(Real.exp (-M * s) * (P' s - M * P s) / Z s) =
        (M * P s - P' s) / P s := by
      dsimp [Z]
      field_simp [(Real.exp_pos (-M * s)).ne', (hPpos s hs.1).ne']
      ring
    convert hLog.neg.sub hQuad using 1
    rw [hEq]
    norm_num
    ring
  have hAnti : AntitoneOn H (Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun s hs ↦ (hHD s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hHD s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hHD s ⟨hs.1.le, hs.2.le⟩).deriv]
      exact sub_nonpos.mpr ((div_le_iff₀ (hPpos s hs.1.le)).mpr (hLossSum s hs.1.le))
  have hH0 : H 0 = 0 := by simp [H, Z, hP0]
  intro t ht
  have h := hAnti (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) ht ht.1
  rw [hH0] at h
  have hLog : -(t ^ 2 * B / 2) ≤ Real.log (Z t) := by dsimp [H] at h; linarith
  have hResult := Real.exp_le_exp.mpr hLog
  rw [Real.exp_log (hZpos t ht.1)] at hResult
  simpa [Z, P, term] using hResult

/-- The Poisson mass of the squared scattering multiplier admits the
insertion bound with one half the ordered-pair deficit in its logarithm. -/
theorem trialUpperPoisson_normalization_lower (ν : Measure E) [IsFiniteMeasure ν]
    {f : E → ℝ} (hf : Measurable f) (hRange : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (heven : ∀ x, f (-x) = f x) :
    Real.exp (-(trialUpperPoissonPairDeficit ν f / 2)) ≤
      ∫ z, trialUpperPoissonWeight f z ∂coherentPoissonPosition ν := by
  let a := trialUpperPoissonSector ν f
  let M := ν.real univ
  have ha := trialUpperPoissonSector_bounds ν hf hRange
  have h := trialUpperPoisson_log_series (a := a) ha
    (trialUpperPoissonSector_zero ν f) (trialUpperPoissonSector_one ν f)
    (trialUpperPoissonSector_succ_loss ν hf hRange heven) 1 (by norm_num)
  simp only [one_pow, one_mul, mul_one] at h
  have hm := measurable_trialUpperPoissonWeight hf
  have hZ :
      (∫ z, trialUpperPoissonWeight f z ∂coherentPoissonPosition ν) =
        Real.exp (-M) * ∑' n : ℕ, 1 / n.factorial * a n := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun z ↦ (trialUpperPoissonWeight_mem_Icc hRange z).1)
      hm.aestronglyMeasurable, lintegral_coherentPoissonPosition ν hm.ennreal_ofReal]
    have hSector (n : ℕ) :
        (∫⁻ x : Fin n → E, ENNReal.ofReal (trialUpperPoissonWeight f ⟨n, x⟩)
          ∂Measure.pi (fun _ ↦ ν)) = ENNReal.ofReal (a n) := by
      exact (ofReal_integral_eq_lintegral_ofReal
        (trialUpperPoisson_integrable (hm.comp (measurable_coherentPosition_mk n))
          (fun x ↦ trialUpperPoissonWeight_mem_Icc hRange ⟨n, x⟩))
        (Eventually.of_forall fun x ↦ (trialUpperPoissonWeight_mem_Icc hRange ⟨n, x⟩).1)).symm
    have hNonneg (n : ℕ) : 0 ≤ (1 : ℝ) / n.factorial * a n :=
      mul_nonneg (by positivity) (ha n).1
    have hs : Summable (fun n : ℕ ↦ (1 : ℝ) / n.factorial * a n) := by
      simpa using trialUpperPoisson_summable ha 1 0
    have hTerm (n : ℕ) :
        coherentConfigurationWeight ν n * ENNReal.ofReal (a n) =
          ENNReal.ofReal (Real.exp (-M) * (1 / n.factorial * a n)) := by
      rw [coherentConfigurationWeight, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [M]
      ring
    simp_rw [hSector, hTerm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (Real.exp_pos _).le (hNonneg n))
      (hs.mul_left _), ENNReal.toReal_ofReal (tsum_nonneg fun n ↦
        mul_nonneg (Real.exp_pos _).le (hNonneg n)), tsum_mul_left]
  exact h.trans_eq hZ.symm


private def trialUpperPoissonPairTest (f : E → ℝ) (x : Fin 2 → E) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - f (x 0 - x 1) ^ 2)

private theorem measurable_trialUpperPoissonPairTest {f : E → ℝ} (hf : Measurable f) :
    Measurable (trialUpperPoissonPairTest f) :=
  (measurable_const.sub ((hf.comp ((measurable_pi_apply 0).sub (measurable_pi_apply 1))).pow_const 2)).ennreal_ofReal

/-- The ordered-pair deficit summed over distinct particle labels. -/
def trialUpperPoissonPairObservable (f : E → ℝ) (z : CoherentPositionConfiguration E) : ℝ≥0∞ :=
  coherentPositionFactorialObservable 2 (trialUpperPoissonPairTest f) z

private theorem trialUpperPoissonPairDeficit_ofReal_eq (ν : Measure E) [IsFiniteMeasure ν]
    {f : E → ℝ} (hf : Measurable f) (hRange : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (trialUpperPoissonPairDeficit ν f) =
      ∫⁻ z, trialUpperPoissonPairObservable f z ∂coherentPoissonPosition ν := by
  let g (q : E × E) := 1 - f (q.1 - q.2) ^ 2
  have hg : Measurable g :=
    measurable_const.sub ((hf.comp (measurable_fst.sub measurable_snd)).pow_const 2)
  have hG (q : E × E) : g q ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (pow_le_one₀ (hRange _).1 (hRange _).2), sub_le_self _ (sq_nonneg _)⟩
  unfold trialUpperPoissonPairObservable
  rw [trialUpperPoissonPairDeficit, ofReal_integral_eq_lintegral_ofReal
    (trialUpperPoisson_integrable (μ := ν.prod ν) hg hG)
    (Eventually.of_forall fun q ↦ (hG q).1),
    coherentPoissonPosition_factorial ν 2 (measurable_trialUpperPoissonPairTest hf)]
  exact (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ ν)).lintegral_map_equiv
    (fun q ↦ ENNReal.ofReal (g q)) (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ E)

omit [MeasurableSub₂ E] in
private theorem trialUpperPoissonPairDeficit_nonneg (ν : Measure E)
    {f : E → ℝ} (hRange : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    0 ≤ trialUpperPoissonPairDeficit ν f :=
  integral_nonneg fun q ↦ sub_nonneg.mpr (pow_le_one₀ (hRange (q.1 - q.2)).1 (hRange _).2)

variable {A : Type*} [MeasurableSpace A]

/-- Jensen's inequality lifts the conditional normalization bound
to a Poisson mixture with its actual factorial pair deficit. -/
theorem trialUpperPoissonBind_normalization_lower (ρ : Measure A) [IsProbabilityMeasure ρ]
    (ν : A → Measure E) [∀ a, IsFiniteMeasure (ν a)]
    (hMeasP : AEMeasurable (fun a ↦ coherentPoissonPosition (ν a)) ρ)
    {f : E → ℝ} (hf : Measurable f) (hRange : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (heven : ∀ x, f (-x) = f x)
    (hPair : (∫⁻ z, trialUpperPoissonPairObservable f z
      ∂ρ.bind (fun a ↦ coherentPoissonPosition (ν a))) ≠ ⊤) :
    let P (a : A) := coherentPoissonPosition (ν a)
    Real.exp (-((∫⁻ z, trialUpperPoissonPairObservable f z ∂ρ.bind P).toReal / 2)) ≤
      ∫ z, trialUpperPoissonWeight f z ∂ρ.bind P := by
  intro P
  let w := trialUpperPoissonWeight f
  let B (a : A) := trialUpperPoissonPairDeficit (ν a) f
  let p (a : A) := ∫⁻ z, trialUpperPoissonPairObservable f z ∂P a
  let Z (a : A) := ∫⁻ z, ENNReal.ofReal (w z) ∂P a
  have hObs : Measurable (trialUpperPoissonPairObservable f) :=
    measurable_coherentPositionFactorialObservable 2 (measurable_trialUpperPoissonPairTest hf)
  have hMeasp : AEMeasurable p ρ := (Measure.measurable_lintegral hObs).comp_aemeasurable hMeasP
  have hMeasw : Measurable w := measurable_trialUpperPoissonWeight hf
  have hMeasZ : AEMeasurable Z ρ :=
    (Measure.measurable_lintegral hMeasw.ennreal_ofReal).comp_aemeasurable hMeasP
  have hB (a : A) : ENNReal.ofReal (B a) = p a :=
    trialUpperPoissonPairDeficit_ofReal_eq (ν a) hf hRange
  have hB₀ (a : A) : 0 ≤ B a := trialUpperPoissonPairDeficit_nonneg (ν a) hRange
  have hBp (a : A) : (p a).toReal = B a := by
    rw [← hB, ENNReal.toReal_ofReal (hB₀ a)]
  have hMean : (∫⁻ a, p a ∂ρ) =
      ∫⁻ z, trialUpperPoissonPairObservable f z ∂ρ.bind P :=
    (Measure.lintegral_bind hMeasP hObs.aemeasurable).symm
  have hMeasB : AEMeasurable B ρ := by
    simpa only [hBp] using hMeasp.ennreal_toReal
  have hIntB : Integrable B ρ := by
    simpa only [hBp] using integrable_toReal_of_lintegral_ne_top hMeasp (hMean ▸ hPair)
  have hMeanB : (∫ a, B a ∂ρ) = (∫⁻ a, p a ∂ρ).toReal := by
    simp_rw [← hBp]
    exact integral_toReal hMeasp
      (Eventually.of_forall fun a ↦ (hB a ▸ ENNReal.ofReal_lt_top))
  have hZbound (a : A) : Z a ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ : CoherentPositionConfiguration E, 1 ∂P a :=
        lintegral_mono fun z ↦ by
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (trialUpperPoissonWeight_mem_Icc hRange z).2
      _ = 1 := by simp [P]
  have hEqZ (a : A) : (∫ z, w z ∂P a) = (Z a).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun z ↦ (trialUpperPoissonWeight_mem_Icc hRange z).1) hMeasw.aestronglyMeasurable
  have hPt (a : A) : Real.exp (-(B a / 2)) ≤ (Z a).toReal :=
    (trialUpperPoisson_normalization_lower (ν a) hf hRange heven).trans_eq (hEqZ a)
  have hEZ : Integrable (fun a ↦ Real.exp (-(B a / 2))) ρ :=
    Integrable.of_bound ((hMeasB.div_const 2).neg.exp.aestronglyMeasurable) 1
      (Eventually.of_forall fun a ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by linarith [hB₀ a]))
  have hIZ : Integrable (fun a ↦ (Z a).toReal) ρ :=
    Integrable.of_bound hMeasZ.ennreal_toReal.aestronglyMeasurable 1
      (Eventually.of_forall fun a ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hZbound a))
  have hJensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ mem_univ _) (hIntB.div_const (2 : ℝ)).neg hEZ
  change Real.exp (∫ a, -(B a / 2) ∂ρ) ≤ _ at hJensen
  rw [integral_neg, integral_div, hMeanB, hMean] at hJensen
  refine hJensen.trans ((integral_mono hEZ hIZ hPt).trans_eq ?_)
  rw [integral_toReal hMeasZ (Eventually.of_forall fun a ↦
    (hZbound a).trans_lt ENNReal.one_lt_top), integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun z ↦ (trialUpperPoissonWeight_mem_Icc hRange z).1) hMeasw.aestronglyMeasurable,
    Measure.lintegral_bind hMeasP hMeasw.ennreal_ofReal.aemeasurable]

/-- Normalization of the coherent-state mixture expressed directly
in terms of its factorial deficit. -/
theorem trialUpperPoissonMixture_normalization_lower (ρ : Measure A) [IsProbabilityMeasure ρ]
    (μ : Measure E) [SigmaFinite μ] {φ : A → E → ℂ}
    (hφ : Measurable (fun q : A × E ↦ φ q.1 q.2))
    (hφ₂ : ∀ a, Integrable (fun x ↦ ‖φ a x‖ ^ 2) μ)
    {f : E → ℝ} (hf : Measurable f) (hRange : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (heven : ∀ x, f (-x) = f x)
    (hPair : (∫⁻ z, trialUpperPoissonPairObservable f z ∂coherentPositionMixture ρ μ φ) ≠ ⊤) :
    Real.exp (-((∫⁻ z, trialUpperPoissonPairObservable f z
        ∂coherentPositionMixture ρ μ φ).toReal / 2)) ≤
      ∫ z, trialUpperPoissonWeight f z ∂coherentPositionMixture ρ μ φ := by
  let ν (a : A) := coherentIntensity μ (φ a)
  let (a : A) : IsFiniteMeasure (ν a) := isFiniteMeasure_coherentIntensity μ (φ a) (hφ₂ a)
  have hEq : (fun a ↦ coherentPoissonPosition (ν a)) =
      fun a ↦ Measure.sum fun n ↦ Measure.map (Sigma.mk n) (coherentSectorPosition μ (φ a) n) := by
    funext a
    exact (coherentPosition_born_eq μ (hφ.comp (measurable_prodMk_left (x := a))) (hφ₂ a)).symm
  have hP : Measurable (fun a ↦ coherentPoissonPosition (ν a)) := by
    rw [hEq]
    exact measurable_coherentPosition_born μ hφ
  rw [coherentPositionMixture_eq ρ μ hφ hφ₂] at hPair ⊢
  exact trialUpperPoissonBind_normalization_lower ρ ν hP.aemeasurable hf hRange heven hPair


/-- A cap on the two-point factorial density and the radial support
bound give the cubic-volume estimate for the mixed Poisson pair deficit. -/
theorem trialUpperPoissonMixture_periodic_pairDeficit_le (ρ : Measure A) [IsProbabilityMeasure ρ]
    (L : SideLength) {φ : A → Torus L → ℂ}
    (hφ : Measurable (fun q : A × Torus L ↦ φ q.1 q.2))
    (hφ₂ : ∀ a, Integrable (fun x ↦ ‖φ a x‖ ^ 2))
    {f : ℝ → ℝ} (hf : Measurable f) {R C : ℝ} (hR : 0 ≤ R)
    (hOne : ∀ r, R < r → f r = 1)
    (hDensity : ∀ x y,
      (∫⁻ a, ENNReal.ofReal (‖φ a x‖ ^ 2) * ENNReal.ofReal (‖φ a y‖ ^ 2) ∂ρ) ≤
        ENNReal.ofReal C) :
    (∫⁻ z, trialUpperPoissonPairObservable (scatteringTrialPeriodicPair L f) z
      ∂coherentPositionMixture ρ volume φ) ≤
        (volume : Measure (Torus L)) univ * ENNReal.ofReal C *
          ENNReal.ofReal (4 * Real.pi * R ^ 3) := by
  let K (x : Torus L) := ENNReal.ofReal (1 - scatteringTrialPeriodicPair L f x ^ 2)
  let d (x y : Torus L) :=
    ∫⁻ a, ENNReal.ofReal (‖φ a x‖ ^ 2) * ENNReal.ofReal (‖φ a y‖ ^ 2) ∂ρ
  let g (q : Torus L × Torus L) := d q.1 q.2 * K (q.1 - q.2)
  let μ : Measure (Torus L) := volume
  have hK : Measurable K :=
    (measurable_const.sub ((measurable_scatteringTrialPeriodicPair L hf).pow_const 2)).ennreal_ofReal
  have hD : Measurable (fun q : Torus L × Torus L ↦ d q.1 q.2) := by
    let ψ (q : (Torus L × Torus L) × A) :=
      ENNReal.ofReal (‖φ q.2 q.1.1‖ ^ 2) * ENNReal.ofReal (‖φ q.2 q.1.2‖ ^ 2)
    have hψ : Measurable ψ :=
      ((hφ.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).norm.pow_const 2
        ).ennreal_ofReal.mul
      ((hφ.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).norm.pow_const 2
        ).ennreal_ofReal
    exact hψ.lintegral_prod_right'
  have hg : Measurable g := hD.mul (hK.comp (measurable_fst.sub measurable_snd))
  have hPair :
      (∫⁻ z, trialUpperPoissonPairObservable (scatteringTrialPeriodicPair L f) z
        ∂coherentPositionMixture ρ μ φ) = ∫⁻ q, g q ∂μ.prod μ := by
    unfold trialUpperPoissonPairObservable
    rw [coherentPositionMixture_factorial_density ρ μ hφ hφ₂ 2
      (measurable_trialUpperPoissonPairTest (measurable_scatteringTrialPeriodicPair L hf))]
    simp only [Fin.prod_univ_two]
    exact (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μ)).lintegral_map_equiv g
      (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ Torus L) |>.symm
  have hRow (x : Torus L) :
      (∫⁻ y, K (x - y) ∂μ) ≤ ENNReal.ofReal (4 * Real.pi * R ^ 3) := by
    have hEven (y : Torus L) : K (x - y) = K (y - x) := by
      dsimp [K]
      rw [← neg_sub y x, scatteringTrialPeriodicPair_even]
    simpa only [hEven] using integral_scatteringTrialPeriodicPair_deficit_le L x hR hOne
  rw [show (volume : Measure (Torus L)) = μ from rfl, hPair, lintegral_prod _ hg.aemeasurable]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal C * ENNReal.ofReal (4 * Real.pi * R ^ 3) ∂μ := by
      refine lintegral_mono fun x ↦ ?_
      calc
        _ ≤ ∫⁻ y, ENNReal.ofReal C * K (x - y) ∂μ :=
          lintegral_mono fun y ↦ mul_le_mul' (hDensity x y) le_rfl
        _ = ENNReal.ofReal C * ∫⁻ y, K (x - y) ∂μ :=
          lintegral_const_mul _ (hK.comp (measurable_const.sub measurable_id))
        _ ≤ _ := mul_le_mul' le_rfl (hRow x)
    _ = _ := by rw [lintegral_const]; ac_rfl

/-- On the physical torus the logarithmic loss of a cutoff of radius
`R` costs at most `2π C V R³` for a two-point factorial density cap `C`. -/
theorem trialUpperPoissonMixture_neg_log_normalization_le (ρ : Measure A) [IsProbabilityMeasure ρ]
    (L : SideLength) {φ : A → Torus L → ℂ}
    (hφ : Measurable (fun q : A × Torus L ↦ φ q.1 q.2))
    (hφ₂ : ∀ a, Integrable (fun x ↦ ‖φ a x‖ ^ 2))
    {f : ℝ → ℝ} (hf : Measurable f) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hRange : ∀ r, 0 ≤ r → f r ∈ Icc (0 : ℝ) 1)
    (hOne : ∀ r, R < r → f r = 1)
    (hDensity : ∀ x y,
      (∫⁻ a, ENNReal.ofReal (‖φ a x‖ ^ 2) * ENNReal.ofReal (‖φ a y‖ ^ 2) ∂ρ) ≤
        ENNReal.ofReal C) :
    let Z := ∫ z, trialUpperPoissonWeight (scatteringTrialPeriodicPair L f) z
      ∂coherentPositionMixture ρ volume φ
    0 < Z ∧ -Real.log Z ≤ 2 * Real.pi * C * (volume : Measure (Torus L)).real univ * R ^ 3 := by
  let μ : Measure (Torus L) := volume
  let F := scatteringTrialPeriodicPair L f
  let D := ∫⁻ z, trialUpperPoissonPairObservable F z ∂coherentPositionMixture ρ μ φ
  let M := μ univ * ENNReal.ofReal C * ENNReal.ofReal (4 * Real.pi * R ^ 3)
  have hDM : D ≤ M :=
    trialUpperPoissonMixture_periodic_pairDeficit_le ρ L hφ hφ₂ hf hR hOne hDensity
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (measure_ne_top μ univ) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hLower := trialUpperPoissonMixture_normalization_lower ρ μ hφ hφ₂
    (measurable_scatteringTrialPeriodicPair L hf) (scatteringTrialPeriodicPair_mem_Icc L hRange)
    (scatteringTrialPeriodicPair_even L f) (ne_of_lt (hDM.trans_lt (lt_top_iff_ne_top.mpr hM)))
  have hZ : 0 < ∫ z, trialUpperPoissonWeight F z ∂coherentPositionMixture ρ μ φ :=
    (Real.exp_pos _).trans_le hLower
  have hLog := Real.log_le_log (Real.exp_pos _) hLower
  rw [Real.log_exp] at hLog
  have hReal := ENNReal.toReal_mono hM hDM
  simp only [M, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * Real.pi * R ^ 3)] at hReal
  change D.toReal ≤ μ.real univ * C * (4 * Real.pi * R ^ 3) at hReal
  change -(D.toReal / 2) ≤ Real.log
    (∫ z, trialUpperPoissonWeight F z ∂coherentPositionMixture ρ μ φ) at hLog
  change 0 < (∫ z, trialUpperPoissonWeight F z ∂coherentPositionMixture ρ μ φ) ∧ _
  refine ⟨hZ, ?_⟩
  nlinarith only [hReal, hLog]


local instance trialUpperPoissonOrbitalMeasurableSpace (L : SideLength) :
    MeasurableSpace (ScatteringTorusOrbital L) := borel _

local instance trialUpperPoissonOrbitalBorelSpace (L : SideLength) :
    BorelSpace (ScatteringTorusOrbital L) := ⟨rfl⟩

/-- The full massive Weyl state has the cubic logarithmic normalization
bound with its sharp displaced quartic density. The argument uses the
Poisson kernel conditional on the actual random Fourier orbital. -/
theorem weylDisplacedThermalPosition_neg_log_normalization_le (L : SideLength)
    {β m D : ℝ} (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D)
    {f : ℝ → ℝ} (hf : Measurable f) {R : ℝ} (hR : 0 ≤ R)
    (hRange : ∀ r, 0 ≤ r → f r ∈ Icc (0 : ℝ) 1)
    (hOne : ∀ r, R < r → f r = 1) :
    let Z := ∫ z, trialUpperPoissonWeight (scatteringTrialPeriodicPair L f) z
      ∂weylDisplacedThermalPosition L hβ hm D
    let b := massiveIdealBoxDensity L β m
    0 < Z ∧ -Real.log Z ≤ 2 * Real.pi * L.val ^ 3 * localScatteringPolynomial b (D + b) * R ^ 3 := by
  intro Z b
  let μ := weylDisplacedThermalPosition L hβ hm D
  let F := scatteringTrialPeriodicPair L f
  let K (x : Torus L) := ENNReal.ofReal (1 - F x ^ 2)
  let C := localScatteringPolynomial b (D + b)
  let B := ∫⁻ z, trialUpperPoissonPairObservable F z ∂μ
  let M := ENNReal.ofReal (L.val ^ 3) * ENNReal.ofReal C * ENNReal.ofReal (4 * Real.pi * R ^ 3)
  have hC : 0 ≤ C := by
    have hb : 0 ≤ b := scatteringTrialMassiveThermalDensity_nonneg L hβ hm
    change 0 ≤ localScatteringPolynomial b (D + b)
    rw [show localScatteringPolynomial b (D + b) = D ^ 2 + 4 * b * D + 2 * b ^ 2 by
      unfold localScatteringPolynomial; ring]
    positivity
  have hF : Measurable F := measurable_scatteringTrialPeriodicPair L hf
  have hK : Measurable K := (measurable_const.sub (hF.pow_const 2)).ennreal_ofReal
  have hMass : (∫⁻ x, K x) ≤ ENNReal.ofReal (4 * Real.pi * R ^ 3) := by
    simpa only [sub_zero] using integral_scatteringTrialPeriodicPair_deficit_le L 0 hR hOne
  have hBM : B ≤ M :=
    (weylDisplacedThermalPosition_pair_displacement_le L hβ hm hD hK).trans
      (mul_le_mul' le_rfl hMass)
  have hM : M ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  let ρ := scatteringMassiveCoherentModeLaw L β m
  let u (a : Mode → ℂ) := scatteringTorusShift L D + scatteringTorusOrbital L a
  let ν (a : Mode → ℂ) := coherentIntensity volume (u a)
  let (a : Mode → ℂ) : IsFiniteMeasure (ν a) :=
    isFiniteMeasure_coherentIntensity volume (u a)
      ((Lp.memLp (u a)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  have hMeasU : AEMeasurable u ρ :=
    (continuous_const.add continuous_id).measurable.comp_aemeasurable
      (aemeasurable_scatteringTorusOrbital L hβ hm)
  have hMeasP : AEMeasurable (fun a ↦ coherentPoissonPosition (ν a)) ρ :=
    (measurable_scatteringTorusCoxKernel L).comp_aemeasurable hMeasU
  have hBind : μ = ρ.bind (fun a ↦ coherentPoissonPosition (ν a)) :=
    weylDisplacedThermalPosition_eq_gaussianCox L hβ hm hD
  have hBfin : B ≠ ⊤ := ne_of_lt (hBM.trans_lt (lt_top_iff_ne_top.mpr hM))
  have hLower : Real.exp (-(B.toReal / 2)) ≤ Z := by
    change (∫⁻ z, trialUpperPoissonPairObservable F z ∂μ) ≠ ⊤ at hBfin
    change Real.exp (-((∫⁻ z, trialUpperPoissonPairObservable F z ∂μ).toReal / 2)) ≤
      ∫ z, trialUpperPoissonWeight F z ∂μ
    rw [hBind] at hBfin ⊢
    exact trialUpperPoissonBind_normalization_lower ρ ν hMeasP hF
      (scatteringTrialPeriodicPair_mem_Icc L hRange) (scatteringTrialPeriodicPair_even L f) hBfin
  have hZ := (Real.exp_pos _).trans_le hLower
  have hLog := Real.log_le_log (Real.exp_pos _) hLower
  rw [Real.log_exp] at hLog
  have hReal := ENNReal.toReal_mono hM hBM
  simp only [M, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    ENNReal.toReal_ofReal (pow_nonneg L.property.le 3),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * Real.pi * R ^ 3)] at hReal
  change 0 < Z ∧ -Real.log Z ≤ 2 * Real.pi * L.val ^ 3 * C * R ^ 3
  exact ⟨hZ, by nlinarith only [hReal, hLog]⟩


/-- The exact hard-sphere scattering cutoff has positive Weyl mass
and obeys the cubic logarithmic normalization bound. -/
theorem weylDisplacedThermalPosition_hardSphere_neg_log_normalization_le (L : SideLength)
    {β m D a R : ℝ} (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D)
    (ha : 0 < a) (haR : a < R) :
    let Z := ∫ z : CoherentPositionConfiguration (Torus L),
      scatteringTrialFactor (scatteringTrialPeriodicPair L (hardSphereScatteringProfile a R)) z.2 ^ 2
        ∂weylDisplacedThermalPosition L hβ hm D
    let b := massiveIdealBoxDensity L β m
    0 < Z ∧ -Real.log Z ≤ 2 * Real.pi * L.val ^ 3 * localScatteringPolynomial b (D + b) * R ^ 3 :=
  weylDisplacedThermalPosition_neg_log_normalization_le L hβ hm hD
    (continuous_hardSphereScatteringProfile ha haR).measurable (ha.trans haR).le
    (fun _ _ ↦ hardSphereScatteringProfile_interval ha haR)
    (fun _ ↦ hardSphereScatteringProfile_eq_one_of_outer_lt haR.le)

/-- The exact bounded-repulsion scattering cutoff has positive Weyl mass
and obeys the same cubic logarithmic normalization bound. -/
theorem weylDisplacedThermalPosition_bounded_neg_log_normalization_le (L : SideLength)
    {β m D R : ℝ} (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D)
    (v : BoundedRepulsion) (hR : v.range ≤ R) :
    let Z := ∫ z : CoherentPositionConfiguration (Torus L),
      scatteringTrialFactor (scatteringTrialPeriodicPair L (boundedScatteringRadialCutoff v.radialValue R)) z.2 ^ 2
        ∂weylDisplacedThermalPosition L hβ hm D
    let b := massiveIdealBoxDensity L β m
    0 < Z ∧ -Real.log Z ≤ 2 * Real.pi * L.val ^ 3 * localScatteringPolynomial b (D + b) * R ^ 3 := by
  obtain ⟨C, hC⟩ := v.bounded
  have hV (r : ℝ) : v.radialValue r ∈ Icc (0 : ℝ) C := ⟨v.nonnegative _, hC _⟩
  have hSupp (r : ℝ) (hr : v.range < r) := v.radialValue_eq_zero_of_range_lt hr
  exact weylDisplacedThermalPosition_neg_log_normalization_le L hβ hm hD
    (continuous_boundedScatteringRadialCutoff v.measurable_radialValue hV v.range_pos hSupp hR).measurable
    (v.range_pos.trans_le hR).le
    (fun _ ↦ boundedScatteringRadialCutoff_mem_Icc v.measurable_radialValue hV v.range_pos hSupp hR)
    (fun _ ↦ boundedScatteringRadialCutoff_eq_one)

end
end BoseEinstein

