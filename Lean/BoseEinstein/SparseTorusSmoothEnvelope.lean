import BoseEinstein.SparseSiteTorusEnvelope
import BoseEinstein.ColdCutProbeGradient
import OAI.Analysis.HardSphere.Cutoffs.ChordLift

/-! # A smooth majorant of the sparse exponential torus envelope -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.PeriodicCutoff
open scoped ENNReal

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Smooth periodic distance with a radius-`r` regularization at the center. -/
def sparseSmoothRadius (L : SideLength) (r : ℝ) (c x : Torus L) : ℝ :=
  Real.sqrt (r ^ 2 + ∑ j : Fin 3, chord L.val (x j - c j))

/-- A smooth majorant of the sparse exponential field. -/
def sparseSmoothEnvelope {ι : Type*} [Fintype ι] (L : SideLength) (r : ℝ)
    (z : ι → Torus L) (x : Torus L) : ℝ :=
  ∑ i, Real.exp (1 - sparseSmoothRadius L r (z i) x / r)

private theorem sparseSmoothRadius_nonneg (L : SideLength) (r : ℝ) (c x : Torus L) :
    0 ≤ sparseSmoothRadius L r c x := Real.sqrt_nonneg _

private theorem sparseSmoothRadius_sq (L : SideLength) (r : ℝ) (c x : Torus L) :
    sparseSmoothRadius L r c x ^ 2 = r ^ 2 + ∑ j : Fin 3, chord L.val (x j - c j) :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ chord_nonneg _ _))

private theorem torusDistance_sq_eq (L : SideLength) (c x : Torus L) :
    torusDistance L c x ^ 2 = ∑ j : Fin 3, dist (x j) (c j) ^ 2 := by
  unfold torusDistance
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [dist_comm]

/-- The smoothed distance differs from the true distance by at most the fine radius on the
side needed for the lower envelope bound. -/
theorem sparseSmoothRadius_le (L : SideLength) {r : ℝ} (hr : 0 ≤ r) (c x : Torus L) :
    sparseSmoothRadius L r c x ≤ torusDistance L c x + r := by
  have hd : 0 ≤ torusDistance L c x := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (sparseSmoothRadius_nonneg L r c x) (add_nonneg hd hr)).mp
  rw [sparseSmoothRadius_sq]
  have hQ : (∑ j : Fin 3, chord L.val (x j - c j)) ≤ torusDistance L c x ^ 2 := by
    rw [torusDistance_sq_eq]
    exact Finset.sum_le_sum fun j _ ↦ by simpa only [dist_eq_norm] using chord_le_norm_sq L.val (x j - c j)
  nlinarith only [hQ, mul_nonneg hd hr]

/-- The true periodic distance is bounded by a constant times the smoothed distance. -/
theorem torusDistance_le_sparseSmoothRadius (L : SideLength) (r : ℝ) (c x : Torus L) :
    torusDistance L c x ≤ (Real.pi / 2) * sparseSmoothRadius L r c x := by
  have hc := Real.pi_div_two_pos
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hc.le (sparseSmoothRadius_nonneg L r c x))).mp
  change (torusDistance L c x) ^ 2 ≤ ((Real.pi / 2) * sparseSmoothRadius L r c x) ^ 2
  rw [mul_pow, sparseSmoothRadius_sq, torusDistance_sq_eq]
  calc
    _ ≤ ∑ j : Fin 3, (Real.pi / 2) ^ 2 * chord L.val (x j - c j) :=
      Finset.sum_le_sum fun j _ ↦ by simpa only [dist_eq_norm] using norm_sq_le_chord L.val (x j - c j)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)

/-- The new envelope dominates the original one and is bounded by the same exponential
envelope at a uniformly larger fine scale. -/
theorem sparseSmoothEnvelope_bounds {ι : Type*} [Fintype ι] (L : SideLength)
    {r : ℝ} (hr : 0 < r) (z : ι → Torus L) (x : Torus L) :
    sparseTorusEnvelopeReal L r z x ≤ sparseSmoothEnvelope L r z x ∧
      sparseSmoothEnvelope L r z x ≤ Real.exp 1 * sparseTorusEnvelopeReal L ((Real.pi / 2) * r) z x := by
  constructor
  · unfold sparseTorusEnvelopeReal sparseSmoothEnvelope
    apply Finset.sum_le_sum
    intro i _
    apply Real.exp_le_exp.mpr
    have h := div_le_div_of_nonneg_right (sparseSmoothRadius_le L hr.le (z i) x) hr.le
    rw [add_div, div_self hr.ne'] at h
    rw [neg_div]
    linarith only [h]
  · unfold sparseTorusEnvelopeReal sparseSmoothEnvelope
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Real.exp_add, neg_div]
    apply Real.exp_le_exp.mpr
    have hD : torusDistance L (z i) x / ((Real.pi / 2) * r) ≤ sparseSmoothRadius L r (z i) x / r := by
      apply (div_le_iff₀ (mul_pos Real.pi_div_two_pos hr)).mpr
      calc
        _ ≤ (Real.pi / 2) * sparseSmoothRadius L r (z i) x := torusDistance_le_sparseSmoothRadius L r (z i) x
        _ = _ := by field_simp [hr.ne']
    linarith only [hD]

private def sparseSmoothRadiusSqLift (L : SideLength) (r : ℝ) (c : Torus L) (y : Fin 3 → ℝ) : ℝ :=
  r ^ 2 + ∑ j : Fin 3, chordLift L.val (y j - liftedCoordinate L (c j))

private theorem sparseSmoothRadius_lift (L : SideLength) (r : ℝ) (c : Torus L) (y : Fin 3 → ℝ) :
    coldProbeLift L (sparseSmoothRadius L r c) y = Real.sqrt (sparseSmoothRadiusSqLift L r c y) := by
  unfold coldProbeLift sparseSmoothRadius sparseSmoothRadiusSqLift
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  have h : ((liftedCoordinate L (c j) : ℝ) : AddCircle L.val) = c j := AddCircle.coe_equivIco
  have hsub := AddCircle.coe_sub (p := L.val) (y j) (liftedCoordinate L (c j))
  rw [h] at hsub
  change chord L.val ((y j : AddCircle L.val) - c j) = _
  rw [← hsub, chord_coe]

private theorem sparseSmoothRadiusSqLift_pos (L : SideLength) {r : ℝ} (hr : 0 < r)
    (c : Torus L) (y : Fin 3 → ℝ) : 0 < sparseSmoothRadiusSqLift L r c y :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem contDiff_sparseSmoothRadiusSqLift (L : SideLength) (r : ℝ) (c : Torus L) :
    ContDiff ℝ smoothOrder (sparseSmoothRadiusSqLift L r c) := by
  unfold sparseSmoothRadiusSqLift
  refine contDiff_const.add (ContDiff.sum fun j _ ↦ ?_)
  exact (chordLift_smooth L.val).comp ((contDiff_apply ℝ ℝ j).sub contDiff_const)

theorem contDiff_sparseSmoothRadius (L : SideLength) {r : ℝ} (hr : 0 < r) (c : Torus L) :
    ContDiff ℝ smoothOrder (coldProbeLift L (sparseSmoothRadius L r c)) := by
  rw [funext (sparseSmoothRadius_lift L r c)]
  exact (contDiff_sparseSmoothRadiusSqLift L r c).sqrt fun y ↦ (sparseSmoothRadiusSqLift_pos L hr c y).ne'

theorem continuous_sparseSmoothEnvelope {ι : Type*} [Fintype ι] (L : SideLength) (r : ℝ)
    (z : ι → Torus L) : Continuous (sparseSmoothEnvelope L r z) := by
  unfold sparseSmoothEnvelope sparseSmoothRadius
  refine continuous_finsetSum _ fun i _ ↦ ?_
  apply Real.continuous_exp.comp
  refine continuous_const.sub (((continuous_const.add (continuous_finsetSum _ fun j _ ↦ ?_)).sqrt).div_const r)
  exact (chord_continuous L.val).comp ((continuous_apply j).sub continuous_const)

theorem contDiff_sparseSmoothEnvelope {ι : Type*} [Fintype ι] (L : SideLength) {r : ℝ} (hr : 0 < r)
    (z : ι → Torus L) : ContDiff ℝ smoothOrder (coldProbeLift L (sparseSmoothEnvelope L r z)) := by
  change ContDiff ℝ smoothOrder (fun y ↦ ∑ i, Real.exp (1 - coldProbeLift L (sparseSmoothRadius L r (z i)) y / r))
  exact ContDiff.sum fun i _ ↦ (contDiff_const.sub ((contDiff_sparseSmoothRadius L hr (z i)).div_const r)).exp

private theorem fderiv_sparseSmoothRadiusSqLift_apply (L : SideLength) (r : ℝ) (c : Torus L)
    (y : Fin 3 → ℝ) (j : Fin 3) :
    fderiv ℝ (sparseSmoothRadiusSqLift L r c) y (Pi.single j 1) =
      deriv (chordLift L.val) (y j - liftedCoordinate L (c j)) := by
  let Q (i : Fin 3) (v : Fin 3 → ℝ) := chordLift L.val (v i - liftedCoordinate L (c i))
  let P (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let d (i : Fin 3) := deriv (chordLift L.val) (y i - liftedCoordinate L (c i))
  have hQ (i : Fin 3) : HasFDerivAt (Q i) (d i • P i) y := by
    have h := ((chordLift_smooth L.val).differentiable (by simp) (y i - liftedCoordinate L (c i))).hasDerivAt
    exact h.comp_hasFDerivAt y ((P i).hasFDerivAt.sub_const (liftedCoordinate L (c i)))
  have h := ((HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hQ i)).const_add (r ^ 2)).fderiv
  change fderiv ℝ (sparseSmoothRadiusSqLift L r c) y = ∑ i, d i • P i at h
  rw [h]
  simp only [sum_apply, smul_apply, P, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [d]
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private theorem sq_fderiv_sparseSmoothRadius_le_one (L : SideLength) {r : ℝ} (hr : 0 < r)
    (c : Torus L) (y : Fin 3 → ℝ) (j : Fin 3) :
    (fderiv ℝ (coldProbeLift L (sparseSmoothRadius L r c)) y (Pi.single j 1)) ^ 2 ≤ 1 := by
  let Q := sparseSmoothRadiusSqLift L r c
  have hQ := sparseSmoothRadiusSqLift_pos L hr c y
  have h := (((contDiff_sparseSmoothRadiusSqLift L r c).differentiable (by simp) y).hasFDerivAt.sqrt hQ.ne').fderiv
  rw [funext (sparseSmoothRadius_lift L r c), h, smul_apply, smul_eq_mul, fderiv_sparseSmoothRadiusSqLift_apply]
  let d := deriv (chordLift L.val) (y j - liftedCoordinate L (c j))
  change (1 / (2 * Real.sqrt (Q y)) * d) ^ 2 ≤ 1
  rw [one_div_mul_eq_div, div_pow, div_le_one₀ (sq_pos_of_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hQ))),
    mul_pow, Real.sq_sqrt hQ.le, show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hd : d ^ 2 ≤ 4 * chordLift L.val (y j - liftedCoordinate L (c j)) :=
    chordLift_derivative_sq_le L.val _
  refine hd.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply le_trans _ (le_add_of_nonneg_left (sq_nonneg r))
  exact Finset.single_le_sum (f := fun i : Fin 3 ↦ chordLift L.val (y i - liftedCoordinate L (c i)))
    (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)

private theorem abs_fderiv_sparseSmoothEnvelope_le {ι : Type*} [Fintype ι] (L : SideLength)
    {r : ℝ} (hr : 0 < r) (z : ι → Torus L) (y : Fin 3 → ℝ) (j : Fin 3) :
    |fderiv ℝ (coldProbeLift L (sparseSmoothEnvelope L r z)) y (Pi.single j 1)| ≤
      coldProbeLift L (sparseSmoothEnvelope L r z) y / r := by
  let Q (i : ι) := coldProbeLift L (sparseSmoothRadius L r (z i))
  let D (i : ι) := fderiv ℝ (Q i) y
  let F (i : ι) (v : Fin 3 → ℝ) := Real.exp (1 - Q i v / r)
  have hF (i : ι) : HasFDerivAt (F i) (-(F i y / r) • D i) y := by
    have hQ : HasFDerivAt (Q i) (D i) y :=
      ((contDiff_sparseSmoothRadius L hr (z i)).differentiable (by simp) y).hasFDerivAt
    have hE := (((hasDerivAt_id (Q i y)).div_const r).const_sub 1).exp.comp_hasFDerivAt y hQ
    have hCoef : Real.exp (1 - id (Q i y) / r) * -(1 / r) = -(F i y / r) := by
      dsimp only [F, id_eq]
      ring
    rw [hCoef] at hE
    exact hE
  have h := (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hF i)).fderiv
  change fderiv ℝ (coldProbeLift L (sparseSmoothEnvelope L r z)) y = ∑ i, -(F i y / r) • D i at h
  rw [h]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  change |∑ i, -(F i y / r) * D i (Pi.single j 1)| ≤ (∑ i, F i y) / r
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hD : |D i (Pi.single j 1)| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs, one_pow]
    exact sq_fderiv_sparseSmoothRadius_le_one L hr (z i) y j
  rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg (Real.exp_nonneg _) hr.le)]
  exact mul_le_of_le_one_right (div_nonneg (Real.exp_nonneg _) hr.le) hD

theorem sparseSmoothEnvelope_pos {ι : Type*} [Fintype ι] [Nonempty ι] (L : SideLength) (r : ℝ)
    (z : ι → Torus L) (x : Torus L) : 0 < sparseSmoothEnvelope L r z x :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Square-root probe for the smooth majorant, normalized by a uniform bound on the field. -/
def sparseSmoothEnvelopeCutoff {ι : Type*} [Fintype ι] (L : SideLength) (r : ℝ)
    (z : ι → Torus L) (C : ℝ) (x : Torus L) : ℝ :=
  Real.sqrt (sparseSmoothEnvelope L r z x / C)

theorem continuous_sparseSmoothEnvelopeCutoff {ι : Type*} [Fintype ι] (L : SideLength) (r : ℝ)
    (z : ι → Torus L) (C : ℝ) : Continuous (sparseSmoothEnvelopeCutoff L r z C) :=
  ((continuous_sparseSmoothEnvelope L r z).div_const C).sqrt

theorem contDiff_sparseSmoothEnvelopeCutoff {ι : Type*} [Fintype ι] [Nonempty ι] (L : SideLength)
    {r : ℝ} (hr : 0 < r) (z : ι → Torus L) {C : ℝ} (hC : 0 < C) :
    ContDiff ℝ smoothOrder (coldProbeLift L (sparseSmoothEnvelopeCutoff L r z C)) := by
  change ContDiff ℝ smoothOrder (fun y ↦ Real.sqrt (coldProbeLift L (sparseSmoothEnvelope L r z) y / C))
  exact ((contDiff_sparseSmoothEnvelope L hr z).div_const C).sqrt fun y ↦
    (div_pos (sparseSmoothEnvelope_pos L r z _) hC).ne'

theorem sparseSmoothEnvelopeCutoff_sq {ι : Type*} [Fintype ι] (L : SideLength) (r : ℝ)
    (z : ι → Torus L) {C : ℝ} (hC : 0 ≤ C) (x : Torus L) :
    sparseSmoothEnvelopeCutoff L r z C x ^ 2 = sparseSmoothEnvelope L r z x / C :=
  Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _) hC)

theorem sparseSmoothEnvelopeCutoff_mem_Icc {ι : Type*} [Fintype ι] (L : SideLength) (r : ℝ)
    (z : ι → Torus L) {C : ℝ} (hC : 0 < C) (hCap : ∀ x, sparseSmoothEnvelope L r z x ≤ C)
    (x : Torus L) : sparseSmoothEnvelopeCutoff L r z C x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  exact (Real.sqrt_le_sqrt ((div_le_one₀ hC).mpr (hCap x))).trans_eq Real.sqrt_one

set_option maxHeartbeats 1000000 in
/-- The smooth envelope can be used in the cut-tilt product rule with a gradient cap uniform
in the torus side and number of centers. -/
theorem sum_coldProbePartial_sparseSmoothEnvelopeCutoff_sq_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : SideLength) {r : ℝ} (hr : 0 < r) (z : ι → Torus L) {C : ℝ} (hC : 0 < C)
    (hCap : ∀ x, sparseSmoothEnvelope L r z x ≤ C) (x : Torus L) :
    (∑ j : Fin 3, coldProbePartial L (sparseSmoothEnvelopeCutoff L r z C) j x ^ 2) ≤ 3 / (4 * r ^ 2) := by
  let E := coldProbeLift L (sparseSmoothEnvelope L r z)
  let y (j : Fin 3) := liftedCoordinate L (x j)
  let a := Real.sqrt (E y / C)
  have hy : 0 < E y / C := div_pos (sparseSmoothEnvelope_pos L r z _) hC
  have ha : 0 < a := Real.sqrt_pos.mpr hy
  have haCap : a ≤ 1 := (sparseSmoothEnvelopeCutoff_mem_Icc L r z hC hCap _).2
  have hSq : a ^ 2 = E y / C := Real.sq_sqrt hy.le
  have hScale : E y = C * a ^ 2 := by rw [hSq, mul_comm C, div_mul_cancel₀ _ hC.ne']
  have hLift : coldProbeLift L (sparseSmoothEnvelopeCutoff L r z C) = fun u ↦ Real.sqrt (E u / C) := rfl
  have hDiff : HasFDerivAt E (fderiv ℝ E y) y :=
    ((contDiff_sparseSmoothEnvelope L hr z).differentiable (by simp) y).hasFDerivAt
  have hScalar : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u / C)) ((1 / (2 * a)) * (1 / C)) (E y) := by
    have h := ((hasDerivAt_id (E y)).div_const C).sqrt hy.ne'
    change HasDerivAt (fun u : ℝ ↦ Real.sqrt (u / C)) ((1 / C) / (2 * a)) (E y) at h
    rwa [show (1 / C) / (2 * a) = (1 / (2 * a)) * (1 / C) by ring] at h
  have hDer := (hScalar.comp_hasFDerivAt y hDiff).fderiv
  change fderiv ℝ (fun u ↦ Real.sqrt (E u / C)) y = _ at hDer
  have hOne (j : Fin 3) : |coldProbePartial L (sparseSmoothEnvelopeCutoff L r z C) j x| ≤ 1 / (2 * r) := by
    change |fderiv ℝ (coldProbeLift L (sparseSmoothEnvelopeCutoff L r z C)) y (Pi.single j 1)| ≤ _
    rw [hLift, hDer, smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ 1 / (2 * a)) (by positivity : 0 ≤ 1 / C))]
    have hD : |fderiv ℝ E y (Pi.single j 1)| ≤ E y / r := abs_fderiv_sparseSmoothEnvelope_le L hr z y j
    calc
      _ ≤ (1 / (2 * a) * (1 / C)) * (E y / r) := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = a / (2 * r) := by rw [hScale]; field_simp [ha.ne', hC.ne', hr.ne']
      _ ≤ _ := div_le_div_of_nonneg_right haCap (by positivity)
  calc
    _ ≤ ∑ _ : Fin 3, (1 / (2 * r)) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hOne j) 2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- Widening the fine scale in the growth estimate charges exactly its radius ratio to the
growth exponent. -/
theorem SparseTorusGrowth.expandFineScale {ι : Type*} [Fintype ι] {L : SideLength}
    {z : ι → Torus L} {r R K : ℝ} (hr : 0 < r) (hrR : r ≤ R) {C : ℝ≥0∞} {ν : ℝ}
    (h : SparseTorusGrowth L z r K C ν) :
    SparseTorusGrowth L z R K (C * ENNReal.ofReal ((R / r) ^ ν)) ν := by
  intro x s hRs hK
  refine (h x s (hrR.trans hRs) hK).trans_eq ?_
  rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg (hr.le.trans hrR) hr.le) _),
    ← Real.mul_rpow (div_nonneg (hr.le.trans hrR) hr.le) (div_nonneg (hr.le.trans (hrR.trans hRs)) (hr.le.trans hrR))]
  congr 3
  field_simp [(hr.trans_le hrR).ne']

/-- A growth estimate at the original fine scale supplies the uniform normalized cutoff cap
after broadening the radius by `π / 2`. -/
theorem exists_sparseSmoothEnvelopeUniformCap {ι : Type*} [Fintype ι] (L : SideLength)
    (z : ι → Torus L) {r K : ℝ} (hr : 0 < r) (hRK : (Real.pi / 2) * r ≤ K)
    (hSide : 4 * K < L.val) {A : ℝ≥0∞} (hA : A ≠ ∞) {ν : ℝ} (hGrowth : SparseTorusGrowth L z r K A ν) :
    ∃ C : ℝ, 0 < C ∧ (∀ x, sparseTorusEnvelopeReal L ((Real.pi / 2) * r) z x ≤ C / Real.exp 1) ∧
      C = 1 + Real.exp 1 * (sparseTorusEnvelopeWeight *
        ((A * ENNReal.ofReal ((Real.pi / 2) ^ ν)) * ENNReal.ofReal (2 ^ ν))).toReal := by
  let R := (Real.pi / 2) * r
  let B := sparseTorusEnvelopeWeight * ((A * ENNReal.ofReal ((Real.pi / 2) ^ ν)) * ENNReal.ofReal (2 ^ ν))
  have hc : 1 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hrR : r ≤ R := le_mul_of_one_le_left hr.le hc
  have hGrow := hGrowth.expandFineScale hr hrR
  have hRatio : R / r = Real.pi / 2 := by dsimp only [R]; rw [mul_div_cancel_right₀ _ hr.ne']
  rw [hRatio] at hGrow
  have hB : ∀ x, sparseTorusEnvelope L R z x ≤ B :=
    (sparseTorusEnvelope_bounds L z (hr.trans_le hrR) hRK hSide hGrow).1
  have hFinite : B ≠ ∞ := ENNReal.mul_ne_top sparseTorusEnvelopeWeight_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  refine ⟨1 + Real.exp 1 * B.toReal, by positivity, fun x ↦ ?_, rfl⟩
  have hX := ENNReal.toReal_mono hFinite (hB x)
  have hNonneg : 0 ≤ sparseTorusEnvelopeReal L R z x := Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
  rw [sparseTorusEnvelope_eq_ofReal, ENNReal.toReal_ofReal hNonneg] at hX
  apply hX.trans
  apply (le_div_iff₀ (Real.exp_pos 1)).mpr
  linarith

end
end BoseEinstein
