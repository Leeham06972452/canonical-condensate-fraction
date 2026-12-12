import BoseEinstein.CanonicalTerminalColumnKinetic

/-! # Omitted local modes in the sharp-cut spectator columns -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace
open private cutInsideMeasure_eq_pi from BoseEinstein.CanonicalTerminalOccupationProjection

noncomputable section

private theorem localBasisOmittedMass_eq_norm_sq {K E : Type*} [DecidableEq K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : HilbertBasis K ℂ E)
    (T : Finset K) (z : E) :
    (∑' k, if k ∈ T then 0 else ‖⟪A k, z⟫_ℂ‖ ^ 2) =
      ‖z - ∑ k ∈ T, ⟪A k, z⟫_ℂ • A k‖ ^ 2 := by
  classical
  let w := z - ∑ k ∈ T, ⟪A k, z⟫_ℂ • A k
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (A.repr w)
  rw [A.repr.norm_map] at h
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, HilbertBasis.repr_apply_apply] at h
  refine (h.congr_fun fun k ↦ ?_).tsum_eq
  symm
  change ‖⟪A k, z - ∑ q ∈ T, ⟪A q, z⟫_ℂ • A q⟫_ℂ‖ ^ 2 = _
  by_cases hk : k ∈ T
  · rw [inner_sub_right, A.orthonormal.inner_right_sum (fun q ↦ ⟪A q, z⟫_ℂ) hk]
    simp [hk]
  · have hz : ⟪A k, ∑ q ∈ T, ⟪A q, z⟫_ℂ • A q⟫_ℂ = 0 := by
      rw [inner_sum]
      apply Finset.sum_eq_zero
      intro q hq
      rw [inner_smul_right, A.orthonormal.inner_eq_zero (ne_of_mem_of_not_mem hq hk).symm,
        mul_zero]
    rw [inner_sub_right, hz, sub_zero, ite_eq_right hk]

section Cut

variable (b : Box) (S : Finset (Fin b.particles)) {Q : Set (Fin 3 → ℝ)}
  [IsFiniteMeasure ((volume : Measure (Fin 3 → ℝ)).restrict Q)]

private instance finite_cutInsideMeasureTail : IsFiniteMeasure (cutInsideMeasure b S Q) := by
  rw [cutInsideMeasure_eq_pi]
  infer_instance

private instance finite_cutOutsideMeasureTail : IsFiniteMeasure (cutOutsideMeasure b S Q) := by
  unfold cutOutsideMeasure
  infer_instance

variable (hQ : MeasurableSet Q) (hSub : Q ⊆ localHalfOpenCube 0 b.side.val)
  {K J : Type*} (A : HilbertBasis K ℂ (Lp ℂ 2 (cutInsideMeasure b S Q)))
  (B : HilbertBasis J ℂ (Lp ℂ 2 (cutOutsideMeasure b S Q)))

/-- The individual column in a sharp-cut branch of a physical wave. -/
def physicalCutColumn (u : Jet b) (j : J) : Lp ℂ 2 (cutInsideMeasure b S Q) :=
  localExchangeOutputColumn (μ := cutInsideMeasure b S Q) (ν := cutOutsideMeasure b S Q)
    (localCubeCutRestrict b S hQ hSub u.1) (B j)

set_option maxHeartbeats 500000 in
/-- Removing a finite set of local modes costs at most the local squared
gradient divided by the spectral threshold on the omitted modes. The cost
is the sum of the squared lost norms of the actual spectator columns. -/
theorem physicalCutColumn_omittedMass_le (T : Finset K) (e : K → ℝ) {M : ℝ}
    (hM : 0 < M) (he : ∀ k ∉ T, M ≤ e k)
    (hBound : ∀ (D : Finset K) (f : LocalCubeInside b S → ℂ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      (∑ k ∈ D, e k * ‖∫ x, conj (A k x) * f x ∂cutInsideMeasure b S Q‖ ^ 2) ≤
        ∑ p : LocalCubeDirection b S,
          ∫ x, ‖fderiv ℝ f x (Pi.single p.1 (Pi.single p.2 1))‖ ^ 2 ∂cutInsideMeasure b S Q)
    {v : Interaction} {u : Jet b} (hu : u ∈ formDomain b v) :
    (∑' j, ‖physicalCutColumn b S hQ hSub B u j -
      ∑ k ∈ T, ⟪A k, physicalCutColumn b S hQ hSub B u j⟫_ℂ • A k‖ ^ 2) ≤
      (∑ p : LocalCubeDirection b S, ‖(localCubeCutRestrictJet b S hQ hSub u).2 p‖ ^ 2) / M := by
  classical
  let C := physicalCutColumn b S hQ hSub B u
  let a (j : J) (k : K) := ‖⟪A k, C j⟫_ℂ‖ ^ 2
  let r (j : J) (k : K) := if k ∈ T then 0 else a j k
  let G := ∑ p : LocalCubeDirection b S, ‖(localCubeCutRestrictJet b S hQ hSub u).2 p‖ ^ 2
  have ha (j : J) : Summable (a j) := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (A.repr (C j))
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, HilbertBasis.repr_apply_apply] using h.summable
  have hr (j : J) : Summable (r j) := by
    have heq : r j = ((↑T : Set K)ᶜ).indicator (a j) := by
      funext k
      by_cases hk : k ∈ T <;> simp [r, indicator, hk]
    rw [heq]
    exact (ha j).indicator _
  have hr0 (j : J) (k : K) : 0 ≤ r j k := by
    by_cases hk : k ∈ T <;> simp [r, a, hk]
  have hfinite (U : Finset J) (D : Finset K) :
      (∑ k ∈ D, ∑ j ∈ U, r j k) ≤ G / M := by
    let D' := D \ T
    have hform : (∑' j, ∑ k ∈ D', e k * a j k) ≤ G :=
      cutBranch_columnsQuadraticForm_le_of_mem_formDomain b S A D' e hQ hSub B (hBound D') hu
    have hSummable : Summable (fun j ↦ ∑ k ∈ D', e k * a j k) := by
      apply summable_sum
      intro k _
      exact ((hasSum_localExchangeOutputColumn_test_sq
        (μ := cutInsideMeasure b S Q) (ν := cutOutsideMeasure b S Q) B
        (localCubeCutRestrict b S hQ hSub u.1) (A k)).summable.mul_left (e k))
    have hCoeff (j : J) : 0 ≤ ∑ k ∈ D', e k * a j k :=
      Finset.sum_nonneg fun k hk ↦
        mul_nonneg (hM.le.trans (he k (Finset.mem_sdiff.mp hk).2)) (sq_nonneg _)
    apply (le_div_iff₀ hM).2
    calc
      (∑ k ∈ D, ∑ j ∈ U, r j k) * M = ∑ j ∈ U, ∑ k ∈ D', M * a j k := by
        rw [Finset.sum_comm, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
        have hD' : D' = D.filter (· ∉ T) := by ext k; simp [D']
        rw [hD', Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k ∈ T <;> simp [r, hk, mul_comm]
      _ ≤ ∑ j ∈ U, ∑ k ∈ D', e k * a j k := by
        exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_right (he k (Finset.mem_sdiff.mp hk).2) (sq_nonneg _)
      _ ≤ G := (hSummable.sum_le_tsum U fun j _ ↦ hCoeff j).trans hform
  change (∑' j, ‖C j - ∑ k ∈ T, ⟪A k, C j⟫_ℂ • A k‖ ^ 2) ≤ G / M
  simp_rw [← localBasisOmittedMass_eq_norm_sq A T]
  apply Real.tsum_le_of_sum_le (fun j ↦ tsum_nonneg (hr0 j))
  intro U
  change (∑ j ∈ U, ∑' k, r j k) ≤ G / M
  rw [← Summable.tsum_finsetSum (fun j _ ↦ hr j)]
  exact Real.tsum_le_of_sum_le
    (fun k ↦ Finset.sum_nonneg fun j _ ↦ hr0 j k)
    (hfinite U)

end Cut
end
end BoseEinstein
