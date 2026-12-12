import BoseEinstein.CanonicalTerminalNeumannFockProjection

/-! # A number and kinetic bound for physical sharp-cut Fock mass loss -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal InnerProductSpace
open private cutInsideReindex cutBranchColumn hasSum_cutBranchColumn_norm_sq
  summable_cartesianCutBranchExpectation from BoseEinstein.CanonicalTerminalOccupationProjection
open private finite_cutNeumannCell finite_cutNeumannInside finite_cutNeumannOutside
  from BoseEinstein.CanonicalTerminalNeumannColumns
open private cartesianNeumannFockProjection_single from BoseEinstein.CanonicalTerminalNeumannFockProjection

noncomputable section

variable (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) (P N : ℕ)

theorem cartesianNeumannFockProjection_adjoint :
    (cartesianNeumannFockProjection o l P N).adjoint = cartesianNeumannFockProjection o l P N := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  simp only [cartesianNeumannFockProjection, star_sum, ContinuousLinearMap.star_eq_adjoint,
    InnerProductSpace.adjoint_rankOne]

include hl

private theorem cartesianNeumannFockProjection_fixes (n : ℕ) (hn : n ≤ P) (k : Fin n × Fin 3 → ℕ)
    (hk : k ≤ fun _ ↦ N) :
    cartesianNeumannFockProjection o l P N (lp.single 2 n (cartesianNeumannSectorMode o l n k)) =
      lp.single 2 n (cartesianNeumannSectorMode o l n k) := by
  rw [cartesianNeumannFockProjection_single, ite_eq_left hn]
  congr 1
  have hO := orthonormal_iff_ite.mp (orthonormal_cartesianNeumannSectorMode o hl n)
  simp only [hO]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  · exact fun h ↦ (h (Finset.mem_Iic.mpr hk)).elim

theorem cartesianNeumannFockProjection_idempotent (x : CartesianCutFock (localHalfOpenCube o l)) :
    cartesianNeumannFockProjection o l P N (cartesianNeumannFockProjection o l P N x) =
      cartesianNeumannFockProjection o l P N x := by
  let Q := cartesianNeumannFockProjection o l P N
  have hQ : Q x = ∑ n ∈ Finset.Iic P, ∑ k ∈ Finset.Iic (fun _ : Fin n × Fin 3 ↦ N),
      let w : CartesianCutFock (localHalfOpenCube o l) := lp.single 2 n (cartesianNeumannSectorMode o l n k)
      ⟪w, x⟫_ℂ • w := by simp only [Q, cartesianNeumannFockProjection, sum_apply, InnerProductSpace.rankOne_apply]
  change Q (Q x) = Q x
  rw [hQ]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun k hk ↦
    congrArg (⟪(lp.single 2 n (cartesianNeumannSectorMode o l n k) : CartesianCutFock (localHalfOpenCube o l)), x⟫_ℂ • ·)
      (cartesianNeumannFockProjection_fixes o hl P N n (Finset.mem_Iic.mp hn) k (Finset.mem_Iic.mp hk))

set_option maxHeartbeats 900000 in
theorem cartesianNeumannFockProjection_complement_inner (x : CartesianCutFock (localHalfOpenCube o l)) :
    (⟪x, (ContinuousLinearMap.id ℂ (CartesianCutFock (localHalfOpenCube o l)) -
      cartesianNeumannFockProjection o l P N) x⟫_ℂ).re =
      ‖x - cartesianNeumannFockProjection o l P N x‖ ^ 2 := by
  let Q := cartesianNeumannFockProjection o l P N
  have hAdj : Q.adjoint = Q := cartesianNeumannFockProjection_adjoint o P N
  have hZero : ⟪Q x, x - Q x⟫_ℂ = 0 := by
    have hQQ : Q (Q x) = Q x := cartesianNeumannFockProjection_idempotent o hl P N x
    have hSub : Q (x - Q x) = 0 := by rw [map_sub, hQQ, sub_self]
    calc
      _ = ⟪Q.adjoint x, x - Q x⟫_ℂ := by rw [hAdj]
      _ = ⟪x, Q (x - Q x)⟫_ℂ := Q.adjoint_inner_left _ _
      _ = 0 := by rw [hSub, inner_zero_right]
  change (⟪x, x - Q x⟫_ℂ).re = _
  have hInner : ⟪x - Q x, x - Q x⟫_ℂ = ⟪x, x - Q x⟫_ℂ := by
    rw [inner_sub_left, hZero, sub_zero]
  rw [← hInner]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (x - Q x)

variable (b : Box) (hSub : localHalfOpenCube o l ⊆ localHalfOpenCube 0 b.side.val)
  {J : Finset (Fin b.particles) → Type*}

set_option maxHeartbeats 1100000 in
/-- The sharp-cut state's lost weight under the common finite Neumann cutoff
is bounded by the position number tail and the localized weak kinetic
energy divided by the Neumann spectral threshold. -/
theorem cartesianCutWaveExpectation_neumannDefect_le
    (B : ∀ S, HilbertBasis (J S) ℂ (Lp ℂ 2 (cutOutsideMeasure b S (localHalfOpenCube o l))))
    {v : Interaction} {u : Jet b} (hu : u ∈ formDomain b v) :
    (cartesianCutWaveExpectation b (measurableSet_localHalfOpenCube o l) hSub B u.1
      (ContinuousLinearMap.id ℂ _ - cartesianNeumannFockProjection o l P N)).re ≤
      (∑ S : Finset (Fin b.particles), if P < S.card then
        ‖localCubeCutRestrict b S (measurableSet_localHalfOpenCube o l) hSub u.1‖ ^ 2 else 0) +
      (∑ p : Direction b, ∫ X in {X | localTorusPositionLift b.side (X p.1) ∈ localHalfOpenCube o l},
        ‖u.2 p X‖ ^ 2) / (Real.pi * ((N + 1 : ℕ) : ℝ) / l) ^ 2 := by
  let Q := localHalfOpenCube o l
  let hQ := measurableSet_localHalfOpenCube o l
  let A (S : Finset (Fin b.particles)) := physicalCutNeumannBasis b S o hl
  let M := (ContinuousLinearMap.id ℂ (CartesianCutFock Q) - cartesianNeumannFockProjection o l P N)
  let C (S : Finset (Fin b.particles)) (j : J S) := cutBranchColumn b hQ hSub B u.1 S j
  let W (S : Finset (Fin b.particles)) (j : J S) : CartesianCutFock Q := lp.single 2 S.card (C S j)
  let E := Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ M).restrictScalars ℝ)
  let K (S : Finset (Fin b.particles)) :=
    ∑ p : LocalCubeDirection b S, ‖(localCubeCutRestrictJet b S hQ hSub u).2 p‖ ^ 2
  let m := (Real.pi * ((N + 1 : ℕ) : ℝ) / l) ^ 2
  have hm : 0 < m := by dsimp [m]; positivity
  have hSum S : Summable (fun j ↦ vectorExpectation (W S j)) :=
    summable_cartesianCutBranchExpectation b hQ hSub A B u.1 S
  change E (∑ S : Finset (Fin b.particles), ∑' j, vectorExpectation (W S j)) ≤ _
  rw [map_sum, ← sum_norm_localCubeCutRestrictJet_derivative_sq b hQ hSub u]
  change (∑ S : Finset (Fin b.particles), E (∑' j, vectorExpectation (W S j))) ≤
    (∑ S : Finset (Fin b.particles), if P < S.card then
      ‖localCubeCutRestrict b S hQ hSub u.1‖ ^ 2 else 0) + (∑ S, K S) / m
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S _
  rw [E.map_tsum (hSum S)]
  have hEval (j : J S) : E (vectorExpectation (W S j)) =
      ‖W S j - cartesianNeumannFockProjection o l P N (W S j)‖ ^ 2 :=
    cartesianNeumannFockProjection_complement_inner o hl P N (W S j)
  simp_rw [hEval]
  let R := cutInsideReindex b S Q
  let F := physicalCutColumn b S hQ hSub (B S) u
  have hW (j : J S) : W S j = lp.single 2 S.card (R (F j)) := rfl
  have hProj (j : J S) : cartesianNeumannFockProjection o l P N (W S j) =
      if S.card ≤ P then lp.single 2 S.card (R (∑ k ∈ physicalCutNeumannWindow b S N,
        ⟪physicalCutNeumannMode b S o l k, F j⟫_ℂ • physicalCutNeumannMode b S o l k)) else 0 := by
    rw [hW]
    exact cartesianNeumannFockProjection_cutColumn b S o l hSub (B S) P N u j
  by_cases hS : S.card ≤ P
  · simp only [hProj, ite_eq_left hS, ite_eq_right (not_lt_of_ge hS), zero_add]
    have hNorm (j : J S) :
        ‖W S j - lp.single 2 S.card (R (∑ k ∈ physicalCutNeumannWindow b S N,
          ⟪physicalCutNeumannMode b S o l k, F j⟫_ℂ • physicalCutNeumannMode b S o l k))‖ ^ 2 =
        ‖F j - ∑ k ∈ physicalCutNeumannWindow b S N,
          ⟪physicalCutNeumannMode b S o l k, F j⟫_ℂ • physicalCutNeumannMode b S o l k‖ ^ 2 := by
      let L := lp.singleContinuousLinearMap ℂ (CartesianCutSector Q) 2 S.card
      rw [hW]
      change ‖L (R (F j)) - L (R _)‖ ^ 2 = _
      rw [← map_sub, ← map_sub, lp.singleContinuousLinearMap_apply, lp.norm_single (by norm_num), R.norm_map]
    simp_rw [hNorm]
    exact physicalCutNeumann_omittedMass_le b S o hl hSub (B S) N hu
  · simp only [hProj, ite_eq_right hS, sub_zero, ite_eq_left (lt_of_not_ge hS)]
    have hNorm (j : J S) : ‖W S j‖ ^ 2 = ‖C S j‖ ^ 2 := by
      change ‖lp.single 2 S.card (C S j)‖ ^ 2 = _
      rw [lp.norm_single (by norm_num)]
    have hMass : (∑' j, ‖C S j‖ ^ 2) = ‖localCubeCutRestrict b S hQ hSub u.1‖ ^ 2 :=
      (hasSum_cutBranchColumn_norm_sq b hQ hSub A B u.1 S).tsum_eq
    simp_rw [hNorm, hMass]
    exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hm.le)

end
end BoseEinstein
