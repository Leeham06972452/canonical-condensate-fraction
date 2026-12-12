import BoseEinstein.CartesianCutWaveOperator
import BoseEinstein.SpatialWeylSectorColumns
import Mathlib.Data.Finset.Powerset

/-! # Summing the physical sharp-cut matrix kernel on exponential sectors -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace
open private cutBranchColumn from BoseEinstein.CanonicalTerminalOccupationProjection
open private sharpCube exteriorCube cutExteriorRank binomialSectorCoefficient exponentialBranchOutside
  measurePreserving_exponentialBranchOutside from BoseEinstein.CartesianCutExponentialBranch

noncomputable section

private def cutFactor (n k : ℕ) : ℂ := ((k.factorial : ℂ) * ((n-k).factorial : ℂ)) / (n.factorial : ℂ)

private theorem normSq_binomialSectorCoefficient (b : Box) (S : Finset (Fin b.particles)) :
    conj (binomialSectorCoefficient b S) * binomialSectorCoefficient b S =
      cutFactor b.particles S.card := by
  unfold binomialSectorCoefficient cutFactor
  rw [cutExteriorRank_eq, map_div₀, map_mul]
  simp only [Complex.conj_ofReal]
  rw [div_mul_div_comm]
  have hSq (n : ℕ) : (Real.sqrt (n.factorial : ℝ) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ) =
      (n.factorial : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    norm_cast
  rw [mul_mul_mul_comm, hSq, hSq, hSq]

private theorem choose_mul_cutFactor (n k : ℕ) (h : k ≤ n) :
    (n.choose k : ℂ) * cutFactor n k = 1 := by
  rw [cutFactor, ← mul_div_assoc, ← mul_assoc]
  rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial h]
  exact div_self (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

/-- The labelled branches of size `k` have total weight one with the
factorial normalization from the symmetric Fock sector. -/
theorem sum_cutFactor_mul (n : ℕ) (F : ℕ → ℂ) :
    (∑ S : Finset (Fin n), cutFactor n S.card * F S.card) = ∑ k ∈ Finset.range (n+1), F k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n+1))
    (fun S (_ : S ∈ (Finset.univ : Finset (Finset (Fin n)))) ↦ Finset.mem_range.mpr (by
      have hs : S.card ≤ Fintype.card (Fin n) := Finset.card_le_univ S
      rw [Fintype.card_fin] at hs
      omega)) (fun S ↦ cutFactor n S.card * F S.card)]
  apply Finset.sum_congr rfl
  intro k hk
  have he : (Finset.univ.filter (fun (S : Finset (Fin n)) ↦ S.card = k)) =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext S
    simp
  rw [he, Finset.sum_congr rfl (g := fun _ ↦ cutFactor n k * F k)
    (fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]), Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    choose_mul_cutFactor n k (by have := Finset.mem_range.mp hk; omega), one_mul]

variable (b : Box) (A : SideLength) (hAL : A.val ≤ b.side.val)
  {I J : Finset (Fin b.particles) → Type*} [∀ S, Countable (I S)]
  (BI : ∀ S, HilbertBasis (I S) ℂ (Lp ℂ 2 (cutInsideMeasure b S (sharpCube A))))
  (BO : ∀ S, HilbertBasis (J S) ℂ (Lp ℂ 2 (cutOutsideMeasure b S (sharpCube A))))

private abbrev purePeriodicWave (u : CartesianCutOrbital (cartesianTerminalCube b.side.val)) :
    ConfigurationL2 b :=
  cartesianTorusSectorEquiv b.side b.particles
    ((cartesianFockExponential (cartesianTerminalCube b.side.val) u).val b.particles)

private abbrev pureLocalSector (u : CartesianCutOrbital (cartesianTerminalCube b.side.val)) (k : ℕ) :
    CartesianCutFock (sharpCube A) :=
  lp.single 2 k ((cartesianHalfOpenExponential A
    (cartesianOrbitalRestrict (cartesianTerminalCube_subset_of_le hAL) u)).val k)

private abbrev pureExteriorSector (u : CartesianCutOrbital (cartesianTerminalCube b.side.val)) (p : ℕ) :
    CartesianCutSector (exteriorCube b A) p :=
  (cartesianFockExponential (exteriorCube b A)
    (cartesianOrbitalRestrict (show exteriorCube b A ⊆ _ from sdiff_subset) u)).val p

private theorem exteriorBranch_inner (S : Finset (Fin b.particles))
    (u v : CartesianCutOrbital (cartesianTerminalCube b.side.val)) :
    let O := cartesianOrbitalRestrict (show exteriorCube b A ⊆ _ from sdiff_subset)
    ⟪exponentialBranchOutside b A S (O u), exponentialBranchOutside b A S (O v)⟫_ℂ =
      ⟪pureExteriorSector b A u (cutExteriorRank b S), pureExteriorSector b A v (cutExteriorRank b S)⟫_ℂ := by
  intro O
  exact LinearIsometry.inner_map_map
    (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_exponentialBranchOutside b A S))
    (pureExteriorSector b A u (cutExteriorRank b S)) (pureExteriorSector b A v (cutExteriorRank b S))

private theorem tsum_hilbertBasis_repr_mul {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (B : HilbertBasis K ℂ H) (u v : H) (c : ℂ) :
    ∑' j, (conj (B.repr u j) * B.repr v j) * c = ⟪u, v⟫_ℂ * c := by
  rw [tsum_mul_right, ← B.repr.inner_map_map u v, lp.inner_eq_tsum]
  exact congrArg (fun x : ℂ ↦ x * c) (tsum_congr fun j ↦ by rw [RCLike.inner_apply, mul_comm])

include hAL in
private theorem sharpCut_branch_pureMatrix
    (M : CartesianCutFock (sharpCube A) →L[ℂ] CartesianCutFock (sharpCube A))
    (u v : CartesianCutOrbital (cartesianTerminalCube b.side.val)) (S : Finset (Fin b.particles)) :
    let hQ := measurableSet_localHalfOpenCube 0 A.val
    let hSub := localHalfOpenCube_subset_of_le hAL
    (∑' j, ⟪lp.single 2 S.card (cutBranchColumn b hQ hSub BO (purePeriodicWave b u) S j),
      M (lp.single 2 S.card (cutBranchColumn b hQ hSub BO (purePeriodicWave b v) S j))⟫_ℂ) =
    cutFactor b.particles S.card *
      (⟪pureExteriorSector b A u (b.particles-S.card), pureExteriorSector b A v (b.particles-S.card)⟫_ℂ *
        ⟪pureLocalSector b A hAL u S.card, M (pureLocalSector b A hAL v S.card)⟫_ℂ) := by
  intro hQ hSub
  let O := cartesianOrbitalRestrict (show exteriorCube b A ⊆ _ from sdiff_subset)
  let c := binomialSectorCoefficient b S
  let p := exponentialBranchOutside b A S (O u)
  let q := exponentialBranchOutside b A S (O v)
  let x := pureLocalSector b A hAL u S.card
  let y := pureLocalSector b A hAL v S.card
  let d := ⟪x, M y⟫_ℂ
  have hTerm (j : J S) :
      ⟪lp.single 2 S.card (cutBranchColumn b hQ hSub BO (purePeriodicWave b u) S j),
        M (lp.single 2 S.card (cutBranchColumn b hQ hSub BO (purePeriodicWave b v) S j))⟫_ℂ =
          (conj c * c) * ((conj ((BO S).repr p j) * (BO S).repr q j) * d) := by
    have hU := cutBranchColumn_exponentialBranch b A hAL BO S j u
    have hV := cutBranchColumn_exponentialBranch b A hAL BO S j v
    dsimp only at hU hV
    rw [hU, hV, lp.single_smul, lp.single_smul, map_smul, inner_smul_left, inner_smul_right,
      HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, map_mul]
    change _ = (conj c * c) * ((conj ⟪BO S j, p⟫_ℂ * ⟪BO S j, q⟫_ℂ) * d)
    unfold d x y c p q O
    ring
  simp_rw [hTerm]
  rw [tsum_mul_left, tsum_hilbertBasis_repr_mul, show conj c * c = _ from normSq_binomialSectorCoefficient b S]
  rw [← cutExteriorRank_eq b S, show ⟪p, q⟫_ℂ = _ from exteriorBranch_inner b A S u v]

/-- The exact sharp-cut operator on pure periodic sectors has one term
per local particle number, each weighted by the corresponding exterior overlap. -/
theorem cartesianCutWaveObservable_pureMatrix
    (M : CartesianCutFock (sharpCube A) →L[ℂ] CartesianCutFock (sharpCube A))
    (u v : CartesianCutOrbital (cartesianTerminalCube b.side.val)) :
    ⟪purePeriodicWave b u, cartesianCutWaveObservable b (measurableSet_localHalfOpenCube 0 A.val)
      (localHalfOpenCube_subset_of_le hAL) BI BO M (purePeriodicWave b v)⟫_ℂ =
    ∑ k ∈ Finset.range (b.particles+1),
      ⟪pureExteriorSector b A u (b.particles-k), pureExteriorSector b A v (b.particles-k)⟫_ℂ *
      ⟪pureLocalSector b A hAL u k, M (pureLocalSector b A hAL v k)⟫_ℂ := by
  rw [inner_cartesianCutWaveObservable]
  simp_rw [sharpCut_branch_pureMatrix b A hAL BO M u v]
  exact sum_cutFactor_mul b.particles (fun k ↦
    ⟪pureExteriorSector b A u (b.particles-k), pureExteriorSector b A v (b.particles-k)⟫_ℂ *
      ⟪pureLocalSector b A hAL u k, M (pureLocalSector b A hAL v k)⟫_ℂ)

end
end BoseEinstein
