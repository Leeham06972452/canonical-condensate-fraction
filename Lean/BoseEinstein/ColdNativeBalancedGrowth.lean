import BoseEinstein.GoodSiteWitnessSparsityProbability
import BoseEinstein.SparseSiteTorusEnvelope
import BoseEinstein.VacancyMeshGeometry

/-! # Physical torus growth for balanced fine-site witnesses -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness
open scoped Classical ENNReal

noncomputable section

/-- A physical torus ball induces a periodic cube in lattice units. -/
theorem periodicBox_of_torusDistance_torusMeshCenter_le (L : SideLength) {m : ℕ} (hm : 0 < m)
    (x : Torus L) (i : Child m) {R : ℝ} (hD : torusDistance L x (torusMeshCenter L i) ≤ R) :
    PeriodicBox m (fun j ↦ localTorusPositionLift L x j / torusMeshWidth L m - 1 / 2)
      (R / torusMeshWidth L m) (fun j ↦ (i j).val) := by
  intro j
  let r := torusMeshWidth L m
  let z := torusMeshCenter L i
  let X := localTorusPositionLift L x
  let u := torusLocalPosition L z x
  let d := r * ((i j).val + 1 / 2 : ℝ)
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr : 0 < r := div_pos L.property hmR
  have hWidth : r * (m : ℝ) = L.val := div_mul_cancel₀ _ hmR.ne'
  have hX : (X j : AddCircle L.val) = x j := congrFun (localTorusPositionProject_lift L x) j
  have hz : (d : AddCircle L.val) = z j := rfl
  have hu : (u j : AddCircle L.val) = x j - z j := centralCoordinate_projects L _
  have hzero : ((X j - d - u j : ℝ) : AddCircle L.val) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_sub, hX, hz, hu, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := L.val) (x := X j - d - u j)).mp hzero
  rw [zsmul_eq_mul] at hk
  have hCoord : |u j| ≤ R := by
    have h := abs_position_apply_le_norm u j
    rw [show ‖u‖ = torusDistance L z x from norm_torusLocalPosition L z x, torusDistance_comm L z x] at h
    exact h.trans hD
  refine ⟨k, (le_div_iff₀ hr).2 ?_⟩
  change |((i j).val : ℝ) + (k : ℝ) * (m : ℝ) - (X j / r - 1 / 2)| * r ≤ R
  have hEq : (((i j).val : ℝ) + (k : ℝ) * (m : ℝ) - (X j / r - 1 / 2)) * r = -u j := by
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hr.ne', add_mul, mul_assoc (k : ℝ), mul_comm (m : ℝ) r, hWidth]
    dsimp [d] at hk
    linarith only [hk]
  have hAbs := congrArg abs hEq
  rw [abs_mul, abs_of_pos hr, abs_neg] at hAbs
  exact hAbs.le.trans hCoord

/-- Each balanced list of witness sites satisfies the physical sparse-ball
bound used in the attractive-field pressure estimate. -/
theorem sparseTorusGrowth_of_balancedPeriodicSites (L : SideLength) {n N : ℕ}
    (hm : 0 < n * N) {K ν : ℝ} (V : Finset GoodSiteWitness.Position)
    (hV : BalancedPeriodicSites n N (4 * K / torusMeshWidth L (n * N)) ν V) :
    SparseTorusGrowth L
      (fun w : V ↦ torusMeshCenter L (fun j ↦ ⟨w.val j, hV.2.1 w.val w.property j⟩))
      (torusMeshWidth L (n * N)) K 54 ν := by
  intro x R hLo hHi
  let r := torusMeshWidth L (n * N)
  let c := fun j ↦ localTorusPositionLift L x j / r - 1 / 2
  let z (w : V) : Torus L := torusMeshCenter L (fun j ↦ ⟨w.val j, hV.2.1 w.val w.property j⟩)
  have hr : 0 < r := div_pos L.property (Nat.cast_pos.mpr hm)
  let A := (Finset.univ : Finset V).filter (fun w ↦ torusDistance L x (z w) ≤ R)
  let B := V.filter (PeriodicBox (n * N) c (R / r))
  have hCard : A.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro w hw
    obtain ⟨_, hw⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨w.property, periodicBox_of_torusDistance_torusMeshCenter_le L hm x _ hw⟩
  have hGrowth : (B.card : ℝ) ≤ 54 * (R / r) ^ ν :=
    hV.2.2.2.2 c (R / r) (by rwa [le_div_iff₀ hr, one_mul]) (div_le_div_of_nonneg_right hHi hr.le)
  have hE := ENNReal.ofReal_le_ofReal hGrowth
  rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by norm_num : 0 ≤ (54 : ℝ))] at hE
  exact (Nat.cast_le.mpr hCard).trans (by exact_mod_cast hE)

end
end BoseEinstein
