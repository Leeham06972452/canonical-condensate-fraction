import BoseEinstein.ScatteringTrialPositionTruncation
import BoseEinstein.ScatteringTrialFiniteThermalPosition
import BoseEinstein.ScatteringTrialProjectedForms

/-!
# Particle-sector weights of the finite Weyl Gibbs state
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped InnerProductSpace ComplexConjugate BigOperators ENNReal
open private unique_occupation_of_excited displacedThermalEigenbasis_apply_eq_zero
  from BoseEinstein.ScatteringTrialProjectedForms
open private truncatedThermalOccupationCounts_apply from BoseEinstein.DisplacedThermalModeTruncation
open private scatteringFiniteMassiveModeWeight_mem_Ioo from BoseEinstein.ScatteringTrialFiniteThermalPosition

noncomputable section

/-- Coefficient of the displaced basis column at a number occupation.
The unchanged excited occupation labels the only nonzero slice. -/
theorem displacedThermalEigenbasis_apply_split
    (U : OccupationAmplitudes ℕ ≃ₗᵢ[ℂ] OccupationAmplitudes ℕ) (x y : ℕ × ExcitedOccupation) :
    displacedThermalEigenbasis U x y =
      if y.2 = x.2 then U (lp.single 2 x.1 1) y.1 else 0 := by
  classical
  by_cases h : y.2 = x.2
  · have hSlice : occupationWaveSlice (lp.single 2 x 1 : OccupationAmplitudes (ℕ × ExcitedOccupation))
        x.2 = lp.single 2 x.1 1 := by
      apply lp.ext
      funext i
      rcases x with ⟨j, ex⟩
      simp [lp.single_apply, Pi.single_apply]
    rw [ite_eq_left h, displacedThermalEigenbasis_apply,
      ← occupationWaveSlice_apply _ y.2 y.1, occupationWaveSlice_unitaryLift, h, hSlice]
  · rw [ite_eq_right h, displacedThermalEigenbasis_apply_eq_zero U x y h]

private theorem oneModeWeyl_zero_apply (u : OneModeFock) : oneModeWeyl 0 u = u := by
  unfold oneModeWeyl
  rw [weylDisplacement_zero]

private theorem thermalMode_diagonal_sum {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (U : OneModeFock ≃ₗᵢ[ℂ] OneModeFock) (i : ℕ) :
    HasSum (fun j ↦ (1 - q) * q ^ j * ‖U (lp.single 2 j 1) i‖ ^ 2)
      (U (scatteringModeThermalOperator hq hq₁ (U.symm (lp.single 2 i 1))) i).re := by
  classical
  let x := U.symm (lp.single 2 i 1)
  let T := scatteringModeThermalOperator hq hq₁
  have h := lp.hasSum_inner (𝕜 := ℂ) x (T x)
  have hE : ⟪x, T x⟫_ℂ = U (T x) i := by
    rw [← U.inner_map_map, show U x = lp.single 2 i (1 : ℂ) from U.apply_symm_apply _,
      lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
  have hCoord (j : ℕ) : ‖x j‖ = ‖U (lp.single 2 j 1) i‖ := by
    have hEQ := U.inner_map_map (lp.single 2 j (1 : ℂ)) x
    rw [show U x = lp.single 2 i (1 : ℂ) from U.apply_symm_apply _,
      ← inner_conj_symm (U (lp.single 2 j 1)), lp.inner_single_left, lp.inner_single_left,
      RCLike.inner_apply, RCLike.inner_apply, map_one, mul_one, mul_one] at hEQ
    exact (congrArg norm hEQ).symm.trans (Complex.norm_conj _)
  rw [hE] at h
  refine (h.mapL Complex.reCLM).congr_fun (fun j ↦ ?_)
  change _ = (⟪x j, T x j⟫_ℂ : ℂ).re
  rw [show T x j = ((1 - q) * q ^ j : ℝ) * x j from
    diagonalLp_apply_apply _ _ _ _ _, RCLike.inner_apply]
  let z : ℂ := x j
  let P := (1 - q) * q ^ j
  change P * ‖U (lp.single 2 j 1) i‖ ^ 2 = (((P : ℂ) * z) * conj z).re
  have hSquare : (((P : ℂ) * z) * conj z).re = P * ‖z‖ ^ 2 := by
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  exact (congrArg (fun r : ℝ ↦ P * r ^ 2) (hCoord j).symm).trans hSquare.symm

private theorem finiteModeCount_injective {A : Finset Mode} {n : ℕ} :
    Function.Injective (scatteringFiniteModeCount (A := A) (n := n)) := by
  intro a b h
  apply Subtype.ext
  have hCounts : a.val.counts = b.val.counts := by
    ext k
    by_cases hk : k ∈ A
    · exact congrFun h ⟨k, hk⟩
    · rw [Finsupp.notMem_support_iff.mp (fun hm ↦ hk (a.property hm)),
        Finsupp.notMem_support_iff.mp (fun hm ↦ hk (b.property hm))]
  rcases a with ⟨⟨a, ha⟩, _⟩
  rcases b with ⟨⟨b, hb⟩, _⟩
  change a = b at hCounts
  subst b
  rfl

private theorem finiteModeExcitedCounts_eq {A : Finset Mode} {n : ℕ}
    (a b : ScatteringFiniteModeOccupation A n)
    (h : ∀ k : A, k.val ≠ 0 → scatteringFiniteModeCount a k = scatteringFiniteModeCount b k) :
    a = b := by
  apply Subtype.ext
  apply unique_occupation_of_excited n
  ext k
  let e (a : ScatteringFiniteModeOccupation A n) := grandOccupationZeroModeEquiv ⟨n, a.val⟩
  change (e a).2 k = (e b).2 k
  rw [← displacedThermalOccupationCounts_excited, ← displacedThermalOccupationCounts_excited]
  have hE (a : ScatteringFiniteModeOccupation A n) :
      displacedThermalOccupationCounts (e a) k.val = a.val.counts k.val := by
    unfold displacedThermalOccupationCounts e
    rw [Equiv.symm_apply_apply]
    rfl
  rw [hE a, hE b]
  by_cases hk : k.val ∈ A
  · exact h ⟨k.val, hk⟩ k.property
  · rw [Finsupp.notMem_support_iff.mp (fun hm ↦ hk (a.property hm)),
      Finsupp.notMem_support_iff.mp (fun hm ↦ hk (b.property hm))]

/-- The finite matrix is diagonal within each fixed number sector
when only the constant mode is displaced. -/
theorem scatteringFiniteMassiveThermalEntry_eq_zero_of_ne (L : SideLength)
    {A : Finset Mode} {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (D : ℝ) {n : ℕ}
    (a b : ScatteringFiniteModeOccupation A n) (hab : a ≠ b) :
    scatteringFiniteThermalEntry
      (fun k : A ↦ (scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k.val).1)
      (fun k : A ↦ (scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k.val).2)
      (scatteringFiniteThermalDisplacement L A D) (scatteringFiniteModeCount a)
      (scatteringFiniteModeCount b) = 0 := by
  classical
  have hDiff : ∃ k : A, k.val ≠ 0 ∧ scatteringFiniteModeCount a k ≠ scatteringFiniteModeCount b k := by
    by_contra! h
    exact hab (finiteModeExcitedCounts_eq a b h)
  obtain ⟨k, hk, hCount⟩ := hDiff
  unfold scatteringFiniteThermalEntry
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  rw [scatteringFiniteThermalDisplacement, ite_eq_right hk, oneModeWeyl_zero_apply]
  have hInv (y : OneModeFock) : (oneModeWeyl 0).symm y = y := by
    apply (oneModeWeyl 0).injective
    rw [LinearIsometryEquiv.apply_symm_apply, oneModeWeyl_zero_apply]
  rw [hInv, scatteringModeThermalOperator, diagonalLp_apply_apply, lp.single_apply_ne _ _ _ hCount,
    mul_zero]

private theorem finiteSectorOccupationCounts (A : Finset Mode) {n : ℕ}
    (a : ScatteringFiniteModeOccupation A n) (j : ℕ) (k : A) (hk : k.val ≠ 0) :
    displacedThermalOccupationCounts (j, (grandOccupationZeroModeEquiv ⟨n, a.val⟩).2) k.val =
      scatteringFiniteModeCount a k := by
  let k' : {l : Mode // l ≠ 0} := ⟨k.val, hk⟩
  let y := grandOccupationZeroModeEquiv ⟨n, a.val⟩
  have hy : displacedThermalOccupationCounts y k'.val = scatteringFiniteModeCount a k := by
    unfold displacedThermalOccupationCounts y
    rw [Equiv.symm_apply_apply]
    rfl
  change displacedThermalOccupationCounts (j, y.2) k'.val = _
  rw [displacedThermalOccupationCounts_excited, ← displacedThermalOccupationCounts_excited y, hy]

theorem truncateDisplacedOccupation_eq_of_finiteSector (A : Finset Mode) (hA : (0 : Mode) ∈ A)
    {n : ℕ} (a : ScatteringFiniteModeOccupation A n) (j : ℕ) :
    truncateDisplacedOccupation A (j, (grandOccupationZeroModeEquiv ⟨n, a.val⟩).2) =
      (j, (grandOccupationZeroModeEquiv ⟨n, a.val⟩).2) := by
  classical
  let y := grandOccupationZeroModeEquiv ⟨n, a.val⟩
  apply displacedThermalOccupationCounts_injective
  funext k
  rw [truncatedThermalOccupationCounts_apply A hA]
  by_cases hk : k ∈ A
  · rw [ite_eq_left hk]
  · have hk₀ : k ≠ 0 := by intro h; exact hk (h ▸ hA)
    rw [ite_eq_right hk]
    let k' : {l : Mode // l ≠ 0} := ⟨k, hk₀⟩
    change 0 = displacedThermalOccupationCounts (j, y.2) k'.val
    rw [displacedThermalOccupationCounts_excited, ← displacedThermalOccupationCounts_excited y]
    unfold displacedThermalOccupationCounts y
    rw [Equiv.symm_apply_apply]
    exact (Finsupp.notMem_support_iff.mp (fun h ↦ hk (a.property h))).symm

set_option maxHeartbeats 1800000 in
/-- The diagonal finite-mode matrix weight is the sum of the projected
Weyl occupation weights of the geometric truncation. -/
theorem scatteringFiniteMassiveThermalEntry_re_eq_tsum_truncated (L : SideLength)
    {A : Finset Mode} (hA : (0 : Mode) ∈ A) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (D : ℝ) {n : ℕ} (a : ScatteringFiniteModeOccupation A n) :
    (scatteringFiniteThermalEntry
      (fun k : A ↦ (scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k.val).1)
      (fun k : A ↦ (scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k.val).2)
      (scatteringFiniteThermalDisplacement L A D) (scatteringFiniteModeCount a)
      (scatteringFiniteModeCount a)).re =
      ∑' x : ℕ × ExcitedOccupation, displacedThermalTruncatedWeight L β m A x *
        ‖displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D)) x
          (grandOccupationZeroModeEquiv ⟨n, a.val⟩)‖ ^ 2 := by
  classical
  let k₀ : A := ⟨0, hA⟩
  let q (k : A) := massiveIdealModeWeight L β m k.val
  let hq (k : A) := (scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k.val).1
  let hq₁ (k : A) := (scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k.val).2
  let y := grandOccupationZeroModeEquiv ⟨n, a.val⟩
  let U := oneModeWeyl (constantOrbitalDisplacement L D)
  let B := displacedThermalEigenbasis U
  let p (k : A) (j : ℕ) := (1 - q k) * (q k) ^ j
  let P := ∏ k ∈ Finset.univ.erase k₀, p k (scatteringFiniteModeCount a k)
  let u := U (scatteringModeThermalOperator (hq k₀) (hq₁ k₀) (U.symm (lp.single 2 y.1 1))) y.1
  have hy₀ : scatteringFiniteModeCount a k₀ = y.1 := rfl
  have hDiag :
      (scatteringFiniteThermalEntry hq hq₁ (scatteringFiniteThermalDisplacement L A D)
        (scatteringFiniteModeCount a) (scatteringFiniteModeCount a)).re = P * u.re := by
    let F (k : A) := oneModeWeyl (scatteringFiniteThermalDisplacement L A D k)
      (scatteringModeThermalOperator (hq k) (hq₁ k)
        ((oneModeWeyl (scatteringFiniteThermalDisplacement L A D k)).symm
          (lp.single 2 (scatteringFiniteModeCount a k) 1))) (scatteringFiniteModeCount a k)
    have h0 : F k₀ = u := by
      dsimp only [F, u, scatteringFiniteThermalDisplacement, k₀]
      rw [ite_eq_left rfl, hy₀]
    have hOther (k : A) (hk : k ∈ Finset.univ.erase k₀) :
        F k = (p k (scatteringFiniteModeCount a k) : ℂ) := by
      have hne : k.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Subtype.ext h)
      change oneModeWeyl (scatteringFiniteThermalDisplacement L A D k) _ _ = _
      dsimp only [F, scatteringFiniteThermalDisplacement]
      rw [ite_eq_right hne, oneModeWeyl_zero_apply]
      have hInv (v : OneModeFock) : (oneModeWeyl 0).symm v = v := by
        apply (oneModeWeyl 0).injective
        rw [LinearIsometryEquiv.apply_symm_apply, oneModeWeyl_zero_apply]
      rw [hInv, scatteringModeThermalOperator, diagonalLp_apply_apply, lp.single_apply_self, mul_one]
    change (∏ k, F k).re = _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k₀), h0,
      Finset.prod_congr rfl hOther, ← Complex.ofReal_prod, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hWeights (j : ℕ) :
      displacedThermalTruncatedWeight L β m A (j, y.2) = P * p k₀ j := by
    rw [displacedThermalTruncatedWeight_eq_product L hβ hm A hA,
      ite_eq_left (truncateDisplacedOccupation_eq_of_finiteSector A hA a j)]
    change (∏ k : A, p k (displacedThermalOccupationCounts (j, y.2) k.val)) = _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k₀)]
    have h0 : displacedThermalOccupationCounts (j, y.2) k₀.val = j :=
      displacedThermalOccupationCounts_zero _
    rw [h0]
    congr 1
    exact Finset.prod_congr rfl (fun k hk ↦ congrArg (p k) (finiteSectorOccupationCounts A a j k
      (fun h ↦ (Finset.mem_erase.mp hk).1 (Subtype.ext h))))
  let T : Set (ℕ × ExcitedOccupation) := {x | x.2 = y.2}
  let E : ℕ ≃ T :=
    { toFun := fun j ↦ ⟨(j, y.2), rfl⟩
      invFun := fun x ↦ x.val.1
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext (Prod.ext rfl x.property.symm) }
  let W (x : ℕ × ExcitedOccupation) := displacedThermalTruncatedWeight L β m A x * ‖B x y‖ ^ 2
  have hW (x : ℕ × ExcitedOccupation) : T.indicator W x = W x := by
    by_cases hx : x ∈ T
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      unfold W
      rw [displacedThermalEigenbasis_apply_eq_zero U x y (fun h ↦ hx h.symm), norm_zero, zero_pow (by decide),
        mul_zero]
  change _ = ∑' x, W x
  rw [hDiag, ← tsum_congr hW, ← tsum_subtype T W, ← E.tsum_eq (fun x ↦ W x.val)]
  have hSum := (thermalMode_diagonal_sum (hq k₀) (hq₁ k₀) U y.1).mul_left P
  exact (hSum.congr_fun (fun j ↦ by
    change W (j, y.2) = P * (p k₀ j * ‖U (lp.single 2 j 1) y.1‖ ^ 2)
    unfold W
    rw [hWeights, displacedThermalEigenbasis_apply_split, ite_eq_left rfl, mul_assoc])).tsum_eq.symm

end
end BoseEinstein
