import BoseEinstein.GoodSiteWitnessSparsityForest

/-!
# Periodic growth of witness leaves

At a scale whose block side is at least the ball radius, the ball is
covered by at most three aligned intervals per coordinate, also across
the periodic seam. This gives the power-law bound for every real radius.
-/

namespace BoseEinstein.GoodSiteWitness

open BadBlock GoodSiteRouting
open scoped Classical

/-- A closed periodic cube, in units of the fine lattice side. Its center
may be any point of the continuous torus. -/
def PeriodicBox (N : ℕ) (center : Axis → ℝ) (r : ℝ) (x : Position) : Prop :=
  ∀ i, ∃ k : ℤ, |(x i : ℝ) + (k : ℝ) * (N : ℝ) - center i| ≤ r

/-- The paper's exponent lies in `(0, 1)` and solves `b ^ ν = 2`. -/
theorem logarithmic_exponent {b : ℕ} (hb : 2 < b) :
    0 < Real.log 2 / Real.log (b : ℝ) ∧
      Real.log 2 / Real.log (b : ℝ) < 1 ∧
      (b : ℝ) ^ (Real.log 2 / Real.log (b : ℝ)) = 2 := by
  have hb' : (2 : ℝ) < b := by exact_mod_cast hb
  have hLog : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  refine ⟨div_pos (Real.log_pos (by norm_num)) hLog, (div_lt_one hLog).2 ?_, ?_⟩
  · exact Real.log_lt_log (by norm_num) hb'
  · rw [Real.rpow_def_of_pos (by linarith), ← mul_div_assoc, mul_comm _ (Real.log 2),
      mul_div_cancel_right₀ _ hLog.ne', Real.exp_log (by norm_num)]

private noncomputable def bucket (L M : ℕ) (c : ℝ) (d : Fin 3) : ℕ :=
  ((⌊c / (L : ℝ)⌋ + ((d.val : ℤ) - 1)) % (M : ℤ)).toNat

private theorem div_eq_bucket {L M x : ℕ} {c r : ℝ} {k : ℤ}
    (hL : 0 < L) (hx : x < M * L) (hr : r ≤ L)
    (h : |(x : ℝ) + (k : ℝ) * (M * L : ℕ) - c| ≤ r) :
    ∃ d : Fin 3, x / L = bucket L M c d := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  let y : ℝ := (x : ℝ) + (k : ℝ) * (M * L : ℕ)
  change |y - c| ≤ r at h
  have hlow : c / (L : ℝ) - 1 ≤ y / (L : ℝ) := by
    apply (le_div_iff₀ hL').2
    rw [sub_mul, div_mul_cancel₀ _ hL'.ne', one_mul]
    linarith only [(abs_le.mp h).1, hr]
  have hhigh : y / (L : ℝ) ≤ c / (L : ℝ) + 1 := by
    apply (div_le_iff₀ hL').2
    rw [add_mul, div_mul_cancel₀ _ hL'.ne', one_mul]
    linarith only [(abs_le.mp h).2, hr]
  have h₁ := Int.floor_mono hlow
  have h₂ := Int.floor_mono hhigh
  rw [Int.floor_sub_one] at h₁
  rw [Int.floor_add_one] at h₂
  let delta := ⌊y / (L : ℝ)⌋ - ⌊c / (L : ℝ)⌋ + 1
  have hd₀ : 0 ≤ delta := by dsimp [delta]; omega
  let d : Fin 3 := ⟨delta.toNat, by dsimp [delta]; omega⟩
  have hd : (d.val : ℤ) = delta := Int.toNat_of_nonneg hd₀
  have hy : y / (L : ℝ) = (x : ℝ) / (L : ℝ) + ((k * (M : ℤ) : ℤ) : ℝ) := by
    push_cast
    dsimp [y]
    push_cast
    field_simp
  have hFloor : ⌊y / (L : ℝ)⌋ = ((x / L : ℕ) : ℤ) + k * (M : ℤ) := by
    rw [hy, Int.floor_add_intCast, Int.floor_div_natCast, Int.floor_natCast, Int.natCast_ediv]
  have hquo : x / L < M := (Nat.div_lt_iff_lt_mul hL).2 hx
  refine ⟨d, ?_⟩
  rw [bucket, hd, show ⌊c / (L : ℝ)⌋ + (delta - 1) = ⌊y / (L : ℝ)⌋ by
    dsimp [delta]; omega, hFloor, Int.mul_comm k, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hquo), Int.toNat_natCast]

private theorem card_periodicBox_le_of_blockAt (S : Finset Position) {L M A : ℕ}
    (hL : 0 < L) (hS : ∀ x ∈ S, ∀ i, x i < M * L)
    (hA : ∀ q, (S.filter fun x ↦ blockAt L x = q).card ≤ A)
    (c : Axis → ℝ) {r : ℝ} (hr : r ≤ L) :
    (S.filter (PeriodicBox (M * L) c r)).card ≤ 27 * A := by
  let T := S.filter (PeriodicBox (M * L) c r)
  let f (d : Axis → Fin 3) : Position := fun i ↦ bucket L M (c i) (d i)
  let D := Finset.univ.image f
  have hD : ∀ x ∈ T, blockAt L x ∈ D := by
    intro x hx
    obtain ⟨hx, hnear⟩ := Finset.mem_filter.mp hx
    have hcoord (i : Axis) : ∃ d : Fin 3, x i / L = bucket L M (c i) d := by
      obtain ⟨k, hk⟩ := hnear i
      exact div_eq_bucket hL (hS x hx i) hr hk
    choose d hd using hcoord
    exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, (funext hd).symm⟩
  have hcard : D.card ≤ 27 := by
    apply Finset.card_image_le.trans
    simp [Fintype.card_pi]
  change T.card ≤ _
  calc
    T.card = ∑ q ∈ D, (T.filter (fun x ↦ blockAt L x = q)).card :=
      Finset.card_eq_sum_card_fiberwise hD
    _ ≤ ∑ _q ∈ D, A := Finset.sum_le_sum fun q _ ↦
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hA q)
    _ = D.card * A := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

/-- At most `27 * 2 ^ m` witness leaves lie in any periodic cube of
radius no greater than the side of an aligned level-`m` cube. -/
theorem Placement.card_sites_periodicBox_le {I : Type*} {b n J j : ℕ}
    [Fintype I] (P : Placement I b n J j) (hb : 0 < b) (hj : j ≤ J)
    (w : I → Witness (Child b) j) (hw : ∀ a, (w a).Valid Separated)
    {m : ℕ} (hm : m ≤ J) (c : Axis → ℝ) {r : ℝ} (hr : r ≤ (b : ℝ) ^ m) :
    ((P.sites w).filter (PeriodicBox (n * b ^ J) c r)).card ≤ 27 * 2 ^ m := by
  have hside : n * b ^ J = (n * b ^ (J - m)) * b ^ m := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
  rw [hside]
  refine card_periodicBox_le_of_blockAt _ (pow_pos hb _) ?_ (P.card_sites_blockAt_le w hw hj hm) c ?_
  · intro x hx i
    obtain ⟨⟨a, p⟩, _, rfl⟩ := Finset.mem_image.mp hx
    rw [← hside]
    exact P.site_lt hb hj a _ i
  · exact_mod_cast hr

/-- The witness leaves satisfy the paper's local growth estimate in
normalized fine-site units, with exponent determined by `b ^ ν = 2`. -/
theorem Placement.card_sites_periodicBox_growth {I : Type*} [Fintype I] {b n J j : ℕ}
    (P : Placement I b n J j) (hb : 0 < b) (hj : j ≤ J)
    (w : I → Witness (Child b) j) (hw : ∀ a, (w a).Valid Separated)
    {ν : ℝ} (hν : 0 ≤ ν) (hνb : (b : ℝ) ^ ν = 2)
    (c : Axis → ℝ) {r : ℝ} (hr₁ : 1 ≤ r) (hrJ : r ≤ (b : ℝ) ^ J) :
    (((P.sites w).filter (PeriodicBox (n * b ^ J) c r)).card : ℝ) ≤ 54 * r ^ ν := by
  let A (m : ℕ) : Prop := r ≤ (b : ℝ) ^ m
  have he : ∃ m, A m := ⟨J, hrJ⟩
  let m := Nat.find he
  have hm : m ≤ J := Nat.find_min' he hrJ
  have hrm : r ≤ (b : ℝ) ^ m := Nat.find_spec he
  have hcard := P.card_sites_periodicBox_le hb hj w hw hm c hrm
  have hpow (l : ℕ) : ((b : ℝ) ^ l) ^ ν = (2 : ℝ) ^ l := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _), mul_comm,
      Real.rpow_mul (Nat.cast_nonneg _), hνb, Real.rpow_natCast]
  have hbound : (2 : ℝ) ^ m ≤ 2 * r ^ ν := by
    by_cases hzero : m = 0
    · rw [hzero, pow_zero]
      have : 1 ≤ r ^ ν := Real.one_le_rpow hr₁ hν
      linarith
    · obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
      have hlt : (b : ℝ) ^ l < r := lt_of_not_ge (Nat.find_min he (show l < m by omega))
      have hmono : (((b : ℝ) ^ l) ^ ν) ≤ r ^ ν :=
        Real.rpow_le_rpow (by positivity) hlt.le hν
      rw [hpow] at hmono
      rw [hl, pow_succ, mul_comm]
      gcongr
  have hcard' : (((P.sites w).filter (PeriodicBox (n * b ^ J) c r)).card : ℝ) ≤
      27 * (2 : ℝ) ^ m := by exact_mod_cast hcard
  calc
    _ ≤ 27 * (2 : ℝ) ^ m := hcard'
    _ ≤ 27 * (2 * r ^ ν) := mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = _ := by ring

end BoseEinstein.GoodSiteWitness
