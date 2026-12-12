import BoseEinstein.BadBlock
import BoseEinstein.GoodSiteRoutingNeighborhood

/-!
# Coarse badness without spatial independence

A separated subfamily of a prescribed coarse collection retains at least a
fixed fraction of its sites. Binary witnesses above the coarse scale can
therefore use the separated-site estimate at the coarse scale.
-/

namespace BoseEinstein.GoodSiteRouting

open MeasureTheory
open scoped ENNReal

attribute [local instance] Classical.propDecidable

private theorem exists_separated_subfamily {ι : Type*} [DecidableEq ι]
    (near : ι → ι → Prop) (hrefl : ∀ x, near x x) (hsymm : ∀ ⦃x y⦄, near x y → near y x)
    (C : ℕ) (S : Finset ι) (hBall : ∀ x, (S.filter (near x)).card ≤ C) :
    ∃ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ near x y) ∧ S.card ≤ C * T.card := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hEmpty : S.Nonempty
    · obtain ⟨x, hx⟩ := hEmpty
      let U := S.filter (fun y ↦ ¬ near x y)
      have hUS : U ⊆ S := Finset.filter_subset _ _
      have hxU : x ∉ U := by simp [U, hrefl x]
      have hProper : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨hUS, fun h ↦ hxU (h ▸ hx)⟩
      have hU (p : ι) : (U.filter (near p)).card ≤ C :=
        (Finset.card_le_card (Finset.filter_subset_filter _ hUS)).trans (hBall p)
      obtain ⟨T, hTU, hTNear, hTCard⟩ := ih U hProper hU
      have hxT : x ∉ T := fun h ↦ hxU (hTU h)
      refine ⟨insert x T, Finset.insert_subset hx (hTU.trans hUS), ?_, ?_⟩
      · intro y hy z hz hyz
        rcases Finset.mem_insert.mp hy with hyEq | hyT
        · rcases Finset.mem_insert.mp hz with hzEq | hzT
          · exact (hyz (hyEq.trans hzEq.symm)).elim
          · exact fun h ↦ (Finset.mem_filter.mp (hTU hzT)).2 (hyEq ▸ h)
        · rcases Finset.mem_insert.mp hz with hzEq | hzT
          · exact fun h ↦ (Finset.mem_filter.mp (hTU hyT)).2 (hsymm (hzEq ▸ h))
          · exact hTNear y hyT z hzT hyz
      · have hSplit : (S.filter (near x)).card + U.card = S.card :=
          Finset.card_filter_add_card_filter_not (near x)
        rw [← hSplit, Finset.card_insert_of_notMem hxT, Nat.mul_succ]
        calc
          _ ≤ C + C * T.card := Nat.add_le_add (hBall x) hTCard
          _ = _ := Nat.add_comm _ _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty]
      simp

/-- Greedy separation in the periodic coarse lattice loses at most `61^3`
sites for every retained site. -/
theorem exists_coarse_separated_subfamily {n : ℕ} (S : Finset (Child n)) :
    ∃ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ PeriodicNear 30 x y) ∧
      S.card ≤ 61 ^ 3 * T.card := by
  classical
  refine exists_separated_subfamily (PeriodicNear 30) ?_ (fun {_ _} h ↦ PeriodicNear.symm h) _ S ?_
  · intro x i
    simp [CoordinateNear]
  · intro x
    have hSub : (↑(S.filter (PeriodicNear 30 x)) : Set (Child n)) ⊆
        {y | PeriodicNear 30 x y} := fun y hy ↦ (Finset.mem_filter.mp hy).2
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hSub).trans (periodicNear_card 30 x)

/-- A joint estimate for separated coarse cubes extends to arbitrary distinct
coarse cubes with the base raised to the reciprocal packing constant. -/
theorem measure_coarse_bad_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (bad : Ω → Child n → Prop) {p : ℝ≥0∞} (hp : p ≤ 1)
    (hSeparated : ∀ T : Finset (Child n),
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ PeriodicNear 30 x y) →
      μ {ω | ∀ x ∈ T, bad ω x} ≤ p ^ T.card)
    (S : Finset (Child n)) :
    μ {ω | ∀ x ∈ S, bad ω x} ≤ (p ^ (1 / (61 ^ 3 : ℝ))) ^ S.card := by
  obtain ⟨T, hTS, hNear, hCard⟩ := exists_coarse_separated_subfamily S
  have hPow : (S.card : ℝ) / (61 ^ 3 : ℝ) ≤ T.card := by
    apply (div_le_iff₀ (by positivity)).2
    rw [mul_comm]
    exact_mod_cast hCard
  have hSubset : {ω | ∀ x ∈ S, bad ω x} ⊆ {ω | ∀ x ∈ T, bad ω x} := by
    intro ω hω x hx
    exact hω x (hTS hx)
  calc
    _ ≤ μ {ω | ∀ x ∈ T, bad ω x} := measure_mono hSubset
    _ ≤ p ^ T.card := hSeparated T hNear
    _ ≤ _ := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      apply ENNReal.rpow_le_rpow_of_exponent_ge hp
      simpa [div_eq_mul_inv, mul_comm] using hPow

/-- A binary witness with distinct leaves in a coarse lattice turns the
arbitrary-family coarse bound into a bound for a block above that lattice. -/
theorem measure_addressBlock_bad_le {Ω : Type*} [MeasurableSpace Ω] {ι κ : Type}
    [Fintype ι] [Nonempty ι] (μ : Measure Ω) (separated : ι → ι → Prop)
    (hneq : ∀ ⦃x y⦄, separated x y → x ≠ y) (d : ℕ)
    (embed : BadBlock.Address ι d ↪ κ) (bad : Ω → κ → Prop) (p : ℝ≥0∞)
    (hJoint : ∀ S : Finset κ, μ {ω | ∀ x ∈ S, bad ω x} ≤ p ^ S.card) :
    μ {ω | BadBlock.IsBad separated d (fun a ↦ bad ω (embed a))} ≤
      (((Fintype.card ι : ℝ≥0∞) ^ 2) * p) ^ (2 ^ d : ℕ) := by
  classical
  have hWitness (w : BadBlock.Witness ι d) (hw : w.Valid separated) :
      μ {ω | ∀ a, bad ω (embed (w.address a))} ≤ p ^ (2 ^ d : ℕ) := by
    let f : BadBlock.Address Bool d ↪ κ :=
      ⟨fun a ↦ embed (w.address a), embed.injective.comp (w.address_injective (fun h ↦ hneq h) hw)⟩
    let S := Finset.univ.map f
    have hS : S.card = 2 ^ d := by simp [S, BadBlock.Address, Fintype.card_pi]
    have hEvent : {ω | ∀ a, bad ω (embed (w.address a))} = {ω | ∀ x ∈ S, bad ω x} := by
      ext ω
      constructor
      · intro h x hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
        exact h a
      · intro h a
        exact h (f a) (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    rw [hEvent, ← hS]
    exact hJoint S
  refine (BadBlock.measure_isBad_le μ d separated (fun ω a ↦ bad ω (embed a)) p hWitness).trans ?_
  rw [mul_pow]
  gcongr
  · exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 Fintype.card_ne_zero))
  · exact Nat.sub_le _ _

end BoseEinstein.GoodSiteRouting
