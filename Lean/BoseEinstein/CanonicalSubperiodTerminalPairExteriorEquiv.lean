import BoseEinstein.CanonicalSubperiodTerminalPairCellCoordinates

/-! # The native and representative exteriors are measurably equivalent -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (j : CanonicalSubperiodPairStratum b)

local notation "F" => Subtype.val (Sigma.fst (Sigma.fst j))
local notation "s" => Sigma.snd (Sigma.fst j)
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "Anchor" => CanonicalSubperiodPairAnchor b j
local notation "Names" => (CanonicalFreeMarks D ≃ Anchor)
local notation "Pos" => Torus b.side
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "Fixed" => CanonicalSubperiodRecordedLiveMark b F s
local notation "label" => canonicalSubperiodPairLiveName b j
local notation "R[" n "," c "]" => canonicalSubperiodPairCellNamedRetained b j n c
local notation "E[" n "," c "]" => Obs × ({i : Live // i ∉ R[n, c]} → Pos)
local notation "out" => canonicalSubperiodPairCellFromNamedExterior b j

private theorem liveName_apply (n : Names) (i : Live) (hi : i.val ∉ D) : label n (n ⟨i.val, hi⟩) = i :=
  Subtype.ext (congrArg (fun f : CanonicalFreeMarks D ↦ f.val)
    (n.symm_apply_apply (⟨i.val, hi⟩ : CanonicalFreeMarks D)))

private def recordedOutside (n : Names) {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m) (k : Fixed) :
    {i : Live // i ∉ R[n, c]} :=
  ⟨k.val, fun h ↦ by
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
    exact (n.symm a).property ((congrArg (fun i : Live ↦ i.val) ha).symm ▸ k.property)⟩

private def freeOutside (n : Names) {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m)
    (k : {a : Anchor // a ∉ c.1}) : {i : Live // i ∉ R[n, c]} :=
  ⟨label n k.val, fun h ↦ k.property ((Finset.mem_map' (label n)).mp h)⟩

private theorem out_recorded (n : Names) {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m)
    (e : E[n, c]) (k : Fixed) : (out n c e).2.1 k = e.2 (recordedOutside b j n c k) := by
  let T := splitOpenArmRecordedPositions (Z := Obs) (X := Pos) R[n, c]
  exact congrArg (fun z ↦ z.1.2 (recordedOutside b j n c k)) (T.apply_symm_apply (e, (0 : R[n, c] → Pos)))

private theorem out_free (n : Names) {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m)
    (e : E[n, c]) (k : {a : Anchor // a ∉ c.1}) : (out n c e).2.2 k = e.2 (freeOutside b j n c k) := by
  let T := splitOpenArmRecordedPositions (Z := Obs) (X := Pos) R[n, c]
  change (canonicalSubperiodPairCellFromNames b j n (T.symm (e, 0))).2.2 k.val = _
  rw [canonicalSubperiodPairCellFromNames_free]
  exact congrArg (fun z ↦ z.1.2 (freeOutside b j n c k)) (T.apply_symm_apply (e, (0 : R[n, c] → Pos)))

private theorem pairNameOutside (n : Names) {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m)
    (i : {i : Live // i ∉ R[n, c]}) (hi : i.val.val ∉ D) : n ⟨i.val.val, hi⟩ ∉ c.1 := by
  intro h
  apply i.property
  have he := (Finset.mem_map' (label n)).mpr h
  rwa [liveName_apply b j n i.val hi] at he

/-- Reconstruct each observed position in representative live names. -/
def canonicalSubperiodPairCellToNamedExterior (n : Names) {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m)
    (e : CanonicalSubperiodPairCellFibre b j c) : E[n, c] :=
  (e.1, fun i ↦ if hi : i.val.val ∈ D then e.2.1 ⟨i.val, hi⟩ else
    e.2.2 ⟨n ⟨i.val.val, hi⟩, pairNameOutside b j n c i hi⟩)

local notation "back" => canonicalSubperiodPairCellToNamedExterior b j

theorem measurable_canonicalSubperiodPairCellToNamedExterior (n : Names) {m : ℕ}
    (c : CanonicalSubperiodPairCellCode b j m) : Measurable (back n c) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun i ↦ ?_)
  by_cases hi : i.val.val ∈ D
  · simp only [dite_eq_left hi]
    exact (measurable_pi_apply (⟨i.val, hi⟩ : Fixed)).comp measurable_snd.fst
  · simp only [dite_eq_right hi]
    exact (measurable_pi_apply (⟨n ⟨i.val.val, hi⟩, pairNameOutside b j n c i hi⟩ :
      {a : Anchor // a ∉ c.1})).comp measurable_snd.snd

/-- The source geometry and the native paired environment carry the same
observations in two finite coordinate systems. -/
def canonicalSubperiodPairCellExteriorEquiv (n : Names) {m : ℕ}
    (c : CanonicalSubperiodPairCellCode b j m) :
    E[n, c] ≃ᵐ CanonicalSubperiodPairCellFibre b j c where
  toFun := out n c
  invFun := back n c
  measurable_toFun := measurable_canonicalSubperiodPairCellFromNamedExterior b j n c
  measurable_invFun := measurable_canonicalSubperiodPairCellToNamedExterior b j n c
  left_inv e := by
    refine Prod.ext rfl ?_
    funext i
    change (back n c (out n c e)).2 i = e.2 i
    by_cases hi : i.val.val ∈ D
    · simp only [canonicalSubperiodPairCellToNamedExterior, dite_eq_left hi, out_recorded]
      rfl
    · simp only [canonicalSubperiodPairCellToNamedExterior, dite_eq_right hi, out_free]
      exact congrArg e.2 (Subtype.ext (liveName_apply b j n i.val hi))
  right_inv e := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext k
      rw [out_recorded]
      have hk : (recordedOutside b j n c k).val.val ∈ D := k.property
      simp only [canonicalSubperiodPairCellToNamedExterior, dite_eq_left hk]
      rfl
    · funext k
      rw [out_free]
      have hk : (freeOutside b j n c k).val.val ∉ D := (n.symm k.val).property
      simp only [canonicalSubperiodPairCellToNamedExterior, dite_eq_right hk]
      exact congrArg e.2.2 (Subtype.ext (n.apply_symm_apply k.val))

end
end BoseEinstein
