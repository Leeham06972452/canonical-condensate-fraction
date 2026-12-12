import BoseEinstein.ConfinementKernel
import Mathlib.Data.Fintype.CardEmbedding

/-!
# A grid of separated cubes and distinct thermal subcubes

First assign labelled particles injectively to the large cubes. Within
each assigned cube, choose a subcube independently for every particle.
The endpoint rectangles for distinct placements are pairwise disjoint.
-/

namespace BoseEinstein

open Set
open scoped ENNReal

noncomputable section

abbrev ConfinementPlacement (b : Box) (m q : ℕ) :=
  (Fin b.particles ↪ (Fin 3 → Fin m)) × (Fin b.particles → Fin 3 → Fin q)

private def confinementGridBase (L : SideLength) {m : ℕ} (i : Fin m) : ℝ :=
  (i.val : ℝ) * (L.val / m)

private def confinementGridCoordinate (L : SideLength) (t : ℝ) {m q : ℕ}
    (i : Fin m) (j : Fin q) : ℝ :=
  confinementGridBase L i + ((j.val : ℝ) + 1 / 2) * confinementWidth t

/-- The centers of the thermal subcubes selected by the placement. -/
def confinementPlacementCenters (b : Box) (t : ℝ) {m q : ℕ} (P : ConfinementPlacement b m q) :
    LiftedConfiguration b :=
  fun i j ↦ confinementGridCoordinate b.side t (P.1 i j) (P.2 i j)

private theorem confinementGridCoordinate_inside_cube (L : SideLength) {t : ℝ} (ht : 0 < t)
    {m q : ℕ} {d : ℝ} (hq : (q : ℝ) * confinementWidth t ≤ d) (i : Fin m) (j : Fin q) :
    confinementGridBase L i ≤ confinementGridCoordinate L t i j - confinementWidth t / 2 ∧
      confinementGridCoordinate L t i j + confinementWidth t / 2 ≤ confinementGridBase L i + d := by
  have hjs : (j.val : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hw := (confinementWidth_pos ht).le
  constructor
  · have h := mul_nonneg (Nat.cast_nonneg j.val) hw
    dsimp only [confinementGridCoordinate]
    linarith
  · calc
      confinementGridCoordinate L t i j + confinementWidth t / 2 =
          confinementGridBase L i + ((j.val : ℝ) + 1) * confinementWidth t := by
        dsimp only [confinementGridCoordinate]
        ring
      _ ≤ confinementGridBase L i + (q : ℝ) * confinementWidth t :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hjs hw)
      _ ≤ _ := add_le_add le_rfl hq

private theorem confinementGridBase_add_le_of_lt (L : SideLength) {m : ℕ}
    {i j : Fin m} (hij : i < j) {d : ℝ} (hstep : d ≤ L.val / m) :
    confinementGridBase L i + d ≤ confinementGridBase L j := by
  have hs : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hij
  have hD : 0 ≤ L.val / (m : ℝ) := div_nonneg L.property.le (Nat.cast_nonneg _)
  calc
    _ ≤ confinementGridBase L i + L.val / m := add_le_add le_rfl hstep
    _ = ((i.val : ℝ) + 1) * (L.val / m) := by
      dsimp only [confinementGridBase]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hD

theorem confinementPlacementCenters_interior (b : Box) {t : ℝ} (ht : 0 < t)
    {m q : ℕ} (hm : 0 < m) {d : ℝ} (hd : 0 < d) (hstep : 2 * d ≤ b.side.val / m)
    (hq : (q : ℝ) * confinementWidth t ≤ d) (P : ConfinementPlacement b m q) :
    confinementInterior b t (confinementPlacementCenters b t P) := by
  intro i j
  let u := P.1 i j
  let h := confinementGridCoordinate_inside_cube b.side ht hq u (P.2 i j)
  have hbase : 0 ≤ confinementGridBase b.side u :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg b.side.property.le (Nat.cast_nonneg _))
  have hstep' : d < b.side.val / m := (show d < 2*d by linarith).trans_le hstep
  have hcast : (u.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt u.isLt
  have hdiv : 0 < b.side.val / (m : ℝ) := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have htop : confinementGridBase b.side u + d < b.side.val := by
    calc
      _ < confinementGridBase b.side u + b.side.val / m := add_lt_add_of_le_of_lt le_rfl hstep'
      _ = ((u.val : ℝ) + 1) * (b.side.val / m) := by
        dsimp only [confinementGridBase]
        ring
      _ ≤ (m : ℝ) * (b.side.val / m) := mul_le_mul_of_nonneg_right hcast hdiv.le
      _ = b.side.val := mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne'
  exact ⟨by dsimp only [confinementPlacementCenters]; linarith [h.1], h.2.trans_lt htop⟩

private theorem circleGrid_midpoint_dist (L : SideLength) {m : ℕ} (hm : 0 < m) {i j : Fin m}
    (hij : i ≠ j) (d : ℝ) :
    L.val / m ≤
      dist ((confinementGridBase L i + d / 2 : ℝ) : AddCircle L.val)
        ((confinementGridBase L j + d / 2 : ℝ) : AddCircle L.val) := by
  rw [AddCircle.coe_add, AddCircle.coe_add, dist_add_right]
  exact circleGrid_distance L hm hij

theorem confinementPlacementCenters_separated (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    {m q : ℕ} (hm : 0 < m) {d : ℝ} (hd : confinementRange v < d)
    (hstep : 2 * d ≤ b.side.val / m) (hq : (q : ℝ) * confinementWidth t ≤ d)
    (P : ConfinementPlacement b m q) :
    confinementSeparated b v t (confinementPlacementCenters b t P) := by
  intro X hX i j hij
  have hp : P.1 i ≠ P.1 j := P.1.injective.ne hij
  obtain ⟨z, hz⟩ : ∃ z : Fin 3, P.1 i z ≠ P.1 j z := by
    by_contra! h
    exact hp (funext h)
  let center (a : Fin b.particles) : ℝ := confinementGridBase b.side (P.1 a z) + d / 2
  let C (a : Fin b.particles) : AddCircle b.side.val := (center a : AddCircle b.side.val)
  let Y (a : Fin b.particles) : AddCircle b.side.val := (X a z : AddCircle b.side.val)
  have hBall (a : Fin b.particles) : dist (Y a) (C a) ≤ d/2 := by
    refine (circleDist_project_le b.side (X a z) (center a)).trans ?_
    have ha := confinementGridCoordinate_inside_cube b.side ht hq (P.1 a z) (P.2 a z)
    have hb := abs_le.mp (hX a z)
    dsimp only [confinementPlacementCenters] at hb
    apply abs_le.mpr
    dsimp only [center]
    exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  have hD : b.side.val / m ≤ dist (C i) (C j) := circleGrid_midpoint_dist b.side hm hz d
  have hdist : d ≤ dist (Y i) (Y j) := by
    linarith [hBall i, hBall j, dist_triangle (C i) (Y i) (C j),
      dist_triangle (Y i) (Y j) (C j), dist_comm (C i) (Y i)]
  exact hd.trans_le (hdist.trans (coordinateDist_le_torusDistance b.side
    (projectConfiguration b X i) (projectConfiguration b X j) z))

private theorem eq_gridCoordinate_of_common_left_endpoint (L : SideLength) {t : ℝ} (ht : 0 < t)
    {m q : ℕ} {d : ℝ} (hstep : d ≤ L.val/m) (hq : (q : ℝ)*confinementWidth t ≤ d)
    (i i' : Fin m) (j j' : Fin q) {x : ℝ}
    (hl : x ∈ Ioc (confinementGridCoordinate L t i j - confinementWidth t / 4)
      (confinementGridCoordinate L t i j - confinementWidth t / 8))
    (hr : x ∈ Ioc (confinementGridCoordinate L t i' j' - confinementWidth t / 4)
      (confinementGridCoordinate L t i' j' - confinementWidth t / 8)) :
    i = i' ∧ j = j' := by
  have hw := confinementWidth_pos ht
  have h₁ := confinementGridCoordinate_inside_cube L ht hq i j
  have h₂ := confinementGridCoordinate_inside_cube L ht hq i' j'
  have hi : i = i' := by
    apply le_antisymm
    · apply le_of_not_gt
      intro h
      linarith [confinementGridBase_add_le_of_lt L h hstep, h₁.1, hl.1, h₂.2, hr.2]
    · apply le_of_not_gt
      intro h
      linarith [confinementGridBase_add_le_of_lt L h hstep, h₂.1, hr.1, h₁.2, hl.2]
  refine ⟨hi, ?_⟩
  subst i'
  dsimp only [confinementGridCoordinate] at hl hr
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    have hj : (j'.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    have hp := mul_le_mul_of_nonneg_right hj hw.le
    nlinarith [hr.2, hl.1]
  · apply le_of_not_gt
    intro h
    have hj : (j.val : ℝ) + 1 ≤ (j'.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    have hp := mul_le_mul_of_nonneg_right hj hw.le
    nlinarith [hl.2, hr.1]

theorem confinementPlacement_pairwise_disjoint_left (b : Box) {t : ℝ} (ht : 0 < t)
    {m q : ℕ} {d : ℝ} (hstep : d ≤ b.side.val / m)
    (hq : (q : ℝ) * confinementWidth t ≤ d) :
    Pairwise fun p p' : ConfinementPlacement b m q ↦
      Disjoint (confinementLeft b t (confinementPlacementCenters b t p))
        (confinementLeft b t (confinementPlacementCenters b t p')) := by
  intro P P' hp
  apply Set.disjoint_left.mpr
  intro X hX hX'
  have heq (i : Fin b.particles) (j : Fin 3) :
      P.1 i j = P'.1 i j ∧ P.2 i j = P'.2 i j := by
    have hx := Set.mem_univ_pi.mp (Set.mem_univ_pi.mp hX i) j
    have hx' := Set.mem_univ_pi.mp (Set.mem_univ_pi.mp hX' i) j
    exact eq_gridCoordinate_of_common_left_endpoint b.side ht hstep hq
      (P.1 i j) (P'.1 i j) (P.2 i j) (P'.2 i j) hx hx'
  exact hp (Prod.ext (Function.Embedding.ext (fun i ↦ funext fun j ↦ (heq i j).1))
    (funext fun i ↦ funext fun j ↦ (heq i j).2))

theorem card_confinementPlacement (b : Box) (m q : ℕ) [Fintype (ConfinementPlacement b m q)] :
    Fintype.card (ConfinementPlacement b m q) =
      (m^3).descFactorial b.particles * (q^3)^b.particles := by
  classical
  have hEmb : Nat.card (Fin b.particles ↪ (Fin 3 → Fin m)) = (m^3).descFactorial b.particles := by
    let _ : Fintype (Fin b.particles ↪ (Fin 3 → Fin m)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
    simp only [Fintype.card_pi_const, Fintype.card_fin]
  rw [← Nat.card_eq_fintype_card]
  change Nat.card ((Fin b.particles ↪ (Fin 3 → Fin m)) × (Fin b.particles → Fin 3 → Fin q)) = _
  rw [Nat.card_prod, hEmb, Nat.card_fun, Nat.card_fun]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]

end
end BoseEinstein
