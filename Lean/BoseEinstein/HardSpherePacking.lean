import BoseEinstein.HardSphereSpace
import BoseEinstein.Fourier

/-!
# Admissible hard-sphere boxes

A cubic grid gives collision-free configurations at sufficiently small
density. An indicator of the allowed open set is a nonzero vector in
the hard-sphere Hilbert space whenever the set is nonempty.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal

noncomputable section

def circleGrid (L : SideLength) (m : ℕ) (i : Fin m) : AddCircle L.val :=
  (((i.val : ℝ) * (L.val / m)) : ℝ)

theorem circleGrid_distance (L : SideLength) {m : ℕ} (hm : 0 < m)
    {i j : Fin m} (hij : i ≠ j) :
    L.val / m ≤ dist (circleGrid L m i) (circleGrid L m j) := by
  let d := L.val / (m : ℝ)
  have hd : 0 < d := div_pos L.property (Nat.cast_pos.2 hm)
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.2 hm
  let x := (i.val : ℝ) * d - (j.val : ℝ) * d
  let z : ℤ := round (L.val⁻¹ * x)
  let k : ℤ := (i.val : ℤ) - (j.val : ℤ) - z * (m : ℤ)
  have hi : (i.val : ℤ) < (m : ℤ) := by exact_mod_cast i.isLt
  have hj : (j.val : ℤ) < (m : ℤ) := by exact_mod_cast j.isLt
  have hmi : (0 : ℤ) ≤ m := Int.natCast_nonneg _
  have hpos : (0 : ℤ) < m := by exact_mod_cast hm
  have hne : (i.val : ℤ) ≠ (j.val : ℤ) := by exact_mod_cast (Fin.val_ne_of_ne hij)
  have hk : k ≠ 0 := by
    intro hk0
    change (i.val : ℤ) - (j.val : ℤ) - z * (m : ℤ) = 0 at hk0
    rcases lt_trichotomy z 0 with hz | hz | hz
    · have hz' : z ≤ -1 := by omega
      have hbound := mul_le_mul_of_nonneg_right hz' hmi
      rw [neg_one_mul] at hbound
      omega
    · rw [hz, zero_mul] at hk0
      exact hne (by omega)
    · have hz' : 1 ≤ z := by omega
      have hbound := mul_le_mul_of_nonneg_right hz' hmi
      rw [one_mul] at hbound
      omega
  have hzint : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hx : x - (z : ℝ) * L.val = d * (k : ℝ) := by
    have hdm : d * m = L.val := div_mul_cancel₀ _ hm₀.ne'
    dsimp only [x, k]
    push_cast
    rw [mul_sub, mul_sub, ← mul_assoc, mul_comm d (z : ℝ), mul_assoc, hdm]
    ring
  unfold circleGrid
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq]
  change d ≤ |x - (z : ℝ) * L.val|
  rw [hx, abs_mul, abs_of_pos hd]
  exact le_mul_of_one_le_right hd.le hzint

theorem hardSphereDomain_nonempty_of_grid (b : Box) {a : ℝ} {m : ℕ}
    (hm : 0 < m) (hmN : b.particles ≤ m ^ 3) (hsep : a < b.side.val / m) :
    (hardSphereDomain b a).Nonempty := by
  have hcard : Fintype.card (Fin b.particles) ≤ Fintype.card (Fin 3 → Fin m) := by
    simpa only [Fintype.card_fin, Fintype.card_pi_const] using hmN
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let X : Configuration b := fun i j ↦ circleGrid b.side m (e i j)
  refine ⟨X, (mem_hardSphereDomain_iff_ne b a X).2 ?_⟩
  intro i j hij
  obtain ⟨p, hp⟩ : ∃ p : Fin 3, e i p ≠ e j p := by
    by_contra! h
    exact hij (e.injective (funext h))
  have hcoord : dist (X i p) (X j p) ≤ torusDistance b.side (X i) (X j) := by
    have hsq := Finset.single_le_sum (f := fun q : Fin 3 ↦ dist (X i q) (X j q) ^ 2)
      (fun q _ ↦ sq_nonneg _) (Finset.mem_univ p)
    simpa only [Real.sqrt_sq dist_nonneg, torusDistance] using Real.sqrt_le_sqrt hsq
  exact hsep.trans_le ((circleGrid_distance b.side hm hp).trans hcoord)

theorem eventually_hardSphereDomain_nonempty {ρ a : ℝ} (ha : 0 < a)
    (hρ : ρ < ((4 * a) ^ 3)⁻¹) :
    ∀ᶠ b in thermodynamic ρ, (hardSphereDomain b a).Nonempty := by
  have h₂ : 0 < 2 * a := by positivity
  have h₄ : 0 < 4 * a := by positivity
  filter_upwards [(tendsto_atTop.1 (tendsto_side_thermodynamic ρ)) (4 * a),
    (tendsto_order.1 (tendsto_density_thermodynamic ρ)).2 _ hρ] with b hL hdensity
  let m : ℕ := ⌊b.side.val / (2 * a)⌋₊
  have hfloor : (m : ℝ) ≤ b.side.val / (2 * a) :=
    Nat.floor_le (div_nonneg b.side.property.le h₂.le)
  have hfloor' : b.side.val / (2 * a) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hL₂ : 2 ≤ b.side.val / (2 * a) := (le_div_iff₀ h₂).2 (by linarith)
  have hmreal : 0 < (m : ℝ) := by linarith
  have hm : 0 < m := Nat.cast_pos.1 hmreal
  have hsep : a < b.side.val / (m : ℝ) := by
    apply (lt_div_iff₀ hmreal).2
    have h := (le_div_iff₀ h₂).1 hfloor
    nlinarith
  have hcapacity : b.side.val / (4 * a) ≤ (m : ℝ) := by
    rw [show b.side.val / (4 * a) = (b.side.val / (2 * a)) / 2 by ring]
    linarith
  have hN : b.particles ≤ m ^ 3 := by
    have hvol := b.volume_pos
    have h := (div_lt_iff₀ hvol).1 hdensity
    have hcap := pow_le_pow_left₀ (div_nonneg b.side.property.le h₄.le) hcapacity 3
    rw [div_pow] at hcap
    have hbound : (b.particles : ℝ) ≤ (m : ℝ) ^ 3 := h.le.trans (by
      rw [Box.volume, ← div_eq_inv_mul]
      exact hcap)
    exact_mod_cast hbound
  exact hardSphereDomain_nonempty_of_grid b hm hN hsep

theorem hardSphereL2_nontrivial_of_domain_nonempty (b : Box) {a : ℝ}
    (hne : (hardSphereDomain b a).Nonempty) : Nontrivial (HardSphereL2 b a) := by
  let U := hardSphereDomain b a
  let f : Configuration b → ℂ := U.indicator (fun _ ↦ 1)
  have hU := isOpen_hardSphereDomain b a
  have : IsFiniteMeasure (volume : Measure (Configuration b)) :=
    ⟨by rw [configuration_volume_univ]; exact ENNReal.ofReal_lt_top⟩
  have hf : MemLp f 2 (volume : Measure (Configuration b)) :=
    (memLp_const (1 : ℂ)).indicator hU.measurableSet
  have hinv (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
      f (relabelConfiguration b σ X) = f X := by
    have h := relabelConfiguration_mem_hardSphereDomain b a σ X
    by_cases hx : X ∈ U
    · have hy : relabelConfiguration b σ X ∈ U := h.2 hx
      simp only [f, Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    · have hy : relabelConfiguration b σ X ∉ U := h.not.2 hx
      simp only [f, Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]
  have hb : IsBosonic b (hf.toLp f) := by
    intro σ
    have hc := hf.coeFn_toLp.comp_tendsto
      (measurePreserving_relabelConfiguration b σ).quasiMeasurePreserving.tendsto_ae
    filter_upwards [hc, hf.coeFn_toLp] with X hx hy
    have heq : relabelConfiguration b σ X = fun i ↦ X (σ i) := funext (relabelConfiguration_apply b σ X)
    change hf.toLp f (relabelConfiguration b σ X) = f (relabelConfiguration b σ X) at hx
    rw [← heq, hx, hinv, hy]
  let ψ : BosonicL2 b := ⟨hf.toLp f, (mem_bosonicSubmodule b _).2 hb⟩
  have hψ : ψ ∈ hardSphereSubmodule b a := by
    apply (mem_hardSphereSubmodule b a ψ).2
    filter_upwards [hf.coeFn_toLp] with X hX hX'
    exact hX.trans (Set.indicator_of_notMem hX' _)
  let v : HardSphereL2 b a := ⟨ψ, hψ⟩
  refine ⟨⟨v, 0, ?_⟩⟩
  intro hv
  have hZ : hf.toLp f = 0 := congrArg (fun w : HardSphereL2 b a ↦ w.val.val) hv
  have hAE : ∀ᵐ X ∂(volume : Measure (Configuration b)), X ∉ U := by
    filter_upwards [hf.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure (Configuration b))] with X hfX hzero hUX
    rw [hZ, hzero, Pi.zero_apply] at hfX
    exact zero_ne_one (hfX.trans (Set.indicator_of_mem hUX (fun _ ↦ (1 : ℂ))))
  have hnull : (volume : Measure (Configuration b)) U = 0 := compl_mem_ae_iff.1 hAE
  let _ := configurationVolume_isAddHaarMeasure b
  exact (hU.measure_pos (volume : Measure (Configuration b)) hne).ne' hnull

end
end BoseEinstein
