import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorbing the energy cost of a time-cut tilt

At any positive tilt parameter, a sector maximizing the log weight has
nonnegative log weight. Given the time-cut variational estimate, its
tilted density moment can be absorbed into the sparse envelope estimate.
The individual sector's convex secant then bounds the maximum log weight.
-/

namespace BoseEinstein

/-- The thin-field estimate and the variational estimate for the tilted
state imply the cut log weight bound in every finite particle sector. -/
theorem timeCutLogWeight_le_of_variational {ι : Type*} [Fintype ι] (canonical : ι)
    (logWeight : ι → ℝ → ℝ) (density excessEnergy : ι → ℝ)
    {t β r κ C mass : ℝ} (ht : 0 < t) (hβ : 0 < β) (hC : 0 ≤ C)
    (hcoeff : C * r ^ 2 * (t / β + κ * t ^ 2 / r ^ 2) ≤ 1 / 2)
    (hcanonical : 0 ≤ logWeight canonical t) (hzero : ∀ j, logWeight j 0 ≤ 0)
    (hconvex : ∀ j, ConvexOn ℝ (Set.Icc 0 t) (logWeight j))
    (hderiv : ∀ j, HasDerivAt (logWeight j) (density j) t)
    (hdensity : ∀ j, 0 ≤ density j)
    (hthin : ∀ j, density j ≤ C * (mass + r ^ 2 * excessEnergy j))
    (htilt : ∀ j, excessEnergy j ≤
      -(logWeight j t) / β + (t / β + κ * t ^ 2 / r ^ 2) * density j)
    (sector : ι) : logWeight sector t ≤ t * (2 * C * mass) := by
  let _ : Nonempty ι := ⟨canonical⟩
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun j ↦ logWeight j t) Finset.univ_nonempty
  have hpos : 0 ≤ logWeight j t := hcanonical.trans (hmax canonical (Finset.mem_univ _))
  let cost := t / β + κ * t ^ 2 / r ^ 2
  have henergy : excessEnergy j ≤ cost * density j :=
    (htilt j).trans (add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos) hβ.le))
  have habsorb : density j ≤ C * mass + (C * r ^ 2 * cost) * density j := by
    calc
      _ ≤ C * (mass + r ^ 2 * excessEnergy j) := hthin j
      _ ≤ C * (mass + r ^ 2 * (cost * density j)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_left henergy (sq_nonneg r)) mass) hC
      _ = _ := by ring
  have hd : density j ≤ 2 * C * mass := by
    have h := mul_le_mul_of_nonneg_right hcoeff (hdensity j)
    change (C * r ^ 2 * cost) * density j ≤ (1 / 2) * density j at h
    linarith only [habsorb, h]
  have hslope := (hconvex j).slope_le_of_hasDerivAt
    (x := 0) (y := t) ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht (hderiv j)
  rw [slope_def_field, sub_zero] at hslope
  have hsecant := (div_le_iff₀ ht).mp hslope
  have hlog : logWeight j t ≤ t * density j := by linarith only [hsecant, hzero j]
  exact (hmax sector (Finset.mem_univ _)).trans (hlog.trans (mul_le_mul_of_nonneg_left hd ht.le))

/-- The cut tilt scale controls both the entropy and the gradient terms
in the absorption coefficient. -/
theorem timeCutCost_le_half {t β r κ C c : ℝ} (ht : 0 ≤ t) (hβ : 0 < β) (hr : 0 < r)
    (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hc : 0 ≤ c) (hsmall : C * (c + κ * c ^ 2) ≤ 1 / 2)
    (htime : t ≤ c * min 1 (β / r ^ 2)) : C * r ^ 2 * (t / β + κ * t ^ 2 / r ^ 2) ≤ 1 / 2 := by
  have hfirst := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (β / r ^ 2)) hc
  rw [mul_one] at hfirst
  have htc : t ≤ c := htime.trans hfirst
  have hratio : t * r ^ 2 / β ≤ c := by
    apply (div_le_iff₀ hβ).mpr
    calc
      _ ≤ (c * (β / r ^ 2)) * r ^ 2 := mul_le_mul_of_nonneg_right
        (htime.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc)) (sq_nonneg r)
      _ = _ := by rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
  have hsq : t ^ 2 ≤ c ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr htc) (add_nonneg hc ht)]
  calc
    _ = C * (t * r ^ 2 / β + κ * t ^ 2) := by
      field_simp [hβ.ne', hr.ne']
    _ ≤ C * (c + κ * c ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hratio (mul_le_mul_of_nonneg_left hsq hκ)) hC
    _ ≤ _ := hsmall

end BoseEinstein
