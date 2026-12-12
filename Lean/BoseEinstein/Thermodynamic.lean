import BoseEinstein.Occupation

/-!
# Thermodynamic limit

The filter represents all ways to take \(L\) to infinity with \(N/L^3\)
tending to the specified density. An explicit approach by integer particle
numbers proves that the filter is nontrivial at positive density.
-/

namespace BoseEinstein

open Filter
open scoped Topology

noncomputable section

structure Box where
  particles : ℕ
  side : SideLength

namespace Box

def volume (b : Box) : ℝ := b.side.val ^ 3

theorem volume_pos (b : Box) : 0 < b.volume := pow_pos b.side.property 3

def density (b : Box) : ℝ := b.particles / b.volume

end Box

/-- Joint limit \(L\to\infty,\ N/L^3\to\rho\) at fixed \(\rho\). -/
def thermodynamic (ρ : ℝ) : Filter Box :=
  comap (fun b ↦ b.side.val) atTop ⊓ comap Box.density (𝓝 ρ)

theorem tendsto_side_thermodynamic (ρ : ℝ) :
    Tendsto (fun b : Box ↦ b.side.val) (thermodynamic ρ) atTop :=
  map_le_iff_le_comap.mpr inf_le_left

theorem tendsto_density_thermodynamic (ρ : ℝ) :
    Tendsto Box.density (thermodynamic ρ) (𝓝 ρ) :=
  map_le_iff_le_comap.mpr inf_le_right

private def approachBox (ρ L : ℝ) : Box where
  particles := ⌊ρ * (max 1 L) ^ 3⌋₊
  side := ⟨max 1 L, zero_lt_one.trans_le (le_max_left _ _)⟩

private theorem approachBox_side (ρ : ℝ) :
    Tendsto (fun L ↦ (approachBox ρ L).side.val) atTop atTop :=
  tendsto_atTop.2 (fun x ↦ (eventually_ge_atTop x).mono (fun L hL ↦
    hL.trans (le_max_right 1 L)))

private theorem approachBox_density {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Tendsto (fun L ↦ (approachBox ρ L).density) atTop (𝓝 ρ) := by
  have hvolume : Tendsto (fun L ↦ (approachBox ρ L).volume) atTop atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp (approachBox_side ρ)
  have hinv : Tendsto (fun L ↦ ((approachBox ρ L).volume)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hvolume
  have hclose (L : ℝ) : dist (approachBox ρ L).density ρ ≤ ((approachBox ρ L).volume)⁻¹ := by
    let b := approachBox ρ L
    have hv := b.volume_pos
    have hfloor : (b.particles : ℝ) ≤ ρ * b.volume :=
      Nat.floor_le (mul_nonneg hρ hv.le)
    have hfloor' : ρ * b.volume < (b.particles : ℝ) + 1 := Nat.lt_floor_add_one _
    have hu : b.density ≤ ρ := (div_le_iff₀ hv).mpr hfloor
    have hl : ρ < b.density + b.volume⁻¹ := by
      have h := (lt_div_iff₀ hv).mpr hfloor'
      simpa only [add_div, one_div, Box.density] using h
    change dist b.density ρ ≤ b.volume⁻¹
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [(tendsto_order.1 hinv).2 ε hε] with L hL using (hclose L).trans_lt hL

theorem thermodynamic_neBot {ρ : ℝ} (hρ : 0 ≤ ρ) : (thermodynamic ρ).NeBot := by
  have h : Tendsto (approachBox ρ) atTop (thermodynamic ρ) :=
    tendsto_inf.2 ⟨tendsto_comap_iff.2 (approachBox_side ρ),
      tendsto_comap_iff.2 (approachBox_density hρ)⟩
  exact h.neBot

theorem eventually_particles_pos {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ b in thermodynamic ρ, 0 < b.particles := by
  filter_upwards [(tendsto_order.1 (tendsto_density_thermodynamic ρ)).1 0 hρ] with b hb
  have h : 0 < (b.particles : ℝ) := by
    simpa only [Box.density, zero_mul] using (lt_div_iff₀ b.volume_pos).1 hb
  exact_mod_cast h

end
end BoseEinstein
