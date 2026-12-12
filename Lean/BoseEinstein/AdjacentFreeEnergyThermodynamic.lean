import BoseEinstein.AdjacentFreeEnergySecants
import BoseEinstein.TraceFromEigen
import BoseEinstein.PathRestriction

/-!
# Adjacent canonical free energies in the thermodynamic limit

A defect of order inverse volume in the adjacent free energies gives
one-sided secants with a vanishing span error. This is the discrete-to-
thermodynamic step in the comparison of particle numbers.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- The canonical free energy `-T log Z`. -/
def canonicalFreeEnergy (b : Box) (v : Interaction) (T : Temperature) : ℝ :=
  -T.val * Real.log (interactionPartitionFunction b v T)

private theorem tendsto_inv_volume (d : ℝ) :
    Tendsto (fun b : Box ↦ b.volume⁻¹) (thermodynamic d) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp (tendsto_side_thermodynamic d))

theorem tendsto_floor_span (d t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun b : Box ↦ (⌊t * b.volume⌋₊ : ℝ) / b.volume) (thermodynamic d) (𝓝 t) := by
  have hL : Tendsto (fun b : Box ↦ t - b.volume⁻¹) (thermodynamic d) (𝓝 t) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_inv_volume d)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds
    (Eventually.of_forall fun b ↦ ?_) (Eventually.of_forall fun b ↦ ?_)
  · apply (le_div_iff₀ b.volume_pos).mpr
    rw [sub_mul, inv_mul_cancel₀ b.volume_pos.ne']
    linarith [Nat.lt_floor_add_one (t * b.volume)]
  · exact (div_le_iff₀ b.volume_pos).mpr (Nat.floor_le (mul_nonneg ht b.volume_pos.le))

private theorem tendsto_predecessor_density {d : ℝ} (hd : 0 < d) :
    Tendsto (fun b : Box ↦ ((b.particles - 1 : ℕ) : ℝ) / b.volume) (thermodynamic d) (𝓝 d) := by
  have h : Tendsto (fun b : Box ↦ b.density - b.volume⁻¹) (thermodynamic d) (𝓝 d) := by
    simpa only [sub_zero] using (tendsto_density_thermodynamic d).sub (tendsto_inv_volume d)
  apply h.congr'
  filter_upwards [eventually_particles_pos hd] with b hb
  rw [Nat.cast_sub hb, Nat.cast_one, sub_div, one_div, Box.density]

theorem tendsto_box_withParticles_of_density {d d' : ℝ} {n : Box → ℕ}
    (hn : Tendsto (fun b : Box ↦ (n b : ℝ) / b.volume) (thermodynamic d) (𝓝 d')) :
    Tendsto (fun b : Box ↦ b.withParticles (n b)) (thermodynamic d) (thermodynamic d') :=
  tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_side_thermodynamic d), tendsto_comap_iff.2 hn⟩

set_option maxHeartbeats 650000 in
/-- The finite-volume upper defect of order `1/V` forces the derivative
and the adjacent free-energy limit whenever the specific limit is convex. -/
theorem thermodynamic_adjacentFreeEnergy_of_particleDefect
    (F : Box → ℝ) {f : ℝ → ℝ} {D d : ℝ} (hd : d ∈ Ioo 0 D)
    (hf : ConvexOn ℝ (Ioo 0 D) f)
    (hLim : ∀ x ∈ Ioo 0 D, Tendsto (fun b : Box ↦ F b / b.volume) (thermodynamic x) (𝓝 (f x)))
    {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C)
    (hDef : ∀ᶠ b in thermodynamic d, ∀ i : ℕ, d - η ≤ (i : ℝ) / b.volume →
      (i : ℝ) / b.volume ≤ d + η →
      adjacentDifference (fun n ↦ F (b.withParticles n)) (i + 1) ≤
        adjacentDifference (fun n ↦ F (b.withParticles n)) i + C / b.volume) :
    HasDerivAt f (deriv f d) d ∧
      Tendsto (fun b : Box ↦ F b - F (b.withParticles (b.particles - 1)))
        (thermodynamic d) (𝓝 (deriv f d)) := by
  let _ := thermodynamic_neBot hd.1.le
  let A (b : Box) := F b - F (b.withParticles (b.particles - 1))
  have hd' : d ∈ interior (Ioo 0 D) := by simpa only [interior_Ioo] using hd
  suffices hBounds : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ L R : Box → ℝ,
        Tendsto L (thermodynamic d) (𝓝 (slope f d (d + t) - C * t)) ∧
        Tendsto R (thermodynamic d) (𝓝 (slope f d (d - t) + C * t)) ∧
        ∀ᶠ b in thermodynamic d, L b ≤ A b ∧ A b ≤ R b by
    obtain ⟨hD, hAdj⟩ := adjacentDifference_tendsto_of_convex_secants A hf hd' C hBounds
    rw [hD.deriv]
    exact ⟨hD, hAdj⟩
  let τ := min η (min d (D - d))
  have hτ : 0 < τ := lt_min hη (lt_min hd.1 (sub_pos.mpr hd.2))
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (eventually_lt_nhds hτ).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with t ht htτ
  have ht₀ : 0 < t := ht
  have htη : t < η := htτ.trans_le (min_le_left _ _)
  have htd : t < d := htτ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htD : t < D - d := htτ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let j (b : Box) := b.particles - 1
  let m (b : Box) := ⌊t * b.volume⌋₊
  let a (b : Box) := (m b : ℝ) / b.volume
  let b₀ (b : Box) := b.withParticles (j b)
  let bL (b : Box) := b.withParticles (j b - m b)
  let bR (b : Box) := b.withParticles (b.particles + m b)
  have hj := tendsto_predecessor_density hd.1
  have ha : Tendsto a (thermodynamic d) (𝓝 t) := tendsto_floor_span d t ht₀.le
  have hMJ : ∀ᶠ b in thermodynamic d, m b ≤ j b := by
    filter_upwards [(tendsto_order.1 (hj.sub ha)).1 0 (sub_pos.mpr htd)] with b hb
    exact Nat.cast_le.mp ((div_lt_div_iff_of_pos_right b.volume_pos).mp (sub_pos.mp hb)).le
  have hmPos : ∀ᶠ b in thermodynamic d, 0 < m b := by
    filter_upwards [(tendsto_order.1 ha).1 0 ht₀] with b hb
    exact Nat.cast_pos.mp (by simpa only [zero_mul] using (lt_div_iff₀ b.volume_pos).1 hb)
  have hb₀ : Tendsto b₀ (thermodynamic d) (thermodynamic d) :=
    tendsto_box_withParticles_of_density hj
  have hDL : Tendsto (fun b : Box ↦ (j b - m b : ℕ) / b.volume) (thermodynamic d) (𝓝 (d - t)) := by
    apply (hj.sub ha).congr'
    filter_upwards [hMJ] with b hb
    rw [Nat.cast_sub hb, sub_div]
  have hbL : Tendsto bL (thermodynamic d) (thermodynamic (d - t)) :=
    tendsto_box_withParticles_of_density hDL
  have hbR : Tendsto bR (thermodynamic d) (thermodynamic (d + t)) := by
    apply tendsto_box_withParticles_of_density
    simpa only [Nat.cast_add, add_div, Box.density] using (tendsto_density_thermodynamic d).add ha
  have hF₀ := (hLim d hd).comp hb₀
  have hFL := (hLim (d - t) ⟨sub_pos.mpr htd, (sub_lt_self d ht₀).trans hd.2⟩).comp hbL
  have hFR := (hLim (d + t) ⟨hd.1.trans (lt_add_of_pos_right d ht₀), by linarith⟩).comp hbR
  let L (b : Box) := (F (bR b) / b.volume - F b / b.volume) / a b - C * a b
  let R (b : Box) := (F (b₀ b) / b.volume - F (bL b) / b.volume) / a b + C * a b
  have hCt : Tendsto (fun b ↦ C * a b) (thermodynamic d) (𝓝 (C * t)) :=
    tendsto_const_nhds.mul ha
  refine ⟨L, R, ?_, ?_, ?_⟩
  · have hS : d + t - d = t := by ring
    rw [slope_def_field, hS]
    exact (((hFR.sub (hLim d hd)).div ha ht₀.ne').sub hCt)
  · have hS : d - t - d = -t := by ring
    rw [slope_def_field, hS, div_neg, ← neg_div, neg_sub]
    exact (((hF₀.sub hFL).div ha ht₀.ne').add hCt)
  · have hLocalL := (tendsto_order.1 hDL).1 (d - η) (by linarith)
    have hLocalR := (tendsto_order.1 (hj.add ha)).2 (d + η) (by linarith)
    filter_upwards [hDef, hMJ, hmPos, hLocalL, hLocalR, eventually_particles_pos hd.1] with b hb hMJ hmp hll hrr hn
    have hdV : 0 ≤ C / b.volume := div_nonneg hC b.volume_pos.le
    have hWindow (i : ℕ) (hi₁ : j b - m b ≤ i) (hi₂ : i < j b + m b) :=
      hb i (hll.le.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi₁) b.volume_pos.le))
        ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hi₂.le) b.volume_pos.le).trans
          (by rw [Nat.cast_add, add_div]; exact hrr.le))
    have hSecant := adjacentDifference_between_secants (fun n ↦ F (b.withParticles n)) hmp hMJ hdV hWindow
    have hPN : j b + 1 = b.particles := Nat.succ_pred_eq_of_pos hn
    have hSelf : b.withParticles b.particles = b := by cases b; rfl
    have hDiv (u v : ℝ) : (u / b.volume - v / b.volume) / a b = (u - v) / (m b : ℝ) := by
      dsimp only [a]
      field_simp [b.volume_pos.ne', (Nat.cast_pos.mpr hmp : 0 < (m b : ℝ)).ne']
    have hErr : C * a b = (m b : ℝ) * (C / b.volume) := by dsimp only [a]; ring
    simpa only [L, R, A, hDiv, hErr, bR, bL, b₀, adjacentDifference, hPN, hSelf] using hSecant

end
end BoseEinstein
