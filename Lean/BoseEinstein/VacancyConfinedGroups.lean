import BoseEinstein.VacancyGroupExterior
import BoseEinstein.FreePinnedGroupLaw

/-!
# Separation of confined groups in the hard-sphere path weight
-/

namespace BoseEinstein

open Set
open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

private theorem staysAllowed_pair {N : ℕ} {L : SideLength} {a : ℝ} {ω : ConfigurationPath N L}
    (h : ω ∈ staysAllowed N L a) (s : Time) {i j : Fin N} (hij : i ≠ j) :
    a < torusDistance L (ω s i) (ω s j) := by
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact h (mem_range_self s) i j h'
  · rw [torusDistance_comm]
    exact h (mem_range_self s) j i h'

set_option maxHeartbeats 1100000 in
/-- With separated confinement balls, the full hard-core path constraint
equals the exterior constraint and the separate group constraints
against those exterior paths. -/
theorem staysAllowed_confined_groups_iff (b : Box) {ι : Type*} {n₀ : ℕ} (n : ι → ℕ)
    (e : (Σ i, Fin (n i)) ⊕ Fin n₀ ≃ Fin b.particles) (a : ℝ)
    (R : ι → ℝ) (z : ι → Torus b.side)
    (hSep : ∀ i j, i ≠ j → R i + R j + a ≤ torusDistance b.side (z i) (z j))
    (ω : ConfigurationPath b.particles b.side) :
    let Y := restrictConfigurationPath b (fun j ↦ e (.inr j)) ω
    let X (i : ι) := restrictConfigurationPath b (fun j ↦ e (.inl ⟨i, j⟩)) ω
    (ω ∈ staysAllowed b.particles b.side a ∧
        ∀ i, X i ∈ pathsPositionsIn (b.withParticles (n i)) {w | torusDistance b.side w (z i) < R i}) ↔
      Y ∈ staysAllowed n₀ b.side a ∧
        ∀ i, X i ∈ confinedVacancyGroupAcceptance (b.withParticles (n i)) a (R i) (z i) Y := by
  intro Y X
  constructor
  · rintro ⟨hω, hConf⟩
    constructor
    · rintro _ ⟨s, rfl⟩ i j hij
      exact staysAllowed_pair hω s (e.injective.ne (Sum.inr_injective.ne hij.ne))
    · intro i
      refine ⟨?_, hConf i, ?_⟩
      · rintro _ ⟨s, rfl⟩ u v huv
        have hne : e (.inl ⟨i, u⟩) ≠ e (.inl ⟨i, v⟩) := by
          intro h
          have hEq : (⟨i, u⟩ : Σ i : ι, Fin (n i)) = ⟨i, v⟩ :=
            Sum.inl_injective (e.injective h)
          exact huv.ne (@sigma_mk_injective ι (fun l ↦ Fin (n l)) i u v hEq)
        exact staysAllowed_pair hω s hne
      · intro s u j
        exact staysAllowed_pair hω s (e.injective.ne (by simp))
  · rintro ⟨hY, hAccept⟩
    refine ⟨?_, fun i ↦ (hAccept i).2.1⟩
    rintro _ ⟨s, rfl⟩ i j hij
    have hPair (i j : (Σ i, Fin (n i)) ⊕ Fin n₀) (hij : i ≠ j) :
        a < torusDistance b.side (ω s (e i)) (ω s (e j)) := by
      rcases i with (⟨p, u⟩ | u) <;> rcases j with (⟨q, v⟩ | v)
      · by_cases hpq : p = q
        · subst q
          exact staysAllowed_pair (hAccept p).1 s (fun h ↦ hij (by rw [h]))
        · have hU : torusDistance b.side (X p s u) (z p) < R p := (hAccept p).2.1 (mem_range_self s) u
          have hV : torusDistance b.side (X q s v) (z q) < R q := (hAccept q).2.1 (mem_range_self s) v
          have h₁ := torusDistance_triangle b.side (z p) (X p s u) (z q)
          have h₂ := torusDistance_triangle b.side (X p s u) (X q s v) (z q)
          rw [torusDistance_comm b.side (z p) (X p s u)] at h₁
          change a < torusDistance b.side (X p s u) (X q s v)
          linarith [hSep p q hpq]
      · exact (hAccept p).2.2 s u v
      · rw [torusDistance_comm]
        exact (hAccept q).2.2 s v u
      · exact staysAllowed_pair hY s (fun h ↦ hij (by rw [h]))
    change a < torusDistance b.side (ω s i) (ω s j)
    simpa only [e.apply_symm_apply] using
      hPair (e.symm i) (e.symm j) (e.symm.injective.ne hij.ne)

end
end BoseEinstein
