import BoseEinstein.CanonicalCloseProbeAffineMoment
import BoseEinstein.CanonicalCloseProbeScales

/-! # The dilute close-pair test with the physical auxiliary probes -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical ENNReal Topology

open private sparseMeshCenter_mem from BoseEinstein.SparseFieldTorusSmoothingMesh

noncomputable section

/-- The uniform cut occupation moment for the concrete nearly unit parent mesh,
the concrete dilute child subdivision, and the manuscript's logarithmic tilt. -/
def canonicalColdCloseProbeMomentBound (b : Box) (v : Interaction) (T : Temperature)
    {k : ℕ} (S : Finset (Child k)) (u : ℝ) (M : ℝ≥0∞) : Prop :=
  let m := ⌈b.side.val⌉₊
  let n := closeProbeSubdivision u
  ∀ hn : 0 < n,
    letI : NeZero (n ^ 3) := ⟨(pow_pos hn 3).ne'⟩
    ∀ (index : Child n ≃ ZMod (n ^ 3)) (shape : Finset (ZMod (n ^ 3))),
      shape.card = closeProbeSelectedCount u →
      ∀ (s : Fin 3 → Bool) (offset : Child m → ZMod (n ^ 3)),
        (∫⁻ x, ENNReal.ofReal (Real.exp (closeProbeTilt u * cutProbeCount b
          (closeChildProbeRegion b.side hn index shape S (200 * torusMeshWidth b.side k) s offset) x))
          ∂canonicalCutLaw b v T) ≤ M ^ S.card

set_option maxHeartbeats 1500000 in
/-- A fixed per-site moment cost suffices at every sufficiently small dilute
parameter, uniformly over the volume, mesh, three cut phases and witness size. -/
theorem eventually_canonicalColdCloseFailure_le_of_probeMoment {M p : ℝ≥0∞}
    (hM : M ≠ ∞) (hp : 0 < p) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ (b : Box) (v : Interaction) (T : Temperature),
      1 ≤ b.side.val → 0 < interactionPartitionFunction b v T →
      ∀ {l r : ℝ}, 0 < l → (hr : 0 < r) → l + r = T.val⁻¹ / 2 →
      ∀ {k : ℕ}, 0 < k → 2 ≤ torusMeshWidth b.side k →
      ∀ (V : Finset GoodSiteWitness.Position) (hValid : ∀ w ∈ V, ∀ j, w j < k)
        (anchorCap visitorCap : ℕ),
      (V.Nonempty → canonicalColdCloseProbeMomentBound b v T (subperiodWitnessSites V hValid) u M) →
      ∀ phase : Fin 3,
        canonicalSubperiodLiftedMeasure b v T l hr {x | ∀ w ∈ V, subperiodFineSiteTest (m := k)
          (canonicalSubperiodSiteCloseFailure b r (torusMeshWidth b.side k) u (u ^ (1 / 16 : ℝ))
            anchorCap visitorCap phase) x w} ≤ p ^ V.card := by
  let q : ℕ := 402
  let D : ℕ := (2 * q + 1) ^ 3 * 8
  filter_upwards [eventually_closeProbeParameters_dominate_packing (W := 1 / 2) (by norm_num)
    D (by positivity) hM hp, eventually_closeProbeClearance_uniform_parentMesh] with u hParms hClear
  intro b v T hSide hZ l r hl hr ht k hk hRadius V hValid anchorCap visitorCap hMoment phase
  refine measure_canonicalSubperiodWitness_closeFailure_le_pow b v T hl hr ht hZ V hValid
    (torusMeshWidth b.side k) u (u ^ (1 / 16 : ℝ)) anchorCap visitorCap p phase ?_
  intro S hS
  have hV : V.Nonempty := Finset.card_pos.mp ((card_subperiodWitnessSites V hValid) ▸ Finset.card_pos.mpr hS)
  let m := ⌈b.side.val⌉₊
  let n := closeProbeSubdivision u
  let s := closeProbeSelectedCount u
  let z := closeProbeTilt u
  obtain ⟨hn, _, hs, hz, _, hGain, hScale, _⟩ := hParms
  have hm : 0 < m := Nat.ceil_pos.mpr b.side.property
  let : NeZero (n ^ 3) := ⟨(pow_pos hn 3).ne'⟩
  let : MeasurableSpace (ZMod (n ^ 3)) := ⊤
  let : DiscreteMeasurableSpace (ZMod (n ^ 3)) := ⟨fun _ ↦ trivial⟩
  obtain ⟨index, shape, hShape⟩ := exists_closeProbeCyclicShape hn hs
  have hGeom : 2 * (200 * torusMeshWidth b.side k) + 3 * torusMeshWidth b.side m <
      (q : ℝ) * torusMeshWidth b.side k := (closeProbe_parentMeshGeometry b.side hSide hRadius).2
  have hBase : ((shape.card : ℝ≥0∞) / (Fintype.card (ZMod (n ^ 3)) : ℝ≥0∞)) *
      ENNReal.ofReal (Real.exp (2 * z)) = ENNReal.ofReal ((s : ℝ) / (n : ℝ) ^ 3 * Real.exp (2 * z)) := by
    have hDen : 0 < (n : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hn) 3
    rw [hShape, ZMod.card, Nat.cast_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos hDen,
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  refine measure_canonicalSubperiod_closeFailure_le_pow_of_childProbes b v T hl hr ht hZ hm hn hk
    index shape S hS (torusMeshWidth b.side k) u (u ^ (1 / 16 : ℝ)) anchorCap visitorCap
    (hClear b.side hSide) q hGeom (fun i _ ↦ sparseMeshCenter_mem b.side hk i) hz M p ?_ ?_ ?_ phase
  · exact hMoment hV hn index shape hShape
  · rw [hBase]
    exact hGain
  · rw [hBase]
    exact hScale

end
end BoseEinstein
