import BoseEinstein.WarmTransportBathSegmentFubini
import BoseEinstein.CanonicalWholePeriodDisjointCoefficient

/-! Exact contraction of the actual centered singleton segment. -/

namespace BoseEinstein.MarkedSegment

open Set MeasureTheory
open scoped Classical ENNReal

noncomputable section

open private not_pow_apply_eq_of_lt_rootedCycleLength from BoseEinstein.CanonicalTerminalLongMarkMass
open private wholeCut_centeredStart from BoseEinstein.CanonicalWholePeriodCenteredRemoval

private theorem centeredSingletonCuts_injective {N : ℕ} (σ : Equiv.Perm (Fin N)) (k : ℕ) (i : Fin N)
    (hi : halfPieces k < rootedCycleLength σ i) :
    Function.Injective (fun q : ({i} : Finset (Fin N)) × Fin (2 * halfPieces k + 1) ↦
      wholeCut σ k q.1.val q.2.val) := by
  apply injective_wholeCut_of_mem_inclusive_admissible (C := {i}) (N := 1)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Subset.rfl, Finset.card_singleton _⟩, ?_⟩
    intro x hx y hy hxy
    exact (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
  · intro x hx j hj hJ
    have hx' := Finset.mem_singleton.mp hx
    rw [hx']
    exact not_pow_apply_eq_of_lt_rootedCycleLength σ i hj (hJ.trans_lt hi)

/-- The physical centered mark specifies the proper deletion segment
whose first cut is the incoming anchor. -/
def centeredOpenSegment {N : ℕ} (σ : Equiv.Perm (Fin N)) (k : ℕ) (i : Fin N)
    (hi : halfPieces k < rootedCycleLength σ i) : WholePeriodOpenSegment N (halfPieces k) := by
  refine ⟨(σ, wholePeriodCenteredStart σ k i), ?_⟩
  intro j l h
  let a : ({i} : Finset (Fin N)) := ⟨i, Finset.mem_singleton_self _⟩
  let e (u : Fin (halfPieces k + 1)) : Fin (2 * halfPieces k + 1) :=
    ⟨2 * u.val, by have := u.isLt; omega⟩
  have hCut (u : Fin (halfPieces k + 1)) :
      wholeCut σ k a.val (e u).val = (0, (σ ^ u.val) (wholePeriodCenteredStart σ k i)) := by
    rw [wholeCut_centeredStart]
    simp only [e, a]
    rw [show (2 * u.val) % 2 = 0 by omega, show (2 * u.val + 1) / 2 = u.val by omega]
  have hEq : wholeCut σ k a.val (e j).val = wholeCut σ k a.val (e l).val := by
    change (σ ^ j.val) (wholePeriodCenteredStart σ k i) = (σ ^ l.val) (wholePeriodCenteredStart σ k i) at h
    rw [hCut j, hCut l, h]
  have hh := @centeredSingletonCuts_injective _ σ k i hi (a, e j) (a, e l) hEq
  have hVal := congrArg (fun p : ({i} : Finset (Fin N)) × Fin (2 * halfPieces k + 1) ↦ p.2.val) hh
  apply Fin.ext
  change 2 * j.val = 2 * l.val at hVal
  omega

theorem centeredOpenSegment_injective {N k : ℕ} : Function.Injective
    (fun p : {q : Equiv.Perm (Fin N) × Fin N // halfPieces k < rootedCycleLength q.1 q.2} ↦
      centeredOpenSegment p.val.1 k p.val.2 p.property) := by
  intro p q h
  have hσ : p.val.1 = q.val.1 := congrArg (fun s : WholePeriodOpenSegment N (halfPieces k) ↦ s.val.1) h
  have hPos : wholePeriodCenteredStart p.val.1 k p.val.2 = wholePeriodCenteredStart q.val.1 k q.val.2 :=
    congrArg (fun s : WholePeriodOpenSegment N (halfPieces k) ↦ s.val.2) h
  rw [← hσ] at hPos
  exact Subtype.ext (Prod.ext hσ ((wholePeriodCenteredStart p.val.1 k).injective hPos))

private theorem collection_eq_of_starts_eq {N m : ℕ} {σ : Equiv.Perm (Fin N)}
    (C D : WholePeriodCollection σ m) (h : C.starts = D.starts) : C = D := by
  cases C
  cases D
  cases h
  rfl

/-- Restrict the marked free bridge kernel to its two physical pins. -/
def wholePeriodCenteredPinMass (L : SideLength) (T : Temperature) (k : ℕ)
    (A : Set (Torus L)) (R : ℝ) (α : Icc (0 : ℝ) 1) (x y : Torus L) : ℝ≥0∞ :=
  wholePeriodMarkPinnedChainMass L T k A R α ((fun _ ↦ x), (fun _ ↦ y))

theorem measurable_wholePeriodCenteredPinMass (L : SideLength) (T : Temperature) (k : ℕ)
    {A : Set (Torus L)} (hA : MeasurableSet A) (R : ℝ) (α : Icc (0 : ℝ) 1) :
    Measurable (Function.uncurry (wholePeriodCenteredPinMass L T k A R α)) := by
  have hPin : Measurable (fun p : Torus L × Torus L ↦
      (fun _ : Fin 1 ↦ p.1, fun _ : Fin 1 ↦ p.2)) :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_fst).prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_snd)
  have h := (measurable_bridgeEndpointKernel ⟨1, L⟩ (wholePeriodSegmentDuration T k)
    (measurable_wholePeriodMarkDiameterWeight L hA R α)).comp hPin
  change Measurable (fun p : Torus L × Torus L ↦
    wholePeriodMarkPinnedChainMass L T k A R α ((fun _ ↦ p.1), (fun _ ↦ p.2)))
  simp_rw [lintegral_wholePeriodMarkPieceWeight_eq_bridgeEndpointKernel L T k hA R α]
  exact h

/-- The two physical pin coordinates carry the usual endpoint volume. -/
theorem lintegral_wholePeriodCenteredPinMass_eq_endpointVolume (L : SideLength) (T : Temperature)
    (k : ℕ) {A : Set (Torus L)} (hA : MeasurableSet A) (R : ℝ) (α : Icc (0 : ℝ) 1) :
    (∫⁻ x : Torus L, ∫⁻ y : Torus L, wholePeriodCenteredPinMass L T k A R α x y) =
      ∫⁻ e, wholePeriodMarkPinnedChainMass L T k A R α e ∂EndpointVolume ⟨1, L⟩ := by
  let e := (MeasurableEquiv.funUnique (Fin 1) (Torus L)).symm
  have hPres : MeasurePreserving e volume (volume : Measure (Configuration ⟨1, L⟩)) :=
    (volume_preserving_funUnique (Fin 1) (Torus L)).symm e.symm
  let f := wholePeriodMarkPinnedChainMass L T k A R α
  let g := Function.uncurry (wholePeriodCenteredPinMass L T k A R α)
  have hg : Measurable g := measurable_wholePeriodCenteredPinMass L T k hA R α
  have hf : Measurable f := by
    rw [show f = _ from funext (lintegral_wholePeriodMarkPieceWeight_eq_bridgeEndpointKernel L T k hA R α)]
    exact measurable_bridgeEndpointKernel _ _ (measurable_wholePeriodMarkDiameterWeight L hA R α)
  exact (lintegral_prod g hg.aemeasurable).symm.trans ((hPres.prod hPres).lintegral_comp hf)

set_option maxHeartbeats 1300000 in
/-- The original closed canonical sample bounds one centered mark by a
free physical segment coupled to the exact interacting open bath. -/
theorem lintegral_fixedPermutationLoopMeasure_centeredMark_le_openBath (b : Box)
    (v : Interaction) (T : Temperature) (σ : Equiv.Perm (Fin b.particles)) (k : ℕ)
    (i : Fin b.particles) (hi : halfPieces k < rootedCycleLength σ i)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (R : ℝ) (α : Icc (0 : ℝ) 1) :
    let t := T.val⁻¹ / 2
    let m := halfPieces k
    let B := b.withParticles (b.particles - m)
    let p := centeredOpenSegment σ k i hi
    let hP : 0 < m := by unfold m halfPieces; omega
    let j := (p.encoding hP).2.1
    let τ := (p.encoding hP).2.2
    (∫⁻ q, wholePeriodMarkPieceWeight b.side k A R α (canonicalWholePeriodMarkPieces b T k i (σ, q))
        ∂fixedPermutationLoopMeasure b v t σ) ≤
      ∫⁻ x : Torus b.side, ∫⁻ y : Torus b.side,
        openRootDensity B v t j τ y x * wholePeriodCenteredPinMass b.side T k A R α x y := by
  intro t m B p hP j τ
  let S : Finset (Fin b.particles) := {i}
  let hS := centeredSingletonCuts_injective σ k i hi
  let C := wholePeriodCenteredCollection σ k S hS
  let D := p.collection hP
  have hCD : C = D := collection_eq_of_starts_eq C D (by simp [C, D, S, wholePeriodCenteredCollection,
    WholePeriodOpenSegment.collection, p, centeredOpenSegment])
  have h := lintegral_fixedPermutationLoopMeasure_centeredMarkWeights_le_segmentKernels b v T σ k S hS hA R α
  change (∫⁻ q, ∏ x : S, wholePeriodMarkPieceWeight b.side k A R α
      (canonicalWholePeriodMarkPieces b T k x.val (σ, q)) ∂fixedPermutationLoopMeasure b v t σ) ≤
    (∫⁻ z : C.ExposedArray b.side, wholePeriodBathEndpointKernel (b.withParticles (b.particles - C.starts.card * m))
      v t (C.bathEndpoints z).1 (C.bathEndpoints z).2 *
        ∏ s : C.starts, wholePeriodMarkPinnedChainMass b.side T k A R α (C.segmentEndpoints z s)
      ∂Measure.pi (fun _ ↦ (volume : Measure (Torus b.side)))) at h
  rw [hCD] at h
  have hSprod (f : S → ℝ≥0∞) : (∏ a : S, f a) = f ⟨i, Finset.mem_singleton_self _⟩ := by
    apply Finset.prod_eq_single
    · intro x _ hx
      exact (hx (Subtype.ext (Finset.mem_singleton.mp x.property))).elim
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hDprod (f : D.starts → ℝ≥0∞) : (∏ a : D.starts, f a) = f (p.startLabel hP) := by
    apply Finset.prod_eq_single
    · intro x _ hx
      exact (hx (Subtype.ext (Finset.mem_singleton.mp x.property))).elim
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  simp_rw [hSprod, hDprod] at h
  refine h.trans_eq ?_
  have hSize : b.particles - m = b.particles - D.starts.card * m := by rw [p.collection_card hP, one_mul]
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hF := p.lintegral_bathEndpoint_mul_segment_eq_openRoot hP b.side v ht _ hSize (WholePeriodOpenSegment.bathChart p.legs)
    (measurable_wholePeriodCenteredPinMass b.side T k hA R α)
  exact hF

end
end BoseEinstein.MarkedSegment
