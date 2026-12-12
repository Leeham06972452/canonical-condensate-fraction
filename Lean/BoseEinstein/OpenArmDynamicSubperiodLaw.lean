import BoseEinstein.OpenArmDynamicFreezeLaw
import BoseEinstein.OpenArmSubperiodFreezeLaw

/-! # Physical subperiod slices with the dynamically reconstructed frozen bath -/
namespace BoseEinstein.OpenArmFreezeContext

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

variable {b : Box} {Ω B P V : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
  [DiscreteMeasurableSpace B] [Fintype B] [Fintype P] [Fintype V] [DecidableEq P] [DecidableEq V]

private abbrev Arm (B : Type*) := OpenArmPhysicalArm B

/-- Expose an actual terminal branch of the subperiod law, weighting its
record by the outer heat density and both frozen half-branch densities.
Each surviving arm sees the actual recorded bath in its path test. -/
theorem map_restrict_subperiod_dynamicFreeze
    (assign : Fin 2 → Equiv.Perm (Fin b.particles))
    (trajectory : (Fin b.particles × Fin 2) → Ω → Arm B → ConfigurationPath 1 b.side)
    (exterior : Ω → Fin 2 → ConfigurationPath b.particles b.side)
    (hm : ∀ j, Measurable (fun p : Ω × Arm B ↦ trajectory j p.1 p.2)) (hext : Measurable exterior)
    (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 ≤ r) (heat : Ω → ℝ≥0∞) (hHeat : Measurable heat)
    (G : OpenArmDynamicFreezeGeometry Ω (Fin b.particles) B P V b.side) {S F : Finset (Fin b.particles)}
    (hFS : F ⊆ S) (ends : Ω → Fin b.particles → Fin 2 → Torus b.side) (he : Measurable ends) (fill : Arm B)
    (ν : Measure Ω) [SFinite ν] (κ : (Fin b.particles × Fin 2) → Kernel Ω (Arm B)) [∀ j, IsMarkovKernel (κ j)] :
    let funFactor (d : Fin 2) := (subperiodArmPieces F d (assign d) trajectory hm).factor subperiodArmInterval v r
    let w (j : RemainingArm F) (q : (Ω × (FrozenArm F → Arm B)) × Arm B) :=
      funFactor 0 (.inr (.inl j)) q.1 (fun _ ↦ q.2) * funFactor 1 (.inr (.inl j)) q.1 (fun _ ↦ q.2)
    let D (q : Ω × (FrozenArm F → Arm B)) :=
      (heat q.1 * (interactionPathWeight b v l (exterior q.1 0) * interactionPathWeight b v l (exterior q.1 1))) *
        (funFactor 0 (.inl ()) q (fun _ ↦ fill) * funFactor 1 (.inl ()) q (fun _ ↦ fill))
    let J (q : (Ω × (FrozenArm F → Arm B)) × (RemainingArm F → Arm B)) :=
      (∏ e, funFactor 0 (.inr (.inr e)) q.1 q.2) * ∏ e, funFactor 1 (.inr (.inr e)) q.1 q.2
    let record := ν ⊗ₘ openArmProductKernel (fun j : FrozenArm F ↦ κ j.val)
    let live := (openArmProductKernel (fun j : RemainingArm F ↦ κ j.val)).comap Prod.fst measurable_fst
    let survivor := live.withDensity (fun z y ↦
      (univ.pi (G.allowedArms S F ends fill z)).indicator (fun a ↦ ∏ j, w j (z, a j)) y)
    (((ν ⊗ₘ openArmProductKernel κ).withDensity
      (fun p ↦ heat p.1 * subperiodFreezeWeight assign trajectory exterior v l r p)).restrict
        {p | G.terminalSet S ends p = F}).map (exposeFrozenArmArray F) =
      (((record.restrict (G.validRecords S F ends fill)).withDensity D) ⊗ₘ survivor).withDensity J := by
  intro factor w D J record live survivor
  let Z := Ω × (FrozenArm F → Arm B)
  let Y := RemainingArm F → Arm B
  have hMeas (d : Fin 2) (j : Unit ⊕ (RemainingArm F ⊕ Sym2 (RemainingArm F))) :
      Measurable (fun q : Z × Y ↦ factor d j q.1 q.2) :=
    (subperiodArmPieces F d (assign d) trajectory hm).measurable_factor subperiodArmInterval v r j
  let insertArm (q : Z × Arm B) : Z × Y := (q.1, fun _ ↦ q.2)
  have hmArm : Measurable insertArm :=
    measurable_fst.prodMk (Measurable.of_eval fun _ ↦ measurable_snd)
  have hw (j : RemainingArm F) : Measurable (w j) := by
    have one (d : Fin 2) : Measurable (fun q : Z × Arm B ↦ factor d (.inr (.inl j)) q.1 (fun _ ↦ q.2)) := by
      change Measurable ((fun q : Z × Y ↦ factor d (.inr (.inl j)) q.1 q.2) ∘ insertArm)
      exact (hMeas d (.inr (.inl j))).comp hmArm
    exact (one 0).mul (one 1)
  have hBound (j : RemainingArm F) (q : Z × Arm B) : w j q ≤ 1 := by
    exact mul_le_one'
      ((subperiodArmPieces F 0 (assign 0) trajectory hm).factor_le_one subperiodArmInterval v r
        (.inr (.inl j)) q.1 (fun _ ↦ q.2))
      ((subperiodArmPieces F 1 (assign 1) trajectory hm).factor_le_one subperiodArmInterval v r
        (.inr (.inl j)) q.1 (fun _ ↦ q.2))
  let insertRecord (q : Z) : Z × Y := (q, fun _ ↦ fill)
  have hPull : Measurable insertRecord := measurable_id.prodMk measurable_const
  have hExt (d : Fin 2) : Measurable (fun q : Z ↦ interactionPathWeight b v l (exterior q.1 d)) :=
    (measurable_interactionPathWeight b v l).comp ((measurable_pi_apply d).comp (hext.comp measurable_fst))
  have hHeatRecord : Measurable (fun q : Z ↦ heat q.1) := hHeat.comp measurable_fst
  have hFrozen (d : Fin 2) : Measurable (fun q : Z ↦ factor d (.inl ()) q (fun _ ↦ fill)) := by
    change Measurable ((fun q : Z × Y ↦ factor d (.inl ()) q.1 q.2) ∘ insertRecord)
    exact (hMeas d (.inl ())).comp hPull
  have hD : Measurable D := ((hHeatRecord.mul ((hExt 0).mul (hExt 1)))).mul ((hFrozen 0).mul (hFrozen 1))
  have hJ : Measurable J := (Finset.measurable_prod _ (fun e _ ↦ hMeas 0 (.inr (.inr e)))).mul
    (Finset.measurable_prod _ (fun e _ ↦ hMeas 1 (.inr (.inr e))))
  let W (p : Ω × ((Fin b.particles × Fin 2) → Arm B)) :=
    heat p.1 * subperiodFreezeWeight assign trajectory exterior v l r p
  have hFactor (p : Ω × ((Fin b.particles × Fin 2) → Arm B)) :
      let q := exposeFrozenArmArray F p
      W p = (∏ j, w j (q.1, q.2 j)) * (D q.1 * J q) := by
    intro q
    let single (d : Fin 2) := ∏ j, factor d (.inr (.inl j)) q.1 (fun _ ↦ q.2 j)
    let frozen (d : Fin 2) := factor d (.inl ()) q.1 (fun _ ↦ fill)
    let pairs (d : Fin 2) := ∏ e, factor d (.inr (.inr e)) q.1 q.2
    let H := heat p.1 * (interactionPathWeight b v l (exterior p.1 0) *
      interactionPathWeight b v l (exterior p.1 1))
    have hHalf (d : Fin 2) : interactionPathWeight b v r (subperiodArmConfiguration d (assign d) trajectory p) =
        single d * (frozen d * pairs d) := by
      convert (subperiodArmPieces F d (assign d) trajectory hm).interactionPathWeight_eq_factors
        subperiodArmInterval v hr subperiodArmInterval_cover (subperiodArmConfiguration d (assign d) trajectory p)
        q.1 q.2 fill (subperiodArmConfiguration_piecePath F d (assign d) trajectory hm p) using 1
      congr!
    have hSingle : (∏ j, w j (q.1, q.2 j)) = single 0 * single 1 :=
      Finset.prod_mul_distrib
    have hRecord : D q.1 = H * (frozen 0 * frozen 1) := rfl
    have hMutual : J q = pairs 0 * pairs 1 := rfl
    have hReorder (x a₀ a₁ b₀ b₁ c₀ c₁ : ℝ≥0∞) :
        x * ((a₀ * (b₀ * c₀)) * (a₁ * (b₁ * c₁))) =
          (a₀ * a₁) * ((x * (b₀ * b₁)) * (c₀ * c₁)) := by ac_rfl
    calc
      W p = H * (interactionPathWeight b v r (subperiodArmConfiguration 0 (assign 0) trajectory p) *
          interactionPathWeight b v r (subperiodArmConfiguration 1 (assign 1) trajectory p)) :=
        (mul_assoc _ _ _).symm
      _ = H * ((single 0 * (frozen 0 * pairs 0)) * (single 1 * (frozen 1 * pairs 1))) :=
        congrArg (H * ·) (congrArg₂ (· * ·) (hHalf 0) (hHalf 1))
      _ = (single 0 * single 1) * ((H * (frozen 0 * frozen 1)) * (pairs 0 * pairs 1)) :=
        hReorder H (single 0) (single 1) (frozen 0) (frozen 1) (pairs 0) (pairs 1)
      _ = _ := congrArg₂ (· * ·) hSingle.symm (congrArg₂ (· * ·) hRecord.symm hMutual.symm)
  exact G.map_weighted_restrict_terminalSet_eq hFS ends he fill ν κ w hw hBound
    (W := W) (D := D) (J := J) hD hJ (fun p _ ↦ hFactor p)

end
end BoseEinstein.OpenArmFreezeContext

namespace BoseEinstein.OpenArmFreezeContext

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

variable {b : Box} {Ω B P V : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
  [DecidableEq P] [DecidableEq V]

/-- A subperiod branch law in its recorded coordinates, including both the
frozen-record density and the conditional law of surviving arms. -/
def subperiodDynamicSliceLaw
    (assign : Fin 2 → Equiv.Perm (Fin b.particles))
    (trajectory : (Fin b.particles × Fin 2) → Ω → OpenArmPhysicalArm B → ConfigurationPath 1 b.side)
    (exterior : Ω → Fin 2 → ConfigurationPath b.particles b.side)
    (hm : ∀ j, Measurable (fun p : Ω × OpenArmPhysicalArm B ↦ trajectory j p.1 p.2))
    (v : Interaction) (l r : ℝ) (heat : Ω → ℝ≥0∞)
    (G : OpenArmDynamicFreezeGeometry Ω (Fin b.particles) B P V b.side) (S F : Finset (Fin b.particles))
    (ends : Ω → Fin b.particles → Fin 2 → Torus b.side) (fill : OpenArmPhysicalArm B)
    (ν : Measure Ω) (κ : (Fin b.particles × Fin 2) → Kernel Ω (OpenArmPhysicalArm B)) [∀ j, IsMarkovKernel (κ j)] :
    Measure ((Ω × (FrozenArm F → OpenArmPhysicalArm B)) × (RemainingArm F → OpenArmPhysicalArm B)) :=
  let factor (d : Fin 2) := (subperiodArmPieces F d (assign d) trajectory hm).factor subperiodArmInterval v r
  let w (j : RemainingArm F) (q : (Ω × (FrozenArm F → OpenArmPhysicalArm B)) × OpenArmPhysicalArm B) :=
    factor 0 (.inr (.inl j)) q.1 (fun _ ↦ q.2) * factor 1 (.inr (.inl j)) q.1 (fun _ ↦ q.2)
  let D (q : Ω × (FrozenArm F → OpenArmPhysicalArm B)) :=
    (heat q.1 * (interactionPathWeight b v l (exterior q.1 0) * interactionPathWeight b v l (exterior q.1 1))) *
      (factor 0 (.inl ()) q (fun _ ↦ fill) * factor 1 (.inl ()) q (fun _ ↦ fill))
  let J (q : (Ω × (FrozenArm F → OpenArmPhysicalArm B)) × (RemainingArm F → OpenArmPhysicalArm B)) :=
    (∏ e, factor 0 (.inr (.inr e)) q.1 q.2) * ∏ e, factor 1 (.inr (.inr e)) q.1 q.2
  let record := ν ⊗ₘ openArmProductKernel (fun j : FrozenArm F ↦ κ j.val)
  let live := (openArmProductKernel (fun j : RemainingArm F ↦ κ j.val)).comap Prod.fst measurable_fst
  let survivor := live.withDensity (fun z y ↦
    (univ.pi (G.allowedArms S F ends fill z)).indicator (fun a ↦ ∏ j, w j (z, a j)) y)
  (((record.restrict (G.validRecords S F ends fill)).withDensity D) ⊗ₘ survivor).withDensity J

variable [DiscreteMeasurableSpace B] [Fintype B] [Fintype P] [Fintype V]

/-- Assemble all terminal branches of the original subperiod law on the
observation space whose coordinates depend on the terminal frozen set. -/
theorem map_subperiodDynamicFreeze_eq_sum
    (assign : Fin 2 → Equiv.Perm (Fin b.particles))
    (trajectory : (Fin b.particles × Fin 2) → Ω → OpenArmPhysicalArm B → ConfigurationPath 1 b.side)
    (exterior : Ω → Fin 2 → ConfigurationPath b.particles b.side)
    (hm : ∀ j, Measurable (fun p : Ω × OpenArmPhysicalArm B ↦ trajectory j p.1 p.2)) (hext : Measurable exterior)
    (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 ≤ r) (heat : Ω → ℝ≥0∞) (hHeat : Measurable heat)
    (G : OpenArmDynamicFreezeGeometry Ω (Fin b.particles) B P V b.side) (S : Finset (Fin b.particles))
    (ends : Ω → Fin b.particles → Fin 2 → Torus b.side) (he : Measurable ends) (fill : OpenArmPhysicalArm B)
    (ν : Measure Ω) [SFinite ν] (κ : (Fin b.particles × Fin 2) → Kernel Ω (OpenArmPhysicalArm B))
    [∀ j, IsMarkovKernel (κ j)] :
    ((ν ⊗ₘ openArmProductKernel κ).withDensity
      (fun p ↦ heat p.1 * subperiodFreezeWeight assign trajectory exterior v l r p)).map (G.observe S ends) =
      ∑ F : S.powerset, (subperiodDynamicSliceLaw assign trajectory exterior hm v l r heat G S F.val ends fill ν κ).map
        (tagFreezeOutcome S F) := by
  apply G.map_observe_eq_sum S ends he fill
  intro F
  exact map_restrict_subperiod_dynamicFreeze assign trajectory exterior hm hext v l hr heat hHeat G
    (Finset.mem_powerset.mp F.property) ends he fill ν κ

end
end BoseEinstein.OpenArmFreezeContext
