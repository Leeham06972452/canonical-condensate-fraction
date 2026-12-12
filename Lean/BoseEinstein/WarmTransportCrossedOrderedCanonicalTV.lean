import BoseEinstein.WarmTransportCrossedCanonicalRouteTV

/-! The conditional ordered Gibbs route comparison on the exact
canonical terminal label law. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2950000
set_option synthInstance.maxHeartbeats 195000

variable {b : Box} {T : Temperature} {k m : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "D" => WholePeriodCanonicalRawBranch.recorded p
local notation "In" => CanonicalAvailableAnchors D p.1
local notation "Out" => CanonicalAvailableAnchors D p.2.1
local notation "base[" cross "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative p cross
local notation "st[" cross "]" => WholePeriodCanonicalRawBranch.crossedStitch p (base[cross]).1 (base[cross]).2
local notation "active[" cross "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedFreeMark p
  (base[cross]).1 (base[cross]).2
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k
  (WholePeriodCanonicalRawBranch.stitch p) (WholePeriodCanonicalRawBranch.tag p)
local notation "rem[" cross "," j "]" => OpenArmWholePeriodStitch.RootRemovedFreezeRecord
  (st[cross]) F (active[cross] j)
local notation "tags[" cross "," j "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag p
  (base[cross]).1 (base[cross]).2 j
local notation "marks[" cross "," route "]" => Function.Embedding.trans route active[cross]
local notation "outside[" cross "," route "," j "," hj "]" =>
  WholePeriodCanonicalRawBranch.warmTransportCrossedAuxiliaryTag_notMem p
    (base[cross]).1 (base[cross]).2 route j hj
local notation "held[" cross "," route "," j "," hj "]" =>
  OpenArmWholePeriodStitch.WarmTransportOrderedHeld st[cross] tags[cross,j] marks[cross,route]
    outside[cross,route,j,hj]
local notation "X" => Torus b.side
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "ν" => Measure.pi (fun _ : Fin m ↦ (volume : Measure X))
local notation "e₀" => @deletionRouteSplitFirst X _ m
local notation "e₁" => @deletionRouteSplitLast X _ m

/-- The original canonical remainder readout has the conditional route
TV bound on the common physical held record. Its conditional name
kernels are precisely those in the exact positive label factorization. -/
theorem warmTransportCrossedOrderedRoute_canonical_totalVariation_le
    (cross : In ≃ Out) (route : Fin (m + 1) ↪ In) (j : In) (hj : j ∉ Set.range route)
    (ξ : Measure held[cross,route,j,hj]) [IsProbabilityMeasure ξ]
    (W₀ W₁ : held[cross,route,j,hj] × (Fin (m + 1) → X) → ℝ)
    (hW₀ : Measurable W₀) (hW₁ : Measurable W₁)
    (hW₀₀ : ∀ q, 0 ≤ W₀ q) (hW₁₀ : ∀ q, 0 ≤ W₁ q)
    (hPos₀ : ∀ᵐ a ∂ξ, 0 < ∫ u, W₀ (a, u) ∂ρ) (hPos₁ : ∀ᵐ a ∂ξ, 0 < ∫ u, W₁ (a, u) ∂ρ)
    {δ : ℝ}
    (hClose : ∀ᵐ a ∂ξ, (∫ y, |deletionRouteMarginalDensity ν volume e₀ W₀ (a, y) -
      deletionRouteMarginalDensity ν volume e₁ W₁ (a, y)| ∂ν) ≤ δ) :
    let erase := (st[cross]).warmTransportOrderedRouteErase tags[cross,j] marks[cross,route] outside[cross,route,j,hj]
    let P₀ : Measure rem[cross,route 0] :=
      (ξ ⊗ₘ deletionExteriorConditional ρ W₀).map (fun q ↦ erase 0 (q.1, Fin.tail q.2))
    let P₁ : Measure rem[cross,route (Fin.last m)] :=
      (ξ ⊗ₘ deletionExteriorConditional ρ W₁).map (fun q ↦ erase (Fin.last m) (q.1, Fin.init q.2))
    ∃ (hP₀ : IsFiniteMeasure P₀) (hP₁ : IsFiniteMeasure P₁),
      letI := hP₀
      letI := hP₁
      ((p.warmTransportCrossedErasedNameKernel cross (route 0) ∘ₘ P₀).toSignedMeasure -
        (p.warmTransportCrossedErasedNameKernel cross (route (Fin.last m)) ∘ₘ P₁).toSignedMeasure).totalVariation univ ≤
          ENNReal.ofReal δ := by
  intro erase P₀ P₁
  let st := st[cross]
  let tag := tags[cross,j]
  let mark := marks[cross,route]
  let hRoot := outside[cross,route,j,hj]
  let R : rem[cross,route 0] ≃ᵐ rem[cross,route (Fin.last m)] :=
    st.warmTransportOrderedRouteComplement tag mark
  have hPhysical := st.warmTransportOrderedRoute_totalVariation_le tag mark hRoot ξ W₀ W₁
    hW₀ hW₁ hW₀₀ hW₁₀ hPos₀ hPos₁ id measurable_id hClose
  let U : Measure (held[cross,route,j,hj] × (Fin (m + 1) → X)) := ξ ⊗ₘ deletionExteriorConditional ρ W₁
  have hErase : Measurable (fun q : held[cross,route,j,hj] × (Fin (m + 1) → X) ↦
      erase (Fin.last m) (q.1, Fin.init q.2)) := by
    have hInit : Measurable (Fin.init : (Fin (m + 1) → X) → Fin m → X) := by
      have h := (e₁).measurable.fst
      simpa only [deletionRouteSplitLast_apply] using h
    exact (st.measurable_warmTransportOrderedRouteErase tag mark hRoot (Fin.last m)).comp
      (measurable_fst.prodMk (hInit.comp measurable_snd))
  let Q := U.map (fun q ↦ R.symm (erase (Fin.last m) (q.1, Fin.init q.2)))
  have hQ : P₁.map R.symm = Q := Measure.map_map R.symm.measurable hErase
  obtain ⟨hFin₀, hFinQ, hBound⟩ := hPhysical
  let _ : IsFiniteMeasure P₀ := hFin₀
  let _ : IsFiniteMeasure Q := hFinQ
  have hBack : Q.map R = P₁ := by
    erw [← hQ, Measure.map_map R.measurable R.symm.measurable]
    have hId : (R : _ → _) ∘ R.symm = id := funext R.apply_symm_apply
    rw [hId, Measure.map_id]
  have hFin₁ : IsFiniteMeasure P₁ := hBack ▸ inferInstanceAs (IsFiniteMeasure (Q.map R))
  let _ : IsFiniteMeasure P₁ := hFin₁
  have hSigned : P₁.toSignedMeasure.map R.symm = Q.toSignedMeasure := by
    erw [← deletion_toSignedMeasure_map R.symm.measurable]
    ext S hS
    rw [Measure.toSignedMeasure_apply_measurable hS, Measure.toSignedMeasure_apply_measurable hS, measureReal_def,
      measureReal_def, hQ]
  refine ⟨hFin₀, hFin₁, p.warmTransportCrossedErasedNameKernel_totalVariation_le cross route P₀ P₁ ?_⟩
  change (P₀.toSignedMeasure - P₁.toSignedMeasure.map R.symm).totalVariation univ ≤ _
  rw [hSigned]
  exact hBound

end
end BoseEinstein.WholePeriodCanonicalRawBranch
