import BoseEinstein.WarmTransportCrossedHeldSourceReadout

/-! Exact weighted cost transfer for observed counts and the recursive route. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000

variable {b : Box} {T : Temperature} {k : ℕ} (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)
  {base depth : ℕ} (hb : 4 ≤ base) (x y : ℕ → Child base) (quota : ℕ)

local notation "X" => Torus b.side
local notation "B" => WarmTransportClosedBranch b
local notation "Tag" => WholePeriodCanonicalRecordTag b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "Out" => WarmRouteOutput base depth x y
local notation "In[" i "]" => CanonicalAvailableAnchors (rep i).recorded (rep i).1
local notation "Out[" i "]" => CanonicalAvailableAnchors (rep i).recorded (rep i).2.1
local notation "Cross[" i "]" => In[i] ≃ Out[i]
local notation "Names[" i "]" => {n : CanonicalFreeMarks (rep i).recorded ≃ In[i] //
  n (rep i).warmTransportOriginalFreeRoot = (rep i).warmTransportCrossedReservedAnchor}
local notation "base[" i "," c "]" => (rep i).warmTransportCrossedOrbitRepresentative c
local notation "st[" i "," c "]" => (rep i).crossedStitch (base[i,c]).1 (base[i,c]).2
local notation "J[" a "]" => WarmTransportReservedSelection b T k a
local notation "t[" a "," i "]" => warmTransportReservedTag b T k a i
local notation "embed[" a "," i "]" => warmTransportFreeRootClosedEnvironment b T k a t[a,i]
local notation "P[" q "," i "," c "]" =>
  wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors (rep i) (base[i,c]).1 (base[i,c]).2 q
local notation "R[" q "," a "," i "]" => warmTransportReservedPhysicalBranch b T k v r reg clearance cap visitors q a i
local notation "route[" i "," c "]" =>
  (rep i).warmTransportCrossedPhysicalRouteKernel (depth := depth) hb x y (base[i,c]).1 (base[i,c]).2 r quota
local notation "closedRoute" => warmTransportRetainedPhysicalKernel b T k r quota (depth := depth) hb x y
local notation "count[" i "," c "," home "," U "]" =>
  (st[i,c]).warmTransportObservedTerminalCount (rep i).tag.frozen r (rep i).tag.selection home U
local notation "obs[" home "," U "]" => warmTransportEnvironmentObservedTerminalCount b T k r home U
local notation "w[" α "," m "]" => wholePeriodCanonicalNormalization b v T *
  ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ α) m)
local notation "W[" α "," i "]" => warmTransportCrossedHeldWeight v α i

set_option maxHeartbeats 3600000 in
/-- The weighted crossed source has the original selected expectation of
every nonnegative measurable test of the observed count and route law. -/
theorem sum_warmTransportCrossedReservedSource_lintegral_readout (α q : ℝ) {home U : Set X}
    (hHome : MeasurableSet home) (hU : MeasurableSet U)
    {g : ℝ≥0∞ × Measure Out → ℝ≥0∞} (hG : Measurable g) :
    (∑ i : Tag, ∑ c : Cross[i], W[α,i] * ∫⁻ ξ, g (count[i,c,home,U] ξ, route[i,c] ξ) ∂P[q,i,c]) =
      ∑ a : B, w[α,a.2.2] * ∑ i : J[a],
        ∫⁻ ξ, g (obs[home,U] (embed[a,i] ξ), closedRoute (embed[a,i] ξ)) ∂(R[q,a,i]) := by
  let f (z : WarmTransportOriginalReservedSourceIndex b T k) := w[α,z.1.2.2] *
    ∫⁻ ξ, g (obs[home,U] (embed[z.1,z.2] ξ), closedRoute (embed[z.1,z.2] ξ)) ∂(R[q,z.1,z.2])
  let e := warmTransportCrossedReservedSourceEquiv (b := b) (T := T) (k := k)
  have hEq (z : WarmTransportCrossedReservedSourceIndex b T k) :
      f (e z) = w[α,(rep z.1).2.2.1] * ∫⁻ ξ, g (count[z.1,z.2.1,home,U] ξ, route[z.1,z.2.1] ξ) ∂P[q,z.1,z.2.1] := by
    obtain ⟨φ, hMap, hObs, hRoute⟩ := exists_measurePreserving_warmTransportCrossedReservedSource_readout
      v r reg clearance cap visitors (depth := depth) hb x y quota q z
    let f₀ := fun z ↦ g (obs[home,U] z, closedRoute z)
    have hMeas : Measurable f₀ := hG.comp
      ((measurable_warmTransportEnvironmentObservedTerminalCount b T k r hHome hU).prodMk (Kernel.measurable _))
    let f₁ := f₀ ∘ embed[(e z).1,(e z).2]
    have hMeas' : Measurable f₁ := hMeas.comp (measurable_warmTransportFreeRootClosedEnvironment b T k _ _)
    change w[α,(e z).1.2.2] * (∫⁻ ξ, f₁ ξ ∂(R[q,(e z).1,(e z).2])) = _
    rw [warmTransportCrossedReservedSourceEquiv_mark z, ← hMap.map_eq]
    erw [lintegral_map hMeas' hMap.measurable]
    congr 1
    apply lintegral_congr
    intro ξ
    exact congrArg g (Prod.ext (hObs home U ξ) (hRoute ξ))
  calc
    _ = ∑ z : WarmTransportCrossedReservedSourceIndex b T k, f (e z) := by
      simp only [hEq, Fintype.sum_sigma, Fintype.sum_prod_type]
      refine Finset.sum_congr (by ext i; simp only [Finset.mem_univ]) fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      change _ = ∑ _ : Names[i], w[α,(rep i).2.2.1] * ∫⁻ ξ, g (count[i,c,home,U] ξ, route[i,c] ξ) ∂P[q,i,c]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      unfold warmTransportCrossedHeldWeight WholePeriodCanonicalRawBranch.warmTransportCrossedTerminalNameCount
      rw [mul_assoc, mul_left_comm]
    _ = ∑ z : WarmTransportOriginalReservedSourceIndex b T k, f z := e.sum_comp f
    _ = _ := by rw [Fintype.sum_sigma]; unfold f; simp only [Finset.mul_sum]

end
end BoseEinstein
