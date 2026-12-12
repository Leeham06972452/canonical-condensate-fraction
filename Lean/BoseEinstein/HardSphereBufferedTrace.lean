import BoseEinstein.HardSphereHeatAnnihilation
import BoseEinstein.BufferedSpectralSum
import BoseEinstein.HardSphereGibbs

/-!
# Mixed sector trace for hard-sphere heat buffers

Consecutive smeared annihilators connect the full sector to its bath.
Their operator norms multiply, so the normalized mixed spectral trace
is bounded by the partition-function ratio and a power of the
single-packet norm bound.
-/

namespace BoseEinstein

open scoped InnerProductSpace

noncomputable section

/-- Remove the particles selected for the free buffers, beginning with
the last heat packet. -/
def hardSphereHeatAnnihilationProduct (b : Box) (a : ℝ) (m : ℕ) {t : ℝ}
    (ht : 0 < t) (hL : 1 ≤ b.side.val) :
    (k : ℕ) → (Fin k → Torus b.side) →
      HardSphereL2 (b.withParticles (m + k)) a →L[ℂ] HardSphereL2 (b.withParticles m) a
  | 0, _ => ContinuousLinearMap.id ℂ (HardSphereL2 (b.withParticles m) a)
  | k + 1, x => (hardSphereHeatAnnihilationProduct b a m ht hL k (Fin.init x)).comp
      (hardSphereBathAnnihilation b (m + k) (Fin.last (m + k)) a
        (freeHeatPacket b.side ht hL (x (Fin.last k))) MeasurableSet.univ)

theorem completeSpace_hardSphereSector (b : Box) (a : ℝ) :
    CompleteSpace (HardSphereL2 b a) := inferInstance

set_option maxHeartbeats 900000 in
/-- Each removed particle costs at most one factor of the uniform
single-packet bound. -/
theorem exists_uniform_norm_hardSphereHeatAnnihilationProduct_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∃ M : ℝ, 0 < M ∧ ∀ (b : Box), a / 4 ≤ b.side.val → ∀ (hL : 1 ≤ b.side.val)
      (m k : ℕ) (x : Fin k → Torus b.side),
      ContinuousLinearMap.opNorm (σ₁₂ := RingHom.id ℂ)
        (E := HardSphereL2 (b.withParticles (m + k)) a) (F := HardSphereL2 (b.withParticles m) a)
        (hardSphereHeatAnnihilationProduct b a m ht hL k x) ≤ M ^ k := by
  obtain ⟨M, hM, hOp⟩ := exists_uniform_norm_hardSphereHeatAnnihilation_le ha ht
  refine ⟨M, hM, ?_⟩
  intro b hb hL m k x
  apply ContinuousLinearMap.opNorm_le_bound (σ₁₂ := RingHom.id ℂ)
    (E := HardSphereL2 (b.withParticles (m + k)) a) (F := HardSphereL2 (b.withParticles m) a)
      _ (pow_nonneg hM.le k)
  intro ψ
  induction k with
  | zero => simp [hardSphereHeatAnnihilationProduct]
  | succ k ih =>
    let U := hardSphereBathAnnihilation b (m + k) (Fin.last (m + k)) a
      (freeHeatPacket b.side ht hL (x (Fin.last k))) MeasurableSet.univ
    have hU : ‖U ψ‖ ≤ M * ‖ψ‖ := by
      have h := ContinuousLinearMap.le_opNorm (σ₁₂ := RingHom.id ℂ)
        (E := HardSphereL2 (b.withParticles (m + k + 1)) a) (F := HardSphereL2 (b.withParticles (m + k)) a) U ψ
      exact h.trans (mul_le_mul_of_nonneg_right (hOp b hb hL (m + k) (Fin.last (m + k)) (x (Fin.last k)))
        (norm_nonneg ψ))
    change ‖hardSphereHeatAnnihilationProduct b a m ht hL k (Fin.init x) (U ψ)‖ ≤ _
    calc
      _ ≤ M ^ k * ‖U ψ‖ := ih (Fin.init x) (U ψ)
      _ ≤ M ^ k * (M * ‖ψ‖) := mul_le_mul_of_nonneg_left hU (pow_nonneg hM.le k)
      _ = _ := by rw [pow_succ, mul_assoc]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 90000 in
/-- For the physical hard-sphere Hamiltonians the mixed buffered trace
has the partition-ratio bound at the three-quarter-period cut. -/
theorem exists_uniform_hardSphereBufferedTrace_div_partition_le
    (a : {a : ℝ // 0 < a}) (T : Temperature) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Box), a.val / 4 ≤ b.side.val → ∀ (hL : 1 ≤ b.side.val)
      (m k : ℕ) (x y : Fin k → Torus b.side),
      let A := b.withParticles m
      let B := b.withParticles (m + k)
      let ZA := partitionFunction (hardSphereEigenenergy A a) T
      let ZB := partitionFunction (hardSphereEigenenergy B a) T
      let ht : 0 < T.val⁻¹ / 8 := div_pos (inv_pos.2 T.property) (by norm_num)
      let D := hardSphereHeatAnnihilationProduct b a.val m ht hL k x
      let E := hardSphereHeatAnnihilationProduct b a.val m ht hL k y
      0 < ZA → 0 < ZB →
        ‖∑' p, bufferedSpectralEntry (H := HardSphereL2 A a.val) (K := HardSphereL2 B a.val)
          (hardSphereEigenbasis A a) (hardSphereEigenbasis B a)
          (boltzmannWeight (hardSphereEigenenergy A a) T)
          (boltzmannWeight (hardSphereEigenenergy B a) T) D E (3 / 4) p‖ /
          ZB ≤ C ^ k * (ZA / ZB) ^ (3 / 4 : ℝ) := by
  let ht : 0 < T.val⁻¹ / 8 := div_pos (inv_pos.2 T.property) (by norm_num)
  obtain ⟨M, hM, hBound⟩ := exists_uniform_norm_hardSphereHeatAnnihilationProduct_le a.property ht
  refine ⟨M * M, mul_pos hM hM, ?_⟩
  intro b hb hL m k x y
  dsimp only
  intro hA hB
  let A := b.withParticles m
  let B := b.withParticles (m + k)
  let D := hardSphereHeatAnnihilationProduct b a.val m ht hL k x
  let E := hardSphereHeatAnnihilationProduct b a.val m ht hL k y
  have : CompleteSpace (HardSphereL2 A a.val) := completeSpace_hardSphereSector A a.val
  have : CompleteSpace (HardSphereL2 B a.val) := completeSpace_hardSphereSector B a.val
  have h := buffered_boltzmannTrace_div_partition_le
    (H := HardSphereL2 A a.val) (K := HardSphereL2 B a.val)
    (hardSphereEigenbasis A a) (hardSphereEigenbasis B a)
    (hardSphereEigenbasis A a).orthonormal (hardSphereEigenbasis B a).orthonormal
    (hardSphereEigenenergy A a) (hardSphereEigenenergy B a) T
    (hardSphereBoltzmannTrace A a T).1 (hardSphereBoltzmannTrace B a T).1 hA hB D E
    (pow_pos hM k) (pow_pos hM k) (hBound b hb hL m k x) (hBound b hb hL m k y)
    (s := 3 / 4) (by norm_num) (by norm_num)
  simpa only [mul_pow] using h

end
end BoseEinstein
