import SVI.Companion

namespace SVI
open Polynomial

/-- The matrix entries are those of the weighted quotient-algebra trace
pairing in its power basis. -/
theorem hermite_entry_eq_trace (f q : ℝ[X]) (hf : f ≠ 0)
    (i j : Fin f.natDegree) :
    hermite f q f.natDegree i j =
      Algebra.trace ℝ (AdjoinRoot f)
        ((aeval (AdjoinRoot.root f) q) * (AdjoinRoot.root f)^(i.val+j.val)) := by
  unfold hermite
  simp_rw [trace_companion_pow_eq_algebraTrace f hf]
  rw [aeval_def, eval₂_eq_sum, sum_def, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [mul_assoc, ← pow_add, ← Algebra.smul_def, map_smul, smul_eq_mul]
  congr 2
  rw [Nat.add_comm]

/-- Weighted trace bilinear form on the full quotient, including nilpotents. -/
noncomputable def weightedTraceForm (f q : ℝ[X]) :
    LinearMap.BilinForm ℝ (AdjoinRoot f) :=
  (Algebra.traceForm ℝ (AdjoinRoot f)).compl₁₂
    (Algebra.lmul ℝ (AdjoinRoot f) (aeval (AdjoinRoot.root f) q)) LinearMap.id

theorem weightedTraceForm_apply (f q : ℝ[X]) (x y : AdjoinRoot f) :
    weightedTraceForm f q x y =
      Algebra.trace ℝ (AdjoinRoot f) (aeval (AdjoinRoot.root f) q * x * y) := by
  simp [weightedTraceForm, Algebra.traceForm_apply]

theorem hermite_eq_traceForm_matrix (f q : ℝ[X]) (hf : f ≠ 0) :
    hermite f q f.natDegree =
      (weightedTraceForm f q).toMatrix (AdjoinRoot.powerBasis hf).basis := by
  ext i j
  rw [hermite_entry_eq_trace f q hf]
  simp only [LinearMap.BilinForm.toMatrix_apply, weightedTraceForm_apply,
    PowerBasis.coe_basis, AdjoinRoot.powerBasis_gen, pow_add, mul_assoc]

end SVI
