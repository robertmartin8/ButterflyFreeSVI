import SVI.TraceForm
import SVI.ClearedSignature
import SVI.RankOneSignature

namespace SVI
open Matrix

/-- Taking a matrix in any basis preserves the quadratic-form signature. -/
theorem matrixSignature_toMatrix {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (B : LinearMap.BilinForm ℝ V) :
    matrixSignature (B.toMatrix b) = formSignature B.toQuadraticMap := by
  have hQ : (B.toMatrix b).toQuadraticForm' = B.toQuadraticMap.basisRepr b := by
    ext x
    simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply']
    rw [B.dotProduct_toMatrix_mulVec b]
    rfl
  have he : QuadraticMap.Equivalent B.toQuadraticMap (B.toMatrix b).toQuadraticForm' := by
    rw [hQ]
    exact ⟨B.toQuadraticMap.isometryEquivBasisRepr b⟩
  unfold matrixSignature formSignature
  rw [← he.sigPos_eq, ← he.sigNeg_eq]

/-- The remaining Hermite--Tarski theorem can be proved on the quotient
trace form; every matrix and signature conversion is already checked. -/
theorem hermite_signature_eq_trace_signature (f q : Polynomial ℝ) (hf : f ≠ 0) :
    signatureTest (hermite f q f.natDegree) =
      formSignature (weightedTraceForm f q).toQuadraticMap := by
  rw [signatureTest_eq_matrixSignature _ (hermite_symmetric f q f.natDegree),
    hermite_eq_traceForm_matrix f q hf]
  exact matrixSignature_toMatrix (AdjoinRoot.powerBasis hf).basis (weightedTraceForm f q)

end SVI
