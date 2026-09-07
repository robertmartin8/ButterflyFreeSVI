import SVI.QuotientProduct

namespace SVI
open Polynomial

/-- Changing the defining polynomial by a unit preserves the weighted trace
form, including its degenerate directions. -/
theorem weightedTraceForm_associated_equivalent (f g q : ℝ[X])
    (h : Associated f g) :
    QuadraticMap.Equivalent (weightedTraceForm f q).toQuadraticMap
      (weightedTraceForm g q).toQuadraticMap := by
  let e := AdjoinRoot.algEquivOfAssociated ℝ f g h
  refine ⟨{ e.toLinearEquiv with map_app' := ?_ }⟩
  intro x
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, weightedTraceForm_apply]
  rw [← Algebra.trace_eq_of_algEquiv e]
  simp only [map_mul, ← aeval_algHom_apply]
  simp only [e, AdjoinRoot.algEquivOfAssociated_root]
  rfl

theorem weightedTraceForm_associated_signature (f g q : ℝ[X])
    (h : Associated f g) :
    formSignature (weightedTraceForm f q).toQuadraticMap =
      formSignature (weightedTraceForm g q).toQuadraticMap :=
  formSignature_eq_of_equivalent (weightedTraceForm_associated_equivalent f g q h)

end SVI
