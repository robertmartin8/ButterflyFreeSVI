import SVI.Denominators

namespace SVI
open Polynomial

/-- The concrete companion matrix really is multiplication by the residue
class of X in the full quotient algebra. No irreducibility or squarefreeness
is imposed. -/
theorem companion_eq_leftMulMatrix (f : ℝ[X]) (hf : f ≠ 0) :
    companion f f.natDegree =
      Algebra.leftMulMatrix (AdjoinRoot.powerBasis hf).basis (AdjoinRoot.root f) := by
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  rw [show AdjoinRoot.root f = (AdjoinRoot.powerBasis hf).gen from rfl,
    (AdjoinRoot.powerBasis hf).leftMulMatrix]
  ext i j
  simp only [companion, scaledCompanion, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, PowerBasis.minpolyGen_eq, AdjoinRoot.minpoly_powerBasis_gen,
    coeff_mul_C, AdjoinRoot.powerBasis_dim]
  split_ifs <;> simp [hl]
  ring

theorem companion_charpoly (f : ℝ[X]) (hf : f ≠ 0) :
    (companion f f.natDegree).charpoly = f * C f.leadingCoeff⁻¹ := by
  rw [companion_eq_leftMulMatrix f hf]
  exact (charpoly_leftMulMatrix (AdjoinRoot.powerBasis hf)).trans
    (AdjoinRoot.minpoly_powerBasis_gen hf)

/-- Every matrix power computes the trace of the corresponding quotient
algebra element, including nilpotent directions at multiple roots. -/
theorem trace_companion_pow_eq_algebraTrace (f : ℝ[X]) (hf : f ≠ 0) (r : ℕ) :
    Matrix.trace ((companion f f.natDegree)^r) =
      Algebra.trace ℝ (AdjoinRoot f) ((AdjoinRoot.root f)^r) := by
  rw [companion_eq_leftMulMatrix f hf]
  change Matrix.trace (((Algebra.leftMulMatrix (AdjoinRoot.powerBasis hf).basis)
    (AdjoinRoot.root f))^r) = _
  rw [← map_pow]
  exact (Algebra.trace_eq_matrix_trace (AdjoinRoot.powerBasis hf).basis _).symm

end SVI
