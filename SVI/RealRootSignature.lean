import SVI.RealRootTrace
import SVI.RankOneSignature

namespace SVI
open Polynomial

theorem realRootEval_aeval (c : ℝ) (r : ℕ) (hr : 0 < r) (q : ℝ[X]) :
    realRootEval c r hr (aeval (AdjoinRoot.root ((X-C c)^r)) q) = q.eval c := by
  rw [AdjoinRoot.aeval_eq, realRootEval_mk]

/-- A repeated real root contributes exactly sign(q(c)), not multiplicity
 times that sign, to the weighted trace-form signature. -/
theorem weightedTraceForm_realRoot_signature (c : ℝ) (r : ℕ) (hr : 0 < r) (q : ℝ[X]) :
    formSignature (weightedTraceForm ((X-C c)^r) q).toQuadraticMap = sign (q.eval c) := by
  have hf : (X-C c)^r ≠ (0 : ℝ[X]) := pow_ne_zero _ (X_sub_C_ne_zero c)
  let pb := AdjoinRoot.powerBasis hf
  letI : FiniteDimensional ℝ (AdjoinRoot ((X-C c)^r)) := Module.Finite.of_basis pb.basis
  have hQ (x : AdjoinRoot ((X-C c)^r)) :
      (weightedTraceForm ((X-C c)^r) q).toQuadraticMap x =
        ((r : ℝ)*q.eval c) * (realRootEval c r hr x)^2 := by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, weightedTraceForm_apply,
      trace_realRoot_component c r hr]
    simp only [map_mul, realRootEval_aeval]
    ring
  have hh := formSignature_rankOne (weightedTraceForm ((X-C c)^r) q).toQuadraticMap
    (realRootEval c r hr).toLinearMap 1 (by simp) ((r : ℝ)*q.eval c) hQ
  rw [hh]
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  rcases lt_trichotomy (q.eval c) 0 with h | h | h
  · simp [sign, h, not_lt_of_ge h.le, mul_neg_of_pos_of_neg hrr h,
      not_lt_of_ge (mul_neg_of_pos_of_neg hrr h).le]
  · simp [h, sign]
  · simp [sign, h, mul_pos hrr h]

end SVI
