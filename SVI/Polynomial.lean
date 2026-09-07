import SVI.Reduction

namespace SVI
open Polynomial

noncomputable def polyD : ℝ[X] := 1 + X^2
noncomputable def polyA (p : Params) : ℝ[X] :=
  C (p.b*p.sigma*(1+p.rho))*X^2 + C (2*p.a)*X + C (p.b*p.sigma*(1-p.rho))
noncomputable def polyB (p : Params) : ℝ[X] :=
  C p.b * (C (1+p.rho)*X^2 - C (1-p.rho))
noncomputable def polyK (p : Params) : ℝ[X] := C p.sigma*X^2 + C (2*p.m)*X - C p.sigma
noncomputable def polynomial (p : Params) : ℝ[X] :=
  C (4*p.sigma)*polyD*(2*polyA p*polyD - polyK p*polyB p)^2 -
    C p.sigma*polyA p*(polyB p)^2*polyD*(polyA p + C 8*X) +
    C (64*p.b)*X^3*(polyA p)^2

theorem eval_polynomial (p : Params) (t : ℝ) :
    (polynomial p).eval t = numerator p t := by
  simp [polynomial, polyD, polyA, polyB, polyK, numerator, D, A, B, K]

theorem degree_le_ten (p : Params) : (polynomial p).natDegree ≤ 10 := by
  unfold polynomial polyD polyA polyB polyK
  compute_degree

theorem coeff_zero (p : Params) :
    (polynomial p).coeff 0 = p.b^2*p.sigma^3*(1-p.rho)^2*(4-p.b^2*(1-p.rho)^2) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_polynomial]
  unfold numerator A B K D
  ring

theorem coeff_ten (p : Params) :
    (polynomial p).coeff 10 = p.b^2*p.sigma^3*(1+p.rho)^2*(4-p.b^2*(1+p.rho)^2) := by
  unfold polynomial polyD polyA polyB polyK
  compute_degree <;> norm_num
  ring

end SVI
