import SVI.SignFormula

namespace SVI
open Polynomial

noncomputable def degreeProgram : ℕ → SignProgram (ℕ × SignType)
  | 0 => (signQuery (universalPolynomial.coeff 0)).bind fun s => .pure (0,s)
  | n+1 => .query (universalPolynomial.coeff (n+1))
      (.pure (n+1,.neg)) (degreeProgram n) (.pure (n+1,.pos))

theorem universalCoefficient_eval (p : Params) (r : ℕ) :
    parameterEval p (universalPolynomial.coeff r) = (polynomial p).coeff r := by
  rw [← coeff_map, universalPolynomial_eval]

theorem degreeProgram_eval (p : Params) (n : ℕ) (hn : (polynomial p).natDegree ≤ n) :
    (degreeProgram n).eval p =
      ((polynomial p).natDegree, SignType.sign (polynomial p).leadingCoeff) := by
  induction n with
  | zero =>
    have hd : (polynomial p).natDegree = 0 := Nat.eq_zero_of_le_zero hn
    simp [degreeProgram, SignProgram.eval_bind, SignProgram.eval,
      universalCoefficient_eval, leadingCoeff, hd]
  | succ n ih =>
    simp only [degreeProgram, SignProgram.eval, universalCoefficient_eval]
    cases hs : SignType.sign ((polynomial p).coeff (n+1)) with
    | zero =>
      have hz : (polynomial p).coeff (n+1) = 0 := sign_eq_zero_iff.mp hs
      have hd : (polynomial p).natDegree ≤ n := by
        by_contra h
        have he : (polynomial p).natDegree = n+1 := by omega
        have hne : polynomial p ≠ 0 := by intro h; simp [h] at he
        have hc : (polynomial p).coeff (n+1) ≠ 0 := by
          rw [← he, coeff_natDegree]
          exact leadingCoeff_ne_zero.mpr hne
        exact hc hz
      exact ih hd
    | neg =>
      have hneg : (polynomial p).coeff (n+1) < 0 := sign_eq_neg_one_iff.mp hs
      have hd := natDegree_eq_of_le_of_coeff_ne_zero hn (ne_of_lt hneg)
      simp only [leadingCoeff, hd, hs]
    | pos =>
      have hpos : 0 < (polynomial p).coeff (n+1) := sign_eq_one_iff.mp hs
      have hd := natDegree_eq_of_le_of_coeff_ne_zero hn (ne_of_gt hpos)
      simp only [leadingCoeff, hd, hs]

end SVI
