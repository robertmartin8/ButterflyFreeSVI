import SVI.Denominators
import SVI.MatrixSignature

namespace SVI
open Polynomial

theorem hermite_symmetric (f q : ℝ[X]) (n : ℕ) : (hermite f q n).IsSymm := by
  ext i j
  simp [hermite, Matrix.transpose_apply, Nat.add_comm]

/-- Clearing all companion denominators preserves the exact signature test. -/
theorem clearedHermite_signature (f q : ℝ[X]) (n : ℕ)
    (hf : f.leadingCoeff ≠ 0) (hn : n ≤ 9) (hq : q.natDegree ≤ 22) :
    signatureTest (clearedHermite f q n) = signatureTest (hermite f q n) := by
  rw [clearedHermite_eq_smul f q n hf hn hq]
  exact signatureTest_smul_pos _ (hermite_symmetric f q n) _ (clearing_factor_pos f hf)

theorem derivative_size_bound (P : ℝ[X]) (hd : P.natDegree ≤ 10) :
    P.derivative.natDegree ≤ 9 := by
  have hh := natDegree_derivative_le P
  omega

theorem weight_size_bound (P : ℝ[X]) (hd : P.natDegree ≤ 10) (i : Fin 4) :
    (![X^2*P^2, X*P^2, X^2*P, X*P] i).natDegree ≤ 22 := by
  fin_cases i <;> dsimp
  all_goals
    have h1 := @natDegree_mul_le ℝ _ (X^2) (P^2)
    have h2 := @natDegree_mul_le ℝ _ X (P^2)
    have h3 := @natDegree_mul_le ℝ _ (X^2) P
    have h4 := @natDegree_mul_le ℝ _ X P
    have hp := @natDegree_pow_le ℝ _ P 2
    simp only [natDegree_X_pow, natDegree_X] at *
    omega

theorem certificateMatrix_signature (P : ℝ[X]) (hd : P.natDegree ≤ 10)
    (hn : P.natDegree ≠ 0) (i : Fin 4) :
    signatureTest (certificateMatrices P i) =
      signatureTest (hermite P.derivative (![X^2*P^2, X*P^2, X^2*P, X*P] i)
        P.derivative.natDegree) := by
  have hf : P.derivative.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
    (derivative_ne_zero.mpr hn)
  have hh := clearedHermite_signature P.derivative
    (![X^2*P^2, X*P^2, X^2*P, X*P] i) P.derivative.natDegree hf
    (derivative_size_bound P hd) (weight_size_bound P hd i)
  fin_cases i <;> simpa [certificateMatrices] using hh

end SVI
