import SVI.Assembly
import SVI.Admissibility

namespace SVI
open Polynomial

/-- The analytic finite-critical-point certificate, with the constant and
zero cases included. The determinant replacement is proved separately. -/
noncomputable def criticalCertificate (P : ℝ[X]) : Prop :=
  if P.natDegree = 0 then 0 ≤ P.coeff 0
  else 0 < P.leadingCoeff ∧ 0 ≤ P.eval 0 ∧ badCriticalCount P = 0

theorem criticalCertificate_iff (P : ℝ[X]) :
    criticalCertificate P ↔ ∀ t : ℝ, 0 < t → 0 ≤ P.eval t := by
  unfold criticalCertificate
  split_ifs with hd
  · rw [eq_C_of_natDegree_eq_zero hd]
    simp only [coeff_C_zero, eval_C]
    exact ⟨fun h _ _ => h, fun h => h 1 (by norm_num)⟩
  · have hdeg : 0 < P.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)
    rw [badCriticalCount_eq_zero_iff P hdeg]
    exact (polynomial_nonneg_criterion P hdeg).symm

/-- All SVI degree branches under the exact polynomial variance gate. -/
theorem svi_criticalCertificate_iff (p : Params) (hs : 0 < p.sigma)
    (hb : 0 ≤ p.b) (hr : 0 ≤ 1-p.rho^2) (hg : varianceGate p) :
    criticalCertificate (polynomial p) ↔ ∀ k : ℝ, 0 ≤ durrleman p k := by
  rw [criticalCertificate_iff,
    durrleman_nonneg_iff p hs ((varianceGate_iff p hs hb hr).mp hg)]
  simp only [eval_polynomial]

end SVI
