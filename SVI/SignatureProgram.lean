import SVI.SignFormula

namespace SVI
open Polynomial

noncomputable def symbolicCoeffList (n : ℕ) (Q : Polynomial ParameterRing) : List ParameterRing :=
  (List.range (n+1)).reverse.map Q.coeff

def signVariationsList (ss : List SignType) : ℕ :=
  ((ss.filter (· ≠ 0)).destutter (· ≠ ·)).length - 1

noncomputable def variationProgram (n : ℕ) (Q : Polynomial ParameterRing) : SignProgram ℕ :=
  (signListProgram (symbolicCoeffList n Q)).bind fun ss => .pure (signVariationsList ss)

theorem variationProgram_eval (p : Params) (n : ℕ) (Q : Polynomial ParameterRing)
    (hd : (Q.map (parameterEval p)).degree = n) :
    (variationProgram n Q).eval p = (Q.map (parameterEval p)).signVariations := by
  have hc : (Q.map (parameterEval p)).coeff = fun r => parameterEval p (Q.coeff r) := by
    funext r
    exact coeff_map _ _
  simp [variationProgram, SignProgram.eval_bind, SignProgram.eval, symbolicCoeffList,
    signVariationsList, signVariations, coeffList, hd, List.map_map, hc]
  rfl

noncomputable def signatureProgram (n : ℕ) (i : Fin 4) : SignProgram ℤ :=
  let Q := (universalMatrices n i).charpoly
  (variationProgram n Q).bind fun v =>
    (variationProgram n (Q.comp (-X))).bind fun w => .pure ((v : ℤ) - (w : ℤ))

theorem signatureProgram_eval (p : Params) (n : ℕ) (i : Fin 4) :
    (signatureProgram n i).eval p =
      signatureTest ((universalMatrices n i).map (parameterEval p)) := by
  have hd : ((universalMatrices n i).charpoly.map (parameterEval p)).degree = n := by
    rw [← Matrix.charpoly_map, Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
  have hd' : (((universalMatrices n i).charpoly.comp (-X)).map (parameterEval p)).degree = n := by
    simpa only [map_comp, Polynomial.map_neg, map_X, degree_comp_neg_X] using hd
  simp only [signatureProgram, SignProgram.eval_bind, variationProgram_eval p n _ hd,
    variationProgram_eval p n _ hd', SignProgram.eval, signatureTest,
    Matrix.charpoly_map, map_comp, Polynomial.map_neg, map_X]

noncomputable def countProgram (n : ℕ) : SignProgram ℤ :=
  (signatureProgram n 0).bind fun a =>
    (signatureProgram n 1).bind fun b =>
      (signatureProgram n 2).bind fun c =>
        (signatureProgram n 3).bind fun d => .pure (a+b-c-d)

theorem countProgram_eval (p : Params) :
    (countProgram (polynomial p).derivative.natDegree).eval p = matrixCountFour (polynomial p) := by
  simp only [countProgram, SignProgram.eval_bind, signatureProgram_eval, universalMatrices_eval,
    SignProgram.eval, matrixCountFour]

end SVI
