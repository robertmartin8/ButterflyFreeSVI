import SVI.FiniteCertificate

namespace SVI

noncomputable def positiveAtom (f : ParameterRing) : SignFormula := .atom f .pos
noncomputable def nonnegativeAtom (f : ParameterRing) : SignFormula :=
  .or (.atom f .zero) (.atom f .pos)

@[simp] theorem positiveAtom_eval (f : ParameterRing) (p : Params) :
    (positiveAtom f).eval p = true ↔ 0 < parameterEval p f := by
  simp [positiveAtom, SignFormula.eval, sign_eq_one_iff]

@[simp] theorem nonnegativeAtom_eval (f : ParameterRing) (p : Params) :
    (nonnegativeAtom f).eval p = true ↔ 0 ≤ parameterEval p f := by
  simp only [nonnegativeAtom, SignFormula.eval, Bool.or_eq_true, decide_eq_true_eq]
  change SignType.sign (parameterEval p f) = 0 ∨ SignType.sign (parameterEval p f) = 1 ↔ _
  rw [sign_eq_zero_iff, sign_eq_one_iff]
  constructor
  · rintro (h | h) <;> linarith
  · intro h
    rcases h.eq_or_lt with he | he
    · exact Or.inl he.symm
    · exact Or.inr he

noncomputable def domainFormula : SignFormula :=
  let a : ParameterRing := MvPolynomial.X (0 : Fin 5)
  let b : ParameterRing := MvPolynomial.X (1 : Fin 5)
  let rho : ParameterRing := MvPolynomial.X (2 : Fin 5)
  let sigma : ParameterRing := MvPolynomial.X (4 : Fin 5)
  .and (positiveAtom sigma) (.and (nonnegativeAtom b) (.and (nonnegativeAtom (1-rho^2))
    (.or (.and (.atom b .zero) (positiveAtom a))
      (.and (positiveAtom b) (.or (nonnegativeAtom a)
        (positiveAtom (b^2*sigma^2*(1-rho^2)-a^2)))))))

theorem domainFormula_iff (p : Params) : domainFormula.eval p = true ↔
    0 < p.sigma ∧ 0 ≤ p.b ∧ 0 ≤ 1-p.rho^2 ∧ varianceGate p := by
  have hnonneg (x : ℝ) : (x=0 ∨ 0<x) ↔ 0≤x := by
    constructor
    · rintro (h | h) <;> linarith
    · intro h
      rcases h.eq_or_lt with he | he
      · exact Or.inl he.symm
      · exact Or.inr he
  simp only [domainFormula, positiveAtom, nonnegativeAtom, SignFormula.eval,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    SignType.pos_eq_one, SignType.zero_eq_zero, sign_eq_one_iff, sign_eq_zero_iff, hnonneg]
  simp [parameterEval, parameterValues, varianceGate, sub_pos]

/-- The entire smooth positive-variance domain with nonnegative Durrleman
factor, represented as a finite Boolean combination of polynomial signs. -/
noncomputable def fullCertificateFormula : SignFormula := .and domainFormula certificateFormula

theorem fullCertificateFormula_iff (p : Params) : fullCertificateFormula.eval p = true ↔
    0 < p.sigma ∧ 0 ≤ p.b ∧ 0 ≤ 1-p.rho^2 ∧
      (∀ k : ℝ, 0 < variance p k) ∧ (∀ k : ℝ, 0 ≤ durrleman p k) := by
  simp only [fullCertificateFormula, SignFormula.eval, Bool.and_eq_true, domainFormula_iff]
  constructor
  · rintro ⟨⟨hs,hb,hr,hg⟩,hc⟩
    exact ⟨hs,hb,hr,(varianceGate_iff p hs hb hr).mp hg,
      (certificateFormula_iff p hs hb hr hg).mp hc⟩
  · rintro ⟨hs,hb,hr,hw,hg⟩
    have hv := (varianceGate_iff p hs hb hr).mpr hw
    exact ⟨⟨hs,hb,hr,hv⟩,(certificateFormula_iff p hs hb hr hv).mpr hg⟩

end SVI
