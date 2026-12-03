import Mathlib

/-!
# Prime values of binary quadratic polynomials in the positive quadrant

Source: https://mathoverflow.net/questions/475058
Hypotheses: Iwaniec, Acta Arithmetica 24 (1974), Theorem 1(i), p. 435.
Credit: @proxical
-/

namespace OMA.S_mo_475058

-- uses note #549066

/-- The coefficients of the binary polynomial a x² + b x y + c y² + e x + f y + g. -/
structure BinaryQuadratic where
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ
  f : ℤ
  g : ℤ

def BinaryQuadratic.eval (P : BinaryQuadratic) (x y : ℤ) : ℤ :=
  P.a * x ^ 2 + P.b * x * y + P.c * y ^ 2 + P.e * x + P.f * y + P.g

def BinaryQuadratic.degreeTwo (P : BinaryQuadratic) : Prop :=
  P.a ≠ 0 ∨ P.b ≠ 0 ∨ P.c ≠ 0

def BinaryQuadratic.primitive (P : BinaryQuadratic) : Prop :=
  ∀ d : ℕ, d ∣ P.a.natAbs → d ∣ P.b.natAbs → d ∣ P.c.natAbs →
    d ∣ P.e.natAbs → d ∣ P.f.natAbs → d ∣ P.g.natAbs → d = 1

/-- For a polynomial of degree two, reducibility over ℚ is equivalent to a factorization
into two affine linear polynomials. These six equations compare their product with P. -/
def BinaryQuadratic.irreducibleOverRat (P : BinaryQuadratic) : Prop :=
  ¬ ∃ (u v w r s t : ℚ),
    (P.a : ℚ) = u * r ∧ (P.b : ℚ) = u * s + v * r ∧ (P.c : ℚ) = v * s ∧
    (P.e : ℚ) = u * t + w * r ∧ (P.f : ℚ) = v * t + w * s ∧ (P.g : ℚ) = w * t

/-- Linear independence of the two partial derivatives. Their coefficient matrix has rational
entries, so the independence condition is equivalent over ℚ and ℝ. -/
def BinaryQuadratic.essentiallyBivariate (P : BinaryQuadratic) : Prop :=
  ∀ u v : ℚ,
    2 * (P.a : ℚ) * u + (P.b : ℚ) * v = 0 →
    (P.b : ℚ) * u + 2 * (P.c : ℚ) * v = 0 →
    (P.e : ℚ) * u + (P.f : ℚ) * v = 0 → u = 0 ∧ v = 0

def BinaryQuadratic.smallDiscriminant (P : BinaryQuadratic) : ℤ :=
  P.b ^ 2 - 4 * P.a * P.c

def BinaryQuadratic.largeDiscriminant (P : BinaryQuadratic) : ℤ :=
  P.a * P.f ^ 2 - P.b * P.e * P.f + P.c * P.e ^ 2 + P.smallDiscriminant * P.g

def BinaryQuadratic.iwaniecCaseOne (P : BinaryQuadratic) : Prop :=
  P.degreeTwo ∧ P.primitive ∧ P.irreducibleOverRat ∧
    (∀ bound : ℕ, ∃ x y : ℤ, (bound : ℤ) < P.eval x y ∧ Odd (P.eval x y)) ∧
    P.essentiallyBivariate ∧
    (P.largeDiscriminant = 0 ∨ ∃ s : ℤ, P.smallDiscriminant = s ^ 2)

/-- The affirmative form of the question asks whether Iwaniec's hypotheses in case (i)
give infinitely many prime values when both inputs are positive integers. -/
theorem main :
    ∀ P : BinaryQuadratic, P.iwaniecCaseOne →
    ∀ bound : ℕ, ∃ p : ℕ, bound < p ∧ p.Prime ∧
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ P.eval x y = (p : ℤ) := by
  sorry

end OMA.S_mo_475058
