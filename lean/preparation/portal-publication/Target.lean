import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Fin

open Polynomial
open scoped BigOperators

noncomputable def SaganSwansonBottomHeavy.qInteger (a : ℕ) : ℕ[X] :=
  ∑ j ∈ Finset.range a, X ^ j

/-- S[0,k] = delta_{0,k}; S[n+1,k] = S[n,k-1] + [k] S[n,k]. -/
noncomputable def SaganSwansonBottomHeavy.S : ℕ → ℤ → ℕ[X]
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k =>
      if k < 0 then 0 else
        SaganSwansonBottomHeavy.S n (k - 1) +
          SaganSwansonBottomHeavy.qInteger k.toNat * SaganSwansonBottomHeavy.S n k

/-- c[0,k] = delta_{0,k}; c[n+1,k] = c[n,k-1] + [n] c[n,k]. -/
noncomputable def SaganSwansonBottomHeavy.c : ℕ → ℤ → ℕ[X]
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k =>
      SaganSwansonBottomHeavy.c n (k - 1) +
        SaganSwansonBottomHeavy.qInteger n * SaganSwansonBottomHeavy.c n k

/-- SB[0,k] = delta_{0,k}; SB[n+1,k] = SB[n,k-1] + [2k+1] SB[n,k]. -/
noncomputable def SaganSwansonBottomHeavy.SB : ℕ → ℤ → ℕ[X]
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k =>
      if k < 0 then 0 else
        SaganSwansonBottomHeavy.SB n (k - 1) +
          SaganSwansonBottomHeavy.qInteger (2 * k + 1).toNat * SaganSwansonBottomHeavy.SB n k

/-- cB[0,k] = delta_{0,k}; cB[n+1,k] = cB[n,k-1] + [2n+1] cB[n,k]. -/
noncomputable def SaganSwansonBottomHeavy.cB : ℕ → ℤ → ℕ[X]
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k =>
      SaganSwansonBottomHeavy.cB n (k - 1) +
        SaganSwansonBottomHeavy.qInteger (2 * n + 1) * SaganSwansonBottomHeavy.cB n k

/-- Conjecture 7.6: compare coefficients at reflected exponents about the actual
polynomial degree, for all four families, every n >= 0 and every integer k.
For the zero polynomial natDegree is 0 and the strict comparison is vacuous. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (k : ℤ) (p : ℕ[X]),
    (p = SaganSwansonBottomHeavy.S n k ∨ p = SaganSwansonBottomHeavy.c n k ∨
      p = SaganSwansonBottomHeavy.SB n k ∨ p = SaganSwansonBottomHeavy.cB n k) →
      ∀ (r : ℕ), 2 * r < p.natDegree → p.coeff (p.natDegree - r) ≤ p.coeff r
