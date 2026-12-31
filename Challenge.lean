module
/-
Copyright 2026 ClearSpring Research Lab.
Licensed under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
-/

public import Mathlib

/-!
# Disproof of Mathoverflow 515124: Variants of the Alaoglu–Erdős Formula and Highly Abundant Numbers

Verbatim definitions `arg`, `Phi`, and `IsHighlyAbundant` from Google DeepMind's
`formal-conjectures` (`FormalConjectures/Mathoverflow/515124.lean`), together with the negated
statements of all four open questions:
- `Mathoverflow515124.mathoverflow_515124`
- `Mathoverflow515124.mathoverflow_515124.variants.first`
- `Mathoverflow515124.mathoverflow_515124.variants.second`
- `Mathoverflow515124.mathoverflow_515124.variants.third`
-/

@[expose] public section

namespace Mathoverflow515124

/-- The argument of the logarithm in the exponent of $p$, for the three constructions
indexed by $0$, $1$ and $2$. -/
noncomputable def arg (i : Fin 3) (n p : ℕ) : ℝ :=
  if i = 0 then (n : ℝ) / ((p : ℝ) ^ (1 / (p : ℝ)) - 1)
  else if i = 1 then (n : ℝ) / ((p : ℝ) ^ (1 / ((p : ℝ) - 1)) - 1)
  else (n : ℝ) * ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ (1 / (p : ℝ)) - 1))

/-- The product over primes $p\le n$ of $p^{\lfloor\log_p(\operatorname{arg})\rfloor-1}$,
computed in $\mathbb{Q}$ so that the integer exponents are used without truncation. -/
noncomputable def Phi (i : Fin 3) (n : ℕ) : ℚ :=
  ∏ p ∈ Nat.primesLE n, (p : ℚ) ^ (⌊Real.logb (p : ℝ) (arg i n p)⌋ - 1 : ℤ)

/-- The rational number $q$ is a highly abundant positive integer. -/
def IsHighlyAbundant (q : ℚ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ (N : ℚ) = q ∧
    ∀ m : ℕ, 0 < m → m < N →
      ArithmeticFunction.sigma 1 m < ArithmeticFunction.sigma 1 N

/-- Disproof of the combined question: not all three constructions always produce highly
abundant numbers. -/
theorem mathoverflow_515124 :
    ¬ (∀ i : Fin 3, ∀ n : ℕ, 1 ≤ n → IsHighlyAbundant (Phi i n)) := by
  sorry

/-- Disproof of the first construction: `Phi 0 266847` is not highly abundant. -/
theorem mathoverflow_515124.variants.first :
    ¬ (∀ n : ℕ, 1 ≤ n → IsHighlyAbundant (Phi 0 n)) := by
  sorry

/-- Disproof of the second construction: `Phi 1 271998` is not highly abundant. -/
theorem mathoverflow_515124.variants.second :
    ¬ (∀ n : ℕ, 1 ≤ n → IsHighlyAbundant (Phi 1 n)) := by
  sorry

/-- Disproof of the third construction: `Phi 2 271998` is not highly abundant. -/
theorem mathoverflow_515124.variants.third :
    ¬ (∀ n : ℕ, 1 ≤ n → IsHighlyAbundant (Phi 2 n)) := by
  sorry

end Mathoverflow515124
