# Complete Formal Disproof of Mathoverflow 515124 in Lean 4

Self-contained Lean 4 (`v4.36.0`, Mathlib `fc4f59e5`) disproof of **all four open questions** in Google DeepMind's [`FormalConjectures/Mathoverflow/515124.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Mathoverflow/515124.lean), based on [MathOverflow 515124](https://mathoverflow.net/questions/515124).

## Problem Statement

For $n \ge 1$, the problem defines three variants of the Alaoglu–Erdős exponent formula for colossally abundant numbers:

$$\Phi_0(n) = \prod_{p \le n} p^{\left\lfloor \log_p\!\left(\frac{n}{p^{1/p} - 1}\right) \right\rfloor - 1}, \qquad \Phi_1(n) = \prod_{p \le n} p^{\left\lfloor \log_p\!\left(\frac{n}{p^{1/(p-1)} - 1}\right) \right\rfloor - 1}, \qquad \Phi_2(n) = \prod_{p \le n} p^{\left\lfloor \log_p\!\left(\frac{n(p-1)}{p(p^{1/p} - 1)}\right) \right\rfloor - 1},$$

and asks whether each $\Phi_i(n)$ is always a **highly abundant number** (a positive integer $N$ such that $\sigma(m) < \sigma(N)$ for all $1 \le m < N$).

## Counterexamples (All Three Variants Disproved)

All three variants fail to be highly abundant:

| Theorem | Variant | Counterexample $n$ | Perturbation $m = N \cdot A / B < N$ | Exact $\sigma(m) / \sigma(N)$ |
|---|---|---|---|---|
| `mathoverflow_515124.variants.first` | $\Phi_0(n)$ | **$n = 266847$** | $A = 41 \cdot 26339 \cdot 26561 = 28{,}683{,}197{,}339$ <br> $B = 2 \cdot 3 \cdot 7 \cdot 26113 \cdot 26153 = 28{,}683{,}198{,}138$ ($B - A = 799$) | $1 + 2.5548 \times 10^{-7} > 1$ |
| `mathoverflow_515124.variants.second` | $\Phi_1(n)$ | **$n = 271998$** | $A = 7 \cdot 17 \cdot 223 \cdot 26683 = 708{,}086{,}771$ <br> $B = 26539 \cdot 26681 = 708{,}087{,}059$ ($B - A = 288$) | $1 + 4.8424 \times 10^{-7} > 1$ |
| `mathoverflow_515124.variants.third` | $\Phi_2(n)$ | **$n = 271998$** | Same 6-prime perturbation: $A = 708{,}086{,}771 < B = 708{,}087{,}059$ | $1 + 4.8424 \times 10^{-7} > 1$ |
| `mathoverflow_515124` | Combined | $i = 0, n = 266847$ | Immediate corollary of `variants.first` | Strictly $> 1$ |

### Modified Prime Exponents

- **$\Phi_0(266847)$** (8 primes):
  - Lowered by 1: $2^{18 \to 17}$, $3^{11 \to 10}$, $7^{6 \to 5}$, $26113^{1 \to 0}$, $26153^{1 \to 0}$
  - Raised by 1: $41^{2 \to 3}$, $26339^{0 \to 1}$, $26561^{0 \to 1}$
- **$\Phi_1(271998)$ and $\Phi_2(271998)$** (6 primes, identical exponents):
  - Raised by 1: $7^{5 \to 6}$, $17^{3 \to 4}$, $223^{1 \to 2}$, $26683^{0 \to 1}$
  - Lowered by 1: $26539^{1 \to 0}$, $26681^{1 \to 0}$

## Proof Architecture

1. **Prime Valuation Isolation (`factorization_eq_of_eq_Phi`):** Since $N = \Phi_i(n)$ as a rational product over $q \in \operatorname{primesLE}(n)$, clearing denominators on $q \ne p$ gives $N \cdot V = p^{e_p} \cdot U$ with $\gcd(p, U) = \gcd(p, V) = 1$, immediately extracting `N.factorization p = e_p` for the 6 or 8 witness primes without touching any other prime $q \le n$.
2. **Rational Power Equivalence (`exp_eq_of_powBounds`):** Each floor identity $\lfloor \log_p(\operatorname{arg}(i, n, p)) \rfloor - 1 = e$ is reduced to the pure integer-exponent rational bounds $(1 + C / p^{e+2})^m < p \le (1 + C / p^{e+1})^m$.
3. **Kernel-Verified Fixed-Point Binary Exponentiation (`powUpperAux`, `powLowerAux`):** Two structurally recursive fixed-point $\mathbb{N}$ functions (denominator $D = 10^{10}$) with formally proved soundness lemmas certify all 40 rational power inequalities using pure kernel `decide` (zero `native_decide`).
4. **Multiplicativity of $\sigma$ (`not_isHighlyAbundant_of_cert`):** Factoring $N = R \cdot P$ and $m = R \cdot P'$ with $\gcd(R, P) = \gcd(R, P') = 1$ yields $0 < m < N$ and $\sigma(N) = \sigma(R)\sigma(P) \le \sigma(R)\sigma(P') = \sigma(m)$, contradicting `IsHighlyAbundant (Phi i n)`.

## Verification

- **Toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e5`
- **Axioms:** `[propext, Classical.choice, Quot.sound]` only
- **Integrity:** Zero `sorry` (outside the four `Challenge.lean` audit stubs), zero `native_decide`
- **CI:** Verified by `.github/workflows/palomar-preflight.yml` (Lean kernel + Comparator + `con-ron` + `nanoda`)

## Author

Chapman Voris (ClearSpring Research Lab)
