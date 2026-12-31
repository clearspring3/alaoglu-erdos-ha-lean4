module
/-
Copyright 2026 ClearSpring Research Lab.
Licensed under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
-/

public import Mathlib

/-!
# Complete Formal Disproof of Mathoverflow 515124

Disproves all four open questions in `FormalConjectures/Mathoverflow/515124.lean`:
- `Mathoverflow515124.mathoverflow_515124`
- `Mathoverflow515124.mathoverflow_515124.variants.first` (counterexample `n = 266847`, 8 primes)
- `Mathoverflow515124.mathoverflow_515124.variants.second` (counterexample `n = 271998`, 6 primes)
- `Mathoverflow515124.mathoverflow_515124.variants.third` (counterexample `n = 271998`, 6 primes)

Zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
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

/-! ### Part 1: Structurally Recursive Primality and Fixed-Point Power Checkers -/

/-- Fixed-point scaling denominator $D = 10^{10}$. -/
def FP_D : ℕ := 10000000000

/-- Checks that either `d * d > p` or `d` does not divide `p`. -/
def checkDiv (p d : ℕ) : Bool :=
  (d * d > p) || (p % d != 0)

/-- Structurally recursive trial-division checker (4 divisors per step): verifies no integer `k`
with `d ≤ k < d + 4 * fuel` and `k * k ≤ p` divides `p`. -/
def noDvd4 (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    checkDiv p d && checkDiv p (d + 1) && checkDiv p (d + 2) && checkDiv p (d + 3) &&
      noDvd4 p fuel (d + 4)

private lemma checkDiv_sound (p d : ℕ) (h : checkDiv p d = true) (hsq : d * d ≤ p) :
    ¬ (d ∣ p) := by
  simp only [checkDiv, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h with hgt | hmod
  · omega
  · intro hdvd
    exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

private lemma noDvd4_sound (p : ℕ) :
    ∀ (fuel d : ℕ), noDvd4 p fuel d = true →
      ∀ k, d ≤ k → k < d + 4 * fuel → k * k ≤ p → ¬ (k ∣ p) := by
  intro fuel
  induction fuel with
  | zero => intro d _ k hk1 hk2 _; omega
  | succ fuel ih =>
    intro d h k hk1 hk2 hksq
    simp only [noDvd4, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hrest⟩
    by_cases hk0 : k = d
    · rw [hk0] at hksq ⊢; exact checkDiv_sound p d h0 hksq
    · by_cases hk1' : k = d + 1
      · rw [hk1'] at hksq ⊢; exact checkDiv_sound p (d + 1) h1 hksq
      · by_cases hk2' : k = d + 2
        · rw [hk2'] at hksq ⊢; exact checkDiv_sound p (d + 2) h2 hksq
        · by_cases hk3' : k = d + 3
          · rw [hk3'] at hksq ⊢; exact checkDiv_sound p (d + 3) h3 hksq
          · exact ih (d + 4) hrest k (by omega) (by omega) hksq

private lemma prime_of_noDvd4 (p : ℕ) (hp2 : 2 ≤ p) (hbound : p < 180 * 180)
    (h : noDvd4 p 45 2 = true) : p.Prime := by
  by_contra hnp
  have hne1 : p ≠ 1 := by omega
  have hmin_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hmin_ge2 : 2 ≤ p.minFac := (Nat.minFac_prime hne1).two_le
  have hmin_sq : p.minFac * p.minFac ≤ p := by
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using hsq
  have hmin_lt : p.minFac < 180 := by nlinarith
  exact noDvd4_sound p 45 2 h p.minFac hmin_ge2 (by omega) hmin_sq hmin_dvd

/-- Structurally recursive fixed-point upper bound on `(num / den)^m` scaled by `FP_D`. -/
def powUpperAux (num den : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => FP_D
  | _ + 1, 0 => FP_D
  | fuel + 1, m =>
    let half := powUpperAux num den fuel (m / 2)
    let sq := (half * half + FP_D - 1) / FP_D
    if m % 2 == 1 then (sq * num + den - 1) / den else sq

/-- Structurally recursive clamped fixed-point lower bound on `(num / den)^m` scaled by `FP_D`. -/
def powLowerAux (num den cap : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => min cap FP_D
  | _ + 1, 0 => min cap FP_D
  | fuel + 1, m =>
    let half := powLowerAux num den cap fuel (m / 2)
    let sq := min cap ((half * half) / FP_D)
    if m % 2 == 1 then min cap ((sq * num) / den) else sq

private lemma nat_div_ceil_le_real (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  have hnat : a ≤ ((a + b - 1) / b) * b := by
    have hdm := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at hdm
    omega
  exact_mod_cast hnat

private lemma nat_div_floor_le_real (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma powUpperAux_sound (num den : ℕ) (hden : 0 < den) :
    ∀ (fuel m : ℕ), m < 2 ^ fuel →
      ((num : ℝ) / (den : ℝ)) ^ m ≤ (powUpperAux num den fuel m : ℝ) / (FP_D : ℝ) := by
  have hDpos : 0 < FP_D := by decide
  have hDR : (0 : ℝ) < (FP_D : ℝ) := Nat.cast_pos.mpr hDpos
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  intro fuel
  induction fuel with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp [powUpperAux, div_self (ne_of_gt hDR)]
  | succ fuel ih =>
    intro m hm
    cases m with
    | zero =>
      simp [powUpperAux, div_self (ne_of_gt hDR)]
    | succ m' =>
      set m := m' + 1
      have hm2 : m / 2 < 2 ^ fuel := by omega
      have ih_half := ih (m / 2) hm2
      set half := powUpperAux num den fuel (m / 2)
      set sq := (half * half + FP_D - 1) / FP_D
      have hx0 : (0 : ℝ) ≤ (num : ℝ) / (den : ℝ) := by positivity
      have hsq : ((num : ℝ) / (den : ℝ)) ^ (2 * (m / 2)) ≤ (sq : ℝ) / (FP_D : ℝ) := by
        calc
          ((num : ℝ) / (den : ℝ)) ^ (2 * (m / 2))
              = (((num : ℝ) / (den : ℝ)) ^ (m / 2)) ^ 2 := by rw [mul_comm, pow_mul]
          _ ≤ ((half : ℝ) / (FP_D : ℝ)) ^ 2 := pow_le_pow_left₀ (pow_nonneg hx0 _) ih_half 2
          _ = (((half * half : ℕ) : ℝ) / (FP_D : ℝ)) / (FP_D : ℝ) := by
                push_cast; ring
          _ ≤ (sq : ℝ) / (FP_D : ℝ) := by
                exact div_le_div_of_nonneg_right (nat_div_ceil_le_real (half * half) FP_D hDpos)
                  (le_of_lt hDR)
      have hdef : powUpperAux num den (fuel + 1) m =
          if m % 2 == 1 then (sq * num + den - 1) / den else sq := rfl
      rw [hdef]
      by_cases hodd : m % 2 = 1
      · have hbeq : (m % 2 == 1) = true := by simp [hodd]
        rw [if_pos hbeq]
        have hm_eq : m = 2 * (m / 2) + 1 := by omega
        calc
          ((num : ℝ) / (den : ℝ)) ^ m
              = ((num : ℝ) / (den : ℝ)) ^ (2 * (m / 2)) * ((num : ℝ) / (den : ℝ)) := by
                  rw [← pow_succ, ← hm_eq]
          _ ≤ ((sq : ℝ) / (FP_D : ℝ)) * ((num : ℝ) / (den : ℝ)) :=
                mul_le_mul_of_nonneg_right hsq hx0
          _ = (((sq * num : ℕ) : ℝ) / (den : ℝ)) / (FP_D : ℝ) := by
                push_cast; ring
          _ ≤ (((sq * num + den - 1) / den : ℕ) : ℝ) / (FP_D : ℝ) :=
                div_le_div_of_nonneg_right (nat_div_ceil_le_real (sq * num) den hden) (le_of_lt hDR)
      · have hbeq : (m % 2 == 1) = false := by simp [hodd]
        rw [if_neg (by simp [hbeq])]
        have hm_eq : m = 2 * (m / 2) := by omega
        rwa [hm_eq]

private lemma powLowerAux_sound (num den cap : ℕ) (hden : 0 < den) :
    ∀ (fuel m : ℕ), m < 2 ^ fuel →
      (powLowerAux num den cap fuel m : ℝ) / (FP_D : ℝ) ≤ ((num : ℝ) / (den : ℝ)) ^ m := by
  have hDpos : 0 < FP_D := by decide
  have hDR : (0 : ℝ) < (FP_D : ℝ) := Nat.cast_pos.mpr hDpos
  intro fuel
  induction fuel with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [powLowerAux, pow_zero]
    rw [div_le_one hDR]
    exact_mod_cast Nat.min_le_right cap FP_D
  | succ fuel ih =>
    intro m hm
    cases m with
    | zero =>
      simp only [powLowerAux, pow_zero]
      rw [div_le_one hDR]
      exact_mod_cast Nat.min_le_right cap FP_D
    | succ m' =>
      set m := m' + 1
      have hm2 : m / 2 < 2 ^ fuel := by omega
      have ih_half := ih (m / 2) hm2
      set half := powLowerAux num den cap fuel (m / 2)
      set sq := min cap ((half * half) / FP_D)
      have hsq : (sq : ℝ) / (FP_D : ℝ) ≤ ((num : ℝ) / (den : ℝ)) ^ (2 * (m / 2)) := by
        have hsq_le : (sq : ℝ) ≤ (((half * half) / FP_D : ℕ) : ℝ) := by
          exact_mod_cast Nat.min_le_right cap ((half * half) / FP_D)
        calc
          (sq : ℝ) / (FP_D : ℝ)
              ≤ (((half * half) / FP_D : ℕ) : ℝ) / (FP_D : ℝ) :=
                div_le_div_of_nonneg_right hsq_le (le_of_lt hDR)
          _ ≤ (((half * half : ℕ) : ℝ) / (FP_D : ℝ)) / (FP_D : ℝ) :=
                div_le_div_of_nonneg_right (nat_div_floor_le_real (half * half) FP_D hDpos)
                  (le_of_lt hDR)
          _ = ((half : ℝ) / (FP_D : ℝ)) ^ 2 := by push_cast; ring
          _ ≤ (((num : ℝ) / (den : ℝ)) ^ (m / 2)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) ih_half 2
          _ = ((num : ℝ) / (den : ℝ)) ^ (2 * (m / 2)) := by rw [← pow_mul, mul_comm]
      have hdef : powLowerAux num den cap (fuel + 1) m =
          if m % 2 == 1 then min cap ((sq * num) / den) else sq := rfl
      rw [hdef]
      by_cases hodd : m % 2 = 1
      · have hbeq : (m % 2 == 1) = true := by simp [hodd]
        rw [if_pos hbeq]
        have hm_eq : m = 2 * (m / 2) + 1 := by omega
        have hk_le : ((min cap ((sq * num) / den) : ℕ) : ℝ) ≤ (((sq * num) / den : ℕ) : ℝ) := by
          exact_mod_cast Nat.min_le_right cap ((sq * num) / den)
        calc
          ((min cap ((sq * num) / den) : ℕ) : ℝ) / (FP_D : ℝ)
              ≤ (((sq * num) / den : ℕ) : ℝ) / (FP_D : ℝ) :=
                div_le_div_of_nonneg_right hk_le (le_of_lt hDR)
          _ ≤ (((sq * num : ℕ) : ℝ) / (den : ℝ)) / (FP_D : ℝ) :=
                div_le_div_of_nonneg_right (nat_div_floor_le_real (sq * num) den hden) (le_of_lt hDR)
          _ = ((sq : ℝ) / (FP_D : ℝ)) * ((num : ℝ) / (den : ℝ)) := by push_cast; ring
          _ ≤ ((num : ℝ) / (den : ℝ)) ^ (2 * (m / 2)) * ((num : ℝ) / (den : ℝ)) :=
                mul_le_mul_of_nonneg_right hsq (by positivity)
          _ = ((num : ℝ) / (den : ℝ)) ^ m := by rw [← pow_succ, ← hm_eq]
      · have hbeq : (m % 2 == 1) = false := by simp [hodd]
        rw [if_neg (by simp [hbeq])]
        have hm_eq : m = 2 * (m / 2) := by omega
        rwa [hm_eq]

/-! ### Part 2: Reduction of Floor-Log Exponents to Rational Power Bounds -/

private lemma exp_eq_of_powBounds (p m e : ℕ) (C : ℝ) (hp : p.Prime) (hm : 0 < m) (hC : 0 < C)
    (h_lt : (1 + C / (p : ℝ) ^ (e + 2)) ^ m < (p : ℝ))
    (h_le : (p : ℝ) ≤ (1 + C / (p : ℝ) ^ (e + 1)) ^ m) :
    ⌊Real.logb (p : ℝ) (C / ((p : ℝ) ^ (1 / (m : ℝ)) - 1))⌋ - 1 = (e : ℤ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrpow_gt1 : (1 : ℝ) < (p : ℝ) ^ (1 / (m : ℝ)) :=
    Real.one_lt_rpow hp1 (one_div_pos.mpr hmR)
  have hsub_pos : (0 : ℝ) < (p : ℝ) ^ (1 / (m : ℝ)) - 1 := by linarith
  have hrpow_pow : ((p : ℝ) ^ (1 / (m : ℝ))) ^ m = (p : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp0),
      one_div_mul_cancel (ne_of_gt hmR), Real.rpow_one]
  -- Upper bound on arg: C / (p^(1/m) - 1) < p^(e+2)
  have h1_lt : 1 + C / (p : ℝ) ^ (e + 2) < (p : ℝ) ^ (1 / (m : ℝ)) := by
    have hpow_lt : (1 + C / (p : ℝ) ^ (e + 2)) ^ m < ((p : ℝ) ^ (1 / (m : ℝ))) ^ m := by
      rwa [hrpow_pow]
    exact lt_of_pow_lt_pow_left₀ m (by positivity) hpow_lt
  have harg_lt : C / ((p : ℝ) ^ (1 / (m : ℝ)) - 1) < (p : ℝ) ^ (e + 2) := by
    rw [div_lt_iff₀ hsub_pos]
    have h2 : C / (p : ℝ) ^ (e + 2) < (p : ℝ) ^ (1 / (m : ℝ)) - 1 := by linarith
    have h3 := (div_lt_iff₀ (pow_pos hp0 (e + 2))).mp h2
    linarith
  -- Lower bound on arg: p^(e+1) ≤ C / (p^(1/m) - 1)
  have h1_le : (p : ℝ) ^ (1 / (m : ℝ)) ≤ 1 + C / (p : ℝ) ^ (e + 1) := by
    have hpow_le : ((p : ℝ) ^ (1 / (m : ℝ))) ^ m ≤ (1 + C / (p : ℝ) ^ (e + 1)) ^ m := by
      rwa [hrpow_pow]
    exact le_of_pow_le_pow_left₀ (Nat.ne_of_gt hm) (by positivity) hpow_le
  have harg_ge : (p : ℝ) ^ (e + 1) ≤ C / ((p : ℝ) ^ (1 / (m : ℝ)) - 1) := by
    rw [le_div_iff₀ hsub_pos]
    have h2 : (p : ℝ) ^ (1 / (m : ℝ)) - 1 ≤ C / (p : ℝ) ^ (e + 1) := by linarith
    have h3 := (le_div_iff₀ (pow_pos hp0 (e + 1))).mp h2
    linarith
  -- Convert bounds on arg to bounds on Real.logb p arg
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have harg_pos : 0 < C / ((p : ℝ) ^ (1 / (m : ℝ)) - 1) := div_pos hC hsub_pos
  have hlog_ge : ((e + 1 : ℤ) : ℝ) ≤ Real.logb (p : ℝ) (C / ((p : ℝ) ^ (1 / (m : ℝ)) - 1)) := by
    rw [Real.logb, le_div_iff₀ hlogp_pos]
    have h := Real.log_le_log (pow_pos hp0 (e + 1)) harg_ge
    rw [Real.log_pow] at h
    push_cast at h ⊢
    exact h
  have hlog_lt : Real.logb (p : ℝ) (C / ((p : ℝ) ^ (1 / (m : ℝ)) - 1)) < ((e + 1 : ℤ) : ℝ) + 1 := by
    rw [Real.logb, div_lt_iff₀ hlogp_pos]
    have h := Real.log_lt_log harg_pos harg_lt
    rw [Real.log_pow] at h
    push_cast at h ⊢
    linarith
  have hfl : ⌊Real.logb (p : ℝ) (C / ((p : ℝ) ^ (1 / (m : ℝ)) - 1))⌋ = (e + 1 : ℤ) :=
    Int.floor_eq_iff.mpr ⟨hlog_ge, hlog_lt⟩
  omega

/-- Computable certificate checker for a single `(p, e, e')` entry at `(mode, n)`. -/
def checkEntry (mode n : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  let p := t.1
  let e := t.2.1
  let (numLo, denLo, numHi, denHi, m) :=
    if mode == 0 then
      (p ^ (e + 2) + n, p ^ (e + 2), p ^ (e + 1) + n, p ^ (e + 1), p)
    else if mode == 1 then
      (p ^ (e + 2) + n, p ^ (e + 2), p ^ (e + 1) + n, p ^ (e + 1), p - 1)
    else
      (p ^ (e + 3) + n * (p - 1), p ^ (e + 3), p ^ (e + 2) + n * (p - 1), p ^ (e + 2), p)
  (1 ≤ n) && (2 ≤ p) && (p ≤ n) && (p < 180 * 180) && (m < 2 ^ 16) && noDvd4 p 45 2 &&
    (powUpperAux numLo denLo 16 m < p * FP_D) &&
    (p * FP_D ≤ powLowerAux numHi denHi (p * FP_D) 16 m)

private lemma checkEntry_sound (i : Fin 3) (n : ℕ) (t : ℕ × ℕ × ℕ)
    (h : checkEntry i.val n t = true) :
    t.1.Prime ∧ t.1 ≤ n ∧ ⌊Real.logb (t.1 : ℝ) (arg i n t.1)⌋ - 1 = (t.2.1 : ℤ) := by
  have hDpos : 0 < FP_D := by decide
  have hDR : (0 : ℝ) < (FP_D : ℝ) := Nat.cast_pos.mpr hDpos
  fin_cases i
  · -- i = 0
    simp only [checkEntry, Fin.isValue, Fin.val_zero, beq_self_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨hn1, hp2⟩, hple⟩, hpbound⟩, hmlt⟩, hnd⟩, hup⟩, hlo⟩
    have hp : t.1.Prime := prime_of_noDvd4 t.1 hp2 hpbound hnd
    have hp_pos : 0 < t.1 := hp.pos
    have hdenLo : 0 < t.1 ^ (t.2.1 + 2) := pow_pos hp_pos _
    have hdenHi : 0 < t.1 ^ (t.2.1 + 1) := pow_pos hp_pos _
    have h_lt : (1 + (n : ℝ) / (t.1 : ℝ) ^ (t.2.1 + 2)) ^ t.1 < (t.1 : ℝ) := by
      have h1 : 1 + (n : ℝ) / (t.1 : ℝ) ^ (t.2.1 + 2) =
          ((t.1 ^ (t.2.1 + 2) + n : ℕ) : ℝ) / ((t.1 ^ (t.2.1 + 2) : ℕ) : ℝ) := by
        have hd0 : (t.1 : ℝ) ^ (t.2.1 + 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos))
        push_cast; field_simp
      rw [h1]
      calc
        (((t.1 ^ (t.2.1 + 2) + n : ℕ) : ℝ) / ((t.1 ^ (t.2.1 + 2) : ℕ) : ℝ)) ^ t.1
            ≤ (powUpperAux (t.1 ^ (t.2.1 + 2) + n) (t.1 ^ (t.2.1 + 2)) 16 t.1 : ℝ) / (FP_D : ℝ) :=
              powUpperAux_sound _ _ hdenLo 16 t.1 hmlt
        _ < (t.1 : ℝ) := by
              rw [div_lt_iff₀ hDR]
              exact_mod_cast hup
    have h_le : (t.1 : ℝ) ≤ (1 + (n : ℝ) / (t.1 : ℝ) ^ (t.2.1 + 1)) ^ t.1 := by
      have h1 : 1 + (n : ℝ) / (t.1 : ℝ) ^ (t.2.1 + 1) =
          ((t.1 ^ (t.2.1 + 1) + n : ℕ) : ℝ) / ((t.1 ^ (t.2.1 + 1) : ℕ) : ℝ) := by
        have hd0 : (t.1 : ℝ) ^ (t.2.1 + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos))
        push_cast; field_simp
      rw [h1]
      calc
        (t.1 : ℝ)
            ≤ (powLowerAux (t.1 ^ (t.2.1 + 1) + n) (t.1 ^ (t.2.1 + 1)) (t.1 * FP_D) 16 t.1 : ℝ) /
                (FP_D : ℝ) := by
              rw [le_div_iff₀ hDR]
              exact_mod_cast hlo
        _ ≤ (((t.1 ^ (t.2.1 + 1) + n : ℕ) : ℝ) / ((t.1 ^ (t.2.1 + 1) : ℕ) : ℝ)) ^ t.1 :=
              powLowerAux_sound _ _ _ hdenHi 16 t.1 hmlt
    refine ⟨hp, hple, ?_⟩
    simp only [arg, ↓reduceIte]
    exact exp_eq_of_powBounds t.1 t.1 t.2.1 (n : ℝ) hp hp_pos (Nat.cast_pos.mpr hn1) h_lt h_le
  · -- i = 1
    simp only [checkEntry, Fin.isValue, Fin.val_one, show (1 == 0) = false from rfl,
      beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨hn1, hp2⟩, hple⟩, hpbound⟩, hmlt⟩, hnd⟩, hup⟩, hlo⟩
    have hp : t.1.Prime := prime_of_noDvd4 t.1 hp2 hpbound hnd
    have hp_pos : 0 < t.1 := hp.pos
    have hm_pos : 0 < t.1 - 1 := by omega
    have hdenLo : 0 < t.1 ^ (t.2.1 + 2) := pow_pos hp_pos _
    have hdenHi : 0 < t.1 ^ (t.2.1 + 1) := pow_pos hp_pos _
    have h_lt : (1 + (n : ℝ) / (t.1 : ℝ) ^ (t.2.1 + 2)) ^ (t.1 - 1) < (t.1 : ℝ) := by
      have h1 : 1 + (n : ℝ) / (t.1 : ℝ) ^ (t.2.1 + 2) =
          ((t.1 ^ (t.2.1 + 2) + n : ℕ) : ℝ) / ((t.1 ^ (t.2.1 + 2) : ℕ) : ℝ) := by
        have hd0 : (t.1 : ℝ) ^ (t.2.1 + 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos))
        push_cast; field_simp
      rw [h1]
      calc
        (((t.1 ^ (t.2.1 + 2) + n : ℕ) : ℝ) / ((t.1 ^ (t.2.1 + 2) : ℕ) : ℝ)) ^ (t.1 - 1)
            ≤ (powUpperAux (t.1 ^ (t.2.1 + 2) + n) (t.1 ^ (t.2.1 + 2)) 16 (t.1 - 1) : ℝ) / (FP_D : ℝ) :=
              powUpperAux_sound _ _ hdenLo 16 (t.1 - 1) hmlt
        _ < (t.1 : ℝ) := by
              rw [div_lt_iff₀ hDR]
              exact_mod_cast hup
    have h_le : (t.1 : ℝ) ≤ (1 + (n : ℝ) / (t.1 : ℝ) ^ (t.2.1 + 1)) ^ (t.1 - 1) := by
      have h1 : 1 + (n : ℝ) / (t.1 : ℝ) ^ (t.2.1 + 1) =
          ((t.1 ^ (t.2.1 + 1) + n : ℕ) : ℝ) / ((t.1 ^ (t.2.1 + 1) : ℕ) : ℝ) := by
        have hd0 : (t.1 : ℝ) ^ (t.2.1 + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos))
        push_cast; field_simp
      rw [h1]
      calc
        (t.1 : ℝ)
            ≤ (powLowerAux (t.1 ^ (t.2.1 + 1) + n) (t.1 ^ (t.2.1 + 1)) (t.1 * FP_D) 16 (t.1 - 1) : ℝ) /
                (FP_D : ℝ) := by
              rw [le_div_iff₀ hDR]
              exact_mod_cast hlo
        _ ≤ (((t.1 ^ (t.2.1 + 1) + n : ℕ) : ℝ) / ((t.1 ^ (t.2.1 + 1) : ℕ) : ℝ)) ^ (t.1 - 1) :=
              powLowerAux_sound _ _ _ hdenHi 16 (t.1 - 1) hmlt
    refine ⟨hp, hple, ?_⟩
    simp only [arg, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
    have hcast_m : ((t.1 - 1 : ℕ) : ℝ) = (t.1 : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ t.1 by omega)
    rw [← hcast_m]
    exact exp_eq_of_powBounds t.1 (t.1 - 1) t.2.1 (n : ℝ) hp hm_pos (Nat.cast_pos.mpr hn1) h_lt h_le
  · -- i = 2
    simp only [checkEntry, Fin.isValue, Fin.val_two, show (2 == 0) = false from rfl,
      show (2 == 1) = false from rfl, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨hn1, hp2⟩, hple⟩, hpbound⟩, hmlt⟩, hnd⟩, hup⟩, hlo⟩
    have hp : t.1.Prime := prime_of_noDvd4 t.1 hp2 hpbound hnd
    have hp_pos : 0 < t.1 := hp.pos
    have hdenLo : 0 < t.1 ^ (t.2.1 + 3) := pow_pos hp_pos _
    have hdenHi : 0 < t.1 ^ (t.2.1 + 2) := pow_pos hp_pos _
    set C : ℝ := (n : ℝ) * ((t.1 : ℝ) - 1) / (t.1 : ℝ)
    have hCpos : 0 < C := by
      have hp1 : (1 : ℝ) < (t.1 : ℝ) := by exact_mod_cast hp.one_lt
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hpR : (0 : ℝ) < (t.1 : ℝ) := Nat.cast_pos.mpr hp_pos
      exact div_pos (mul_pos hnR (by linarith)) hpR
    have hcast_pm1 : ((t.1 - 1 : ℕ) : ℝ) = (t.1 : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ t.1 by omega)
    have h_lt : (1 + C / (t.1 : ℝ) ^ (t.2.1 + 2)) ^ t.1 < (t.1 : ℝ) := by
      have h1 : 1 + C / (t.1 : ℝ) ^ (t.2.1 + 2) =
          ((t.1 ^ (t.2.1 + 3) + n * (t.1 - 1) : ℕ) : ℝ) / ((t.1 ^ (t.2.1 + 3) : ℕ) : ℝ) := by
        have hpR0 : (t.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
        simp only [C, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hcast_pm1]
        rw [show t.2.1 + 3 = (t.2.1 + 2) + 1 by omega, pow_succ]
        field_simp
        ring
      rw [h1]
      calc
        (((t.1 ^ (t.2.1 + 3) + n * (t.1 - 1) : ℕ) : ℝ) / ((t.1 ^ (t.2.1 + 3) : ℕ) : ℝ)) ^ t.1
            ≤ (powUpperAux (t.1 ^ (t.2.1 + 3) + n * (t.1 - 1)) (t.1 ^ (t.2.1 + 3)) 16 t.1 : ℝ) /
                (FP_D : ℝ) :=
              powUpperAux_sound _ _ hdenLo 16 t.1 hmlt
        _ < (t.1 : ℝ) := by
              rw [div_lt_iff₀ hDR]
              exact_mod_cast hup
    have h_le : (t.1 : ℝ) ≤ (1 + C / (t.1 : ℝ) ^ (t.2.1 + 1)) ^ t.1 := by
      have h1 : 1 + C / (t.1 : ℝ) ^ (t.2.1 + 1) =
          ((t.1 ^ (t.2.1 + 2) + n * (t.1 - 1) : ℕ) : ℝ) / ((t.1 ^ (t.2.1 + 2) : ℕ) : ℝ) := by
        have hpR0 : (t.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
        simp only [C, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hcast_pm1]
        rw [show t.2.1 + 2 = (t.2.1 + 1) + 1 by omega, pow_succ]
        field_simp
        ring
      rw [h1]
      calc
        (t.1 : ℝ)
            ≤ (powLowerAux (t.1 ^ (t.2.1 + 2) + n * (t.1 - 1)) (t.1 ^ (t.2.1 + 2)) (t.1 * FP_D) 16 t.1 : ℝ) /
                (FP_D : ℝ) := by
              rw [le_div_iff₀ hDR]
              exact_mod_cast hlo
        _ ≤ (((t.1 ^ (t.2.1 + 2) + n * (t.1 - 1) : ℕ) : ℝ) / ((t.1 ^ (t.2.1 + 2) : ℕ) : ℝ)) ^ t.1 :=
              powLowerAux_sound _ _ _ hdenHi 16 t.1 hmlt
    refine ⟨hp, hple, ?_⟩
    have harg2 : arg 2 n t.1 = C / ((t.1 : ℝ) ^ (1 / (t.1 : ℝ)) - 1) := by
      simp only [arg, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, C]
      rw [div_div]
    change ⌊Real.logb (t.1 : ℝ) (arg 2 n t.1)⌋ - 1 = (t.2.1 : ℤ)
    rw [harg2]
    exact exp_eq_of_powBounds t.1 t.1 t.2.1 C hp hp_pos hCpos h_lt h_le

/-! ### Part 3: Prime-Valuation Isolation and Multiplicativity of `σ` -/

private lemma factorization_eq_of_eq_Phi (i : Fin 3) (n N p e : ℕ)
    (hNpos : 0 < N) (hNq : (N : ℚ) = Phi i n)
    (hp : p.Prime) (hple : p ≤ n)
    (hexp : ⌊Real.logb (p : ℝ) (arg i n p)⌋ - 1 = (e : ℤ)) :
    N.factorization p = e := by
  let f : ℕ → ℤ := fun q => ⌊Real.logb (q : ℝ) (arg i n q)⌋ - 1
  have hp_mem : p ∈ Nat.primesLE n := Nat.mem_primesLE.mpr ⟨hple, hp⟩
  have hPhi_split : Phi i n = (p : ℚ) ^ (e : ℕ) *
      ∏ q ∈ (Nat.primesLE n).erase p, (q : ℚ) ^ (f q) := by
    unfold Phi
    rw [← Finset.mul_prod_erase (Nat.primesLE n) (fun q => (q : ℚ) ^ (f q)) hp_mem]
    change (p : ℚ) ^ (f p) * _ = _
    rw [show f p = (e : ℤ) from hexp, zpow_natCast]
  let u : ℕ → ℕ := fun q => if 0 ≤ f q then q ^ (f q).toNat else 1
  let v : ℕ → ℕ := fun q => if f q < 0 then q ^ (-f q).toNat else 1
  have hfrac : ∀ q ∈ (Nat.primesLE n).erase p, (q : ℚ) ^ (f q) = (u q : ℚ) / (v q : ℚ) := by
    intro q hq
    simp only [u, v]
    by_cases h0 : 0 ≤ f q
    · have hnot : ¬ (f q < 0) := by omega
      rw [if_pos h0, if_neg hnot, Nat.cast_one, div_one, Nat.cast_pow, ← zpow_natCast,
        Int.toNat_of_nonneg h0]
    · have hlt : f q < 0 := by omega
      rw [if_neg h0, if_pos hlt, Nat.cast_one, one_div, Nat.cast_pow, ← zpow_natCast,
        ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]
  let U : ℕ := ∏ q ∈ (Nat.primesLE n).erase p, u q
  let V : ℕ := ∏ q ∈ (Nat.primesLE n).erase p, v q
  have hprod_eq : ∏ q ∈ (Nat.primesLE n).erase p, (q : ℚ) ^ (f q) = (U : ℚ) / (V : ℚ) := by
    rw [Finset.prod_congr rfl hfrac, Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
  have hUpos : 0 < U := by
    apply Finset.prod_pos
    intro q hq
    have hqpos : 0 < q := (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hq)).2.pos
    simp only [u]
    split_ifs <;> positivity
  have hVpos : 0 < V := by
    apply Finset.prod_pos
    intro q hq
    have hqpos : 0 < q := (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hq)).2.pos
    simp only [v]
    split_ifs <;> positivity
  have hcopU : Nat.Coprime p U := by
    apply Nat.Coprime.prod_right
    intro q hq
    have hne : p ≠ q := (Finset.ne_of_mem_erase hq).symm
    have hqp : q.Prime := (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hq)).2
    have hpq : Nat.Coprime p q := (Nat.coprime_primes hp hqp).mpr hne
    simp only [u]
    split_ifs
    · exact hpq.pow_right _
    · exact Nat.coprime_one_right p
  have hcopV : Nat.Coprime p V := by
    apply Nat.Coprime.prod_right
    intro q hq
    have hne : p ≠ q := (Finset.ne_of_mem_erase hq).symm
    have hqp : q.Prime := (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hq)).2
    have hpq : Nat.Coprime p q := (Nat.coprime_primes hp hqp).mpr hne
    simp only [v]
    split_ifs
    · exact hpq.pow_right _
    · exact Nat.coprime_one_right p
  have hNV_Q : ((N * V : ℕ) : ℚ) = ((p ^ e * U : ℕ) : ℚ) := by
    have hV0 : (V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hVpos)
    push_cast
    rw [hNq, hPhi_split, hprod_eq]
    field_simp
  have hNV : N * V = p ^ e * U := by exact_mod_cast hNV_Q
  have hfac := congrArg (fun k => k.factorization p) hNV
  rw [Nat.factorization_mul (Nat.ne_of_gt hNpos) (Nat.ne_of_gt hVpos),
    Nat.factorization_mul (pow_ne_zero e hp.ne_zero) (Nat.ne_of_gt hUpos)] at hfac
  simp only [Finsupp.add_apply] at hfac
  have hUfac : U.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcopU)
  have hVfac : V.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcopV)
  have hpfac : (p ^ e).factorization p = e := by
    rw [hp.factorization_pow, Finsupp.single_eq_same]
  omega

/-- Structurally recursive geometric sum `1 + p + p^2 + ... + p^k` for fast kernel reduction. -/
def geomSumNat (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => geomSumNat p k + p ^ (k + 1)

private lemma geomSumNat_eq_sum_range (p k : ℕ) :
    geomSumNat p k = ∑ j ∈ Finset.range (k + 1), p ^ j := by
  induction k with
  | zero => simp [geomSumNat]
  | succ k ih => rw [geomSumNat, Finset.sum_range_succ, ih]

private lemma sigma_prime_pow (p : ℕ) (hp : p.Prime) (k : ℕ) :
    ArithmeticFunction.sigma 1 (p ^ k) = geomSumNat p k := by
  rw [geomSumNat_eq_sum_range, ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hp,
    Finset.sum_map]
  simp

private lemma coprime_prod_map_pow (R : ℕ) (S : List (ℕ × ℕ × ℕ)) (g : ℕ × ℕ × ℕ → ℕ)
    (h : ∀ t ∈ S, Nat.Coprime R t.1) :
    Nat.Coprime R (S.map (fun t => t.1 ^ g t)).prod := by
  induction S with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact ((h a List.mem_cons_self).pow_right _).mul_right
      (ih (fun t ht => h t (List.mem_cons_of_mem a ht)))

private lemma prod_map_pow_pos (S : List (ℕ × ℕ × ℕ)) (g : ℕ × ℕ × ℕ → ℕ)
    (h : ∀ t ∈ S, t.1.Prime) :
    0 < (S.map (fun t => t.1 ^ g t)).prod := by
  induction S with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (h a List.mem_cons_self).pos _)
      (ih (fun t ht => h t (List.mem_cons_of_mem a ht)))

private lemma prod_pow_dvd_and_factorization (N : ℕ) (S : List (ℕ × ℕ × ℕ))
    (hprimes : ∀ t ∈ S, t.1.Prime)
    (hnodup : (S.map Prod.fst).Nodup)
    (hfac : ∀ t ∈ S, N.factorization t.1 = t.2.1) :
    (S.map (fun (t : ℕ × ℕ × ℕ) => t.1 ^ t.2.1)).prod ∣ N ∧
    ∀ t ∈ S, (S.map (fun (t : ℕ × ℕ × ℕ) => t.1 ^ t.2.1)).prod.factorization t.1 = t.2.1 := by
  induction S with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases hnodup with ⟨ha_not_mem, hl_nodup⟩
    have ha_prime : a.1.Prime := hprimes a List.mem_cons_self
    have hl_primes : ∀ t ∈ l, t.1.Prime := fun t ht => hprimes t (List.mem_cons_of_mem a ht)
    have hl_fac : ∀ t ∈ l, N.factorization t.1 = t.2.1 := fun t ht => hfac t (List.mem_cons_of_mem a ht)
    obtain ⟨hl_dvd, hl_pfac⟩ := ih hl_primes hl_nodup hl_fac
    have ha_cop_l : ∀ t ∈ l, Nat.Coprime a.1 t.1 := by
      intro t ht
      have hne : a.1 ≠ t.1 := fun heq => ha_not_mem ⟨t, ht, heq.symm⟩
      exact (Nat.coprime_primes ha_prime (hl_primes t ht)).mpr hne
    have hcop : Nat.Coprime (a.1 ^ a.2.1) (l.map (fun t => t.1 ^ t.2.1)).prod :=
      (coprime_prod_map_pow a.1 l (fun t => t.2.1) ha_cop_l).pow_left _
    have ha_dvd : a.1 ^ a.2.1 ∣ N := by
      rw [← hfac a List.mem_cons_self]
      exact Nat.ordProj_dvd N a.1
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.prod_cons]
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hl_dvd
    · intro t ht
      simp only [List.map_cons, List.prod_cons]
      have hl_pos : 0 < (l.map (fun t => t.1 ^ t.2.1)).prod :=
        prod_map_pow_pos l (fun t => t.2.1) hl_primes
      rw [Nat.factorization_mul (pow_ne_zero _ ha_prime.ne_zero) (Nat.ne_of_gt hl_pos),
        Finsupp.add_apply]
      rcases List.mem_cons.mp ht with hta | htl
      · rw [hta]
        have hzero : (l.map (fun (x : ℕ × ℕ × ℕ) => x.1 ^ x.2.1)).prod.factorization a.1 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd
            (ha_prime.coprime_iff_not_dvd.mp (coprime_prod_map_pow a.1 l (fun x => x.2.1) ha_cop_l))
        rw [ha_prime.factorization_pow, Finsupp.single_eq_same, hzero, add_zero]
      · have hne : a.1 ≠ t.1 := fun heq => ha_not_mem ⟨t, htl, heq.symm⟩
        rw [ha_prime.factorization_pow, Finsupp.single_eq_of_ne hne.symm, zero_add]
        exact hl_pfac t htl

private lemma sigma_prod_map_pow (S : List (ℕ × ℕ × ℕ)) (g : ℕ × ℕ × ℕ → ℕ)
    (hprimes : ∀ t ∈ S, t.1.Prime)
    (hnodup : (S.map Prod.fst).Nodup) :
    ArithmeticFunction.sigma 1 (S.map (fun t => t.1 ^ g t)).prod =
      (S.map (fun t => geomSumNat t.1 (g t))).prod := by
  induction S with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases hnodup with ⟨ha_not_mem, hl_nodup⟩
    have ha_prime : a.1.Prime := hprimes a List.mem_cons_self
    have hl_primes : ∀ t ∈ l, t.1.Prime := fun t ht => hprimes t (List.mem_cons_of_mem a ht)
    have ha_cop_l : ∀ t ∈ l, Nat.Coprime a.1 t.1 := by
      intro t ht
      have hne : a.1 ≠ t.1 := fun heq => ha_not_mem ⟨t, ht, heq.symm⟩
      exact (Nat.coprime_primes ha_prime (hl_primes t ht)).mpr hne
    have hcop : Nat.Coprime (a.1 ^ g a) (l.map (fun t => t.1 ^ g t)).prod :=
      (coprime_prod_map_pow a.1 l g ha_cop_l).pow_left _
    simp only [List.map_cons, List.prod_cons]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_prime_pow a.1 ha_prime (g a), ih hl_primes hl_nodup]

/-- Master disproof theorem: a single computable certificate list `S` of `(p, e_old, e_new)`
certifies `¬ IsHighlyAbundant (Phi i n)`. -/
private lemma not_isHighlyAbundant_of_cert (i : Fin 3) (n : ℕ) (S : List (ℕ × ℕ × ℕ))
    (hcheck : S.all (checkEntry i.val n) = true)
    (hnodup : (S.map Prod.fst).Nodup)
    (hP_lt : (S.map (fun t => t.1 ^ t.2.2)).prod < (S.map (fun t => t.1 ^ t.2.1)).prod)
    (hsig_le : (S.map (fun t => geomSumNat t.1 t.2.1)).prod ≤
      (S.map (fun t => geomSumNat t.1 t.2.2)).prod) :
    ¬ IsHighlyAbundant (Phi i n) := by
  rintro ⟨N, hNpos, hNq, hHA⟩
  have hentry : ∀ t ∈ S, t.1.Prime ∧ t.1 ≤ n ∧
      ⌊Real.logb (t.1 : ℝ) (arg i n t.1)⌋ - 1 = (t.2.1 : ℤ) := by
    intro t ht
    exact checkEntry_sound i n t (List.all_eq_true.mp hcheck t ht)
  have hprimes : ∀ t ∈ S, t.1.Prime := fun t ht => (hentry t ht).1
  have hfac : ∀ t ∈ S, N.factorization t.1 = t.2.1 := fun t ht =>
    factorization_eq_of_eq_Phi i n N t.1 t.2.1 hNpos hNq
      (hentry t ht).1 (hentry t ht).2.1 (hentry t ht).2.2
  set P := (S.map (fun t => t.1 ^ t.2.1)).prod
  set P' := (S.map (fun t => t.1 ^ t.2.2)).prod
  have hPpos : 0 < P := prod_map_pow_pos S (fun t => t.2.1) hprimes
  have hP'pos : 0 < P' := prod_map_pow_pos S (fun t => t.2.2) hprimes
  obtain ⟨hP_dvd, hP_fac⟩ := prod_pow_dvd_and_factorization N S hprimes hnodup hfac
  set R := N / P
  have hN_eq : R * P = N := Nat.div_mul_cancel hP_dvd
  have hRpos : 0 < R :=
    Nat.pos_of_ne_zero (fun hR0 => by
      rw [hR0, zero_mul] at hN_eq
      exact Nat.ne_of_gt hNpos hN_eq.symm)
  have hR_cop : ∀ t ∈ S, Nat.Coprime R t.1 := by
    intro t ht
    have hNfac := congrArg (fun k => k.factorization t.1) hN_eq
    rw [Nat.factorization_mul (Nat.ne_of_gt hRpos) (Nat.ne_of_gt hPpos),
      Finsupp.add_apply, hP_fac t ht, hfac t ht] at hNfac
    have hRfac0 : R.factorization t.1 = 0 := by omega
    have hnotdvd : ¬ (t.1 ∣ R) := by
      intro hdvd
      have hpos : 0 < R.factorization t.1 :=
        Nat.Prime.factorization_pos_of_dvd (hprimes t ht) (Nat.ne_of_gt hRpos) hdvd
      omega
    exact ((hprimes t ht).coprime_iff_not_dvd.mpr hnotdvd).symm
  have hcop_P : Nat.Coprime R P := coprime_prod_map_pow R S (fun t => t.2.1) hR_cop
  have hcop_P' : Nat.Coprime R P' := coprime_prod_map_pow R S (fun t => t.2.2) hR_cop
  set m := R * P'
  have hm_pos : 0 < m := Nat.mul_pos hRpos hP'pos
  have hm_lt : m < N := by
    rw [← hN_eq]
    exact Nat.mul_lt_mul_of_pos_left hP_lt hRpos
  have hlt_sig : ArithmeticFunction.sigma 1 m < ArithmeticFunction.sigma 1 N := hHA m hm_pos hm_lt
  rw [← hN_eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_P,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_P',
    sigma_prod_map_pow S (fun t => t.2.1) hprimes hnodup,
    sigma_prod_map_pow S (fun t => t.2.2) hprimes hnodup] at hlt_sig
  have hle_sig :
      ArithmeticFunction.sigma 1 R * (S.map (fun t => geomSumNat t.1 t.2.1)).prod ≤
      ArithmeticFunction.sigma 1 R * (S.map (fun t => geomSumNat t.1 t.2.2)).prod :=
    Nat.mul_le_mul_left _ hsig_le
  omega

/-! ### Part 4: Concrete Witnesses and Complete Disproofs of All Four Open Questions -/

/-- 8-prime perturbation witness disproving `IsHighlyAbundant (Phi 0 266847)`. -/
def witness0 : List (ℕ × ℕ × ℕ) :=
  [(2, 18, 17), (3, 11, 10), (7, 6, 5), (41, 2, 3),
   (26113, 1, 0), (26153, 1, 0), (26339, 0, 1), (26561, 0, 1)]

/-- Shared 6-prime perturbation witness disproving both `IsHighlyAbundant (Phi 1 271998)`
and `IsHighlyAbundant (Phi 2 271998)`. -/
def witness12 : List (ℕ × ℕ × ℕ) :=
  [(7, 5, 6), (17, 3, 4), (223, 1, 2),
   (26539, 1, 0), (26681, 1, 0), (26683, 0, 1)]

set_option maxRecDepth 4096 in
private lemma not_ha_phi0 : ¬ IsHighlyAbundant (Phi 0 266847) :=
  not_isHighlyAbundant_of_cert 0 266847 witness0
    (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
private lemma not_ha_phi1 : ¬ IsHighlyAbundant (Phi 1 271998) :=
  not_isHighlyAbundant_of_cert 1 271998 witness12
    (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
private lemma not_ha_phi2 : ¬ IsHighlyAbundant (Phi 2 271998) :=
  not_isHighlyAbundant_of_cert 2 271998 witness12
    (by decide) (by decide) (by decide) (by decide)

/-- Disproof of the first construction: `Phi 0 266847` is not highly abundant. -/
theorem mathoverflow_515124.variants.first :
    ¬ (∀ n : ℕ, 1 ≤ n → IsHighlyAbundant (Phi 0 n)) :=
  fun h => not_ha_phi0 (h 266847 (by decide))

/-- Disproof of the second construction: `Phi 1 271998` is not highly abundant. -/
theorem mathoverflow_515124.variants.second :
    ¬ (∀ n : ℕ, 1 ≤ n → IsHighlyAbundant (Phi 1 n)) :=
  fun h => not_ha_phi1 (h 271998 (by decide))

/-- Disproof of the third construction: `Phi 2 271998` is not highly abundant. -/
theorem mathoverflow_515124.variants.third :
    ¬ (∀ n : ℕ, 1 ≤ n → IsHighlyAbundant (Phi 2 n)) :=
  fun h => not_ha_phi2 (h 271998 (by decide))

/-- Disproof of the combined question: not all three constructions always produce highly
abundant numbers. -/
theorem mathoverflow_515124 :
    ¬ (∀ i : Fin 3, ∀ n : ℕ, 1 ≤ n → IsHighlyAbundant (Phi i n)) :=
  fun h => not_ha_phi0 (h 0 266847 (by decide))

end Mathoverflow515124
