import OMAReductions.R_oeis_a224274_R1_H2_R1
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Credit: @Bazzuri-oss
-- The carry criterion below is adapted from the merged reduction by @EuclidesPinheiro.
-- This reduction is orthogonal to @wangjinyuan's proposed binary reduction, PR 189588.

namespace OMA.R_oeis_a224274_R1_H2_R1_H1_R2

open OMA.S_oeis_a224274

theorem firstOrder (x : ℤ) (u : ℕ) :
    ∃ d : ℤ, (1+x)^u = 1 + (u:ℤ)*x + x^2*d := by
  induction u with
  | zero => exact ⟨0, by simp⟩
  | succ u ih =>
    obtain ⟨d,hd⟩ := ih
    refine ⟨d*(1+x)+(u:ℤ), ?_⟩
    rw [pow_succ, hd, Nat.cast_succ]
    ring

/-- The normalized error in repeated cubing of -8 is always one modulo nine. -/
theorem liftThree (k : ℕ) :
    ∃ q : ℤ, (-8:ℤ)^((3:ℕ)^k) = 1 - (3:ℤ)^(k+2)*(1+9*q) := by
  induction k with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    obtain ⟨q,hq⟩ := ih
    let a : ℤ := 3^k
    let c : ℤ := 1+9*q
    have hh : (-8:ℤ)^((3:ℕ)^k) = 1 - 9*a*c := by
      rw [hq]
      simp only [a,c,pow_add]
      ring
    refine ⟨q - a*c^2 + 3*a^2*c^3, ?_⟩
    rw [pow_succ (3:ℕ), pow_mul, hh]
    simp only [a,c,pow_add,pow_one]
    ring

/-- The size of the modulus increases with k; this is not a finite certificate. -/
theorem exactCofactorThree (k u : ℕ) (hu : Odd u) :
    ∃ z : ℤ, (2:ℤ)^(((3:ℕ)^k*3)*u) + 1 =
      (3:ℤ)^(k+2) * ((u:ℤ) + 9*z) := by
  obtain ⟨q,hq⟩ := liftThree k
  let a : ℤ := 3^k
  let c : ℤ := 1+9*q
  have hh : (-8:ℤ)^((3:ℕ)^k) = 1 + (-9*a*c) := by
    rw [hq]
    simp only [a,c,pow_add]
    ring
  obtain ⟨d,hd⟩ := firstOrder (-9*a*c) u
  refine ⟨(u:ℤ)*q - a*c^2*d, ?_⟩
  have hbase : (2:ℤ)^(3:ℕ) = 8 := by norm_num
  have hp : (-8:ℤ)^(((3:ℕ)^k)*u) = -((2:ℤ)^(((3:ℕ)^k*3)*u)) := by
    have ho : Odd (((3:ℕ)^k)*u) := (Odd.pow (by decide : Odd (3:ℕ))).mul hu
    rw [ho.neg_pow, show (3:ℕ)^k*3 = 3*((3:ℕ)^k) by ac_rfl,
      mul_assoc, pow_mul (2:ℤ) (3:ℕ), hbase]
  rw [pow_mul, hh, hd] at hp
  calc
    _ = 1 - (1 + (u:ℤ)*(-9*a*c) + (-9*a*c)^2*d) := by rw [hp]; ring
    _ = _ := by simp only [a,c,pow_add]; ring

/-- The second-order expansion avoids enumerating the terms for a large prime. -/
theorem secondOrder (x : ℤ) (u : ℕ) :
    ∃ d : ℤ, (1+x)^u = 1 + (u:ℤ)*x + (u.choose 2:ℤ)*x^2 + x^3*d := by
  induction u with
  | zero => exact ⟨0, by simp⟩
  | succ u ih =>
    obtain ⟨d,hd⟩ := ih
    refine ⟨d*(1+x)+(u.choose 2:ℤ), ?_⟩
    rw [pow_succ, hd, Nat.choose_succ_succ' u 1, Nat.choose_one_right,
      Nat.cast_succ, Nat.cast_add]
    ring

/-- Only divisibility of the second binomial coefficient is needed. -/
theorem liftOdd (p k : ℕ) (r : ℤ) (hr : (p.choose 2:ℤ) = (p:ℤ)*r) :
    ∃ q : ℤ, (1-3*(p:ℤ))^(p^k) = 1 - (p:ℤ)^(k+1)*(3+(p:ℤ)*q) := by
  induction k with
  | zero => exact ⟨0, by simp [mul_comm]⟩
  | succ k ih =>
    obtain ⟨q,hq⟩ := ih
    let a : ℤ := (p:ℤ)^k
    let c : ℤ := 3+(p:ℤ)*q
    have hh : (1-3*(p:ℤ))^(p^k) = 1 + (-(p:ℤ)*a*c) := by
      rw [hq]
      simp only [a,c,pow_add,pow_one]
      ring
    obtain ⟨d,hd⟩ := secondOrder (-(p:ℤ)*a*c) p
    refine ⟨q - a*c^2*r + a^2*c^3*d, ?_⟩
    rw [pow_succ p, pow_mul, hh, hd, hr]
    simp only [a,c,pow_add,pow_one]
    ring

theorem exactCofactorOdd (p d k u : ℕ) (r : ℤ)
    (hr : (p.choose 2:ℤ) = (p:ℤ)*r) (hp : Odd p) (hu : Odd u)
    (hb : (2:ℤ)^d + 1 = 3*(p:ℤ)) :
    ∃ z : ℤ, (2:ℤ)^((d*p^k)*u) + 1 =
      (p:ℤ)^(k+1) * (3*(u:ℤ) + (p:ℤ)*z) := by
  obtain ⟨q,hq⟩ := liftOdd p k r hr
  let a : ℤ := (p:ℤ)^k
  let c : ℤ := 3+(p:ℤ)*q
  have hh : (1-3*(p:ℤ))^(p^k) = 1 + (-(p:ℤ)*a*c) := by
    rw [hq]
    simp only [a,c,pow_add,pow_one]
    ring
  obtain ⟨e,he⟩ := firstOrder (-(p:ℤ)*a*c) u
  refine ⟨(u:ℤ)*q-a*c^2*e, ?_⟩
  have hbase : 1-3*(p:ℤ) = -((2:ℤ)^d) := by rw [← hb]; ring
  have hs : (1-3*(p:ℤ))^((p^k)*u) = -((2:ℤ)^((d*p^k)*u)) := by
    rw [hbase, ((hp.pow).mul hu).neg_pow, mul_assoc, pow_mul (2:ℤ) d]
  rw [pow_mul, hh, he] at hs
  calc
    _ = 1 - (1 + (u:ℤ)*(-(p:ℤ)*a*c) + (-(p:ℤ)*a*c)^2*e) := by rw [hs]; ring
    _ = _ := by simp only [a,c,pow_add,pow_one]; ring

theorem exactCofactorEleven (k u : ℕ) (hu : Odd u) :
    ∃ z : ℤ, (2:ℤ)^((5*11^k)*u) + 1 = 11^(k+1)*(3*(u:ℤ)+11*z) :=
  exactCofactorOdd 11 5 k u 5 (by decide) (by decide) hu (by decide)

private theorem a_eq_choose {n : ℕ} (hn : 0 < n) :
    a n = (4 * n - 1).choose (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have htop : 4 * (k + 1) - 1 = 4 * k + 3 := by omega
  have hsucc : 4 * k + 3 + 1 = 4 * (k + 1) := by omega
  have h := Nat.add_one_mul_choose_eq (4 * k + 3) k
  rw [hsucc] at h
  have hchoose : 4 * (4 * k + 3).choose k = (4 * (k + 1)).choose (k + 1) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  simp [a, htop, ← hchoose]

private theorem scaled_carry {z m P : ℕ} (hz : 0 < z) (hm : 0 < m) (hP : 0 < P)
    (hc : P ≤ (m - 1) % P + (3 * m) % P) :
    z * P ≤ (z * m - 1) % (z * P) + (3 * (z * m)) % (z * P) := by
  have heq : z * m - 1 = z * (m - 1) + (z - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have hzle : z ≤ z * m := by simpa using Nat.mul_le_mul_left z hm
    omega
  have hquot :
      z * (m - 1) + (z - 1) =
        (z * ((m - 1) % P) + (z - 1)) + (z * P) * ((m - 1) / P) := by
    conv_lhs => rw [← Nat.mod_add_div (m - 1) P]
    ring
  have hlt : z * ((m - 1) % P) + (z - 1) < z * P := by
    have hlt' := Nat.mod_lt (m - 1) hP
    have hh : z * (((m - 1) % P) + 1) ≤ z * P := Nat.mul_le_mul_left z hlt'
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega
  have hr₁ : (z * m - 1) % (z * P) = z * ((m - 1) % P) + (z - 1) := by
    rw [heq, hquot, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hr₂ : (3 * (z * m)) % (z * P) = z * ((3 * m) % P) := by
    rw [show 3 * (z * m) = z * (3 * m) by ring, Nat.mul_mod_mul_left]
  have hle := Nat.mul_le_mul_left z hc
  rw [Nat.mul_add] at hle
  omega

private theorem prime_dvd_a_of_carry {p e m j : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hj : 0 < j) (hc : p ^ j ≤ (m - 1) % p ^ j + (3 * m) % p ^ j) :
    p ∣ a (p ^ e * m) := by
  have hshift := scaled_carry (pow_pos hp.pos e) hm (pow_pos hp.pos j) hc
  rw [← pow_add] at hshift
  let n := p ^ e * m
  let b := Nat.log p (4 * n - 1) + (e + j) + 1
  have hpos : 0 < n := Nat.mul_pos (pow_pos hp.pos e) hm
  have hsub : 4 * n - 1 - (n - 1) = 3 * n := by omega
  have hcount : 0 < (a n).factorization p := by
    rw [a_eq_choose hpos, Nat.factorization_choose (b := b) hp
      (by omega : n - 1 ≤ 4 * n - 1) (by dsimp [b]; omega), hsub]
    apply Finset.card_pos.mpr
    refine ⟨e + j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ?_, hshift⟩⟩
    dsimp [b]
    omega
  by_contra h
  rw [Nat.factorization_eq_zero_of_not_dvd h] at hcount
  exact (Nat.lt_irrefl 0) hcount

private theorem carry_free_of_congruence {n : ℕ} (hn : 0 < n)
    (h : a n ≡ 1 [MOD n ^ 3]) (p e m j : ℕ) (hp : p.Prime) (he : 0 < e)
    (heq : n = p ^ e * m) (hj : 0 < j) :
    (m - 1) % p ^ j + (3 * m) % p ^ j < p ^ j := by
  have hm : 0 < m := by
    by_contra hm
    simp [Nat.eq_zero_of_not_pos hm] at heq
    omega
  have hdvd : p ∣ n := heq.symm ▸ (dvd_pow_self p he.ne').trans (dvd_mul_right _ _)
  by_contra hcarry
  have ha : p ∣ a n := heq.symm ▸ prime_dvd_a_of_carry hp hm hj (by omega :
    p ^ j ≤ (m - 1) % p ^ j + (3 * m) % p ^ j)
  have hh := h.of_dvd (hdvd.trans (dvd_pow_self n (by decide : 3 ≠ 0)))
  change a n % p = 1 % p at hh
  rw [Nat.dvd_iff_mod_eq_zero.mp ha, Nat.mod_eq_of_lt hp.one_lt] at hh
  omega


/-- Binomial lifting with arbitrary initial cofactor c, retaining the factor 3. -/
theorem excludedThree (n k u : ℕ) (hu : Odd u) (hp : u%9=4 ∨ u%9=7 ∨ u%9=8)
    (hn : 3*n = 2*(2^(((3:ℕ)^k*3)*u)+1)) : ¬ (∀ p e m j : ℕ, p.Prime → 0 < e → ¬ p ∣ m → n = p^e*m → 0 < j →
      (m-1)%p^j + (3*m)%p^j < p^j) := by
  obtain ⟨z,hz⟩ := exactCofactorThree k u hu
  have hn' : 3*(n:ℤ) = 2*(2^(((3:ℕ)^k*3)*u)+1) := by exact_mod_cast hn
  rw [hz] at hn'
  have hn'' : (n:ℤ) = (3:ℤ)^(k+1)*(2*(u:ℤ)+18*z) := by
    apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
    calc
      _ = _ := hn'
      _ = _ := by simp only [pow_add,pow_one]; ring
  have hd : (3:ℕ)^(k+1) ∣ n := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    exact ⟨_,hn''⟩
  obtain ⟨m,hm⟩ := hd
  have hm' : (n:ℤ) = (3:ℤ)^(k+1)*(m:ℤ) := by exact_mod_cast hm
  have hunit : (m:ℤ) = 2*(u:ℤ)+18*z :=
    mul_left_cancel₀ (pow_ne_zero _ (by decide)) (hm'.symm.trans hn'')
  have hnd : ¬ 3 ∣ m := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  have ht : 9 ≤ (m-1)%9 + (3*m)%9 := by
    rcases hp with hp | hp | hp <;> omega
  intro hf
  have hh := hf 3 (k+1) m 2 (by decide) (by omega) hnd hm (by decide)
  norm_num at hh
  omega


theorem excludedEleven (n k u : ℕ) (hu : Odd u) (hp : u%11=3 ∨ u%11=5 ∨ u%11=7 ∨ u%11=9 ∨ u%11=10)
    (hn : 3*n = 2*(2^((5*11^k)*u)+1)) : ¬ (∀ p e m j : ℕ, p.Prime → 0 < e → ¬ p ∣ m → n = p^e*m → 0 < j →
      (m-1)%p^j + (3*m)%p^j < p^j) := by
  obtain ⟨z,hz⟩ := exactCofactorEleven k u hu
  have hn' : 3*(n:ℤ) = 2*(2^((5*11^k)*u)+1) := by exact_mod_cast hn
  rw [hz, ← mul_assoc, mul_comm 2, mul_assoc] at hn'
  have hd : (11:ℕ)^(k+1) ∣ 3*n := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    exact ⟨_,hn'⟩
  obtain ⟨m,hm⟩ := ((by decide : Nat.Coprime 11 3).pow_left (k+1)).dvd_of_dvd_mul_left hd
  have hm' : (n:ℤ) = (11:ℤ)^(k+1)*(m:ℤ) := by exact_mod_cast hm
  have hh : (11:ℤ)^(k+1)*(3*(m:ℤ)) =
      (11:ℤ)^(k+1)*(2*(3*(u:ℤ)+11*z)) := by
    calc
      _ = 3*(n:ℤ) := by rw [hm']; ring
      _ = _ := hn'
  have hunit := mul_left_cancel₀ (pow_ne_zero _ (by decide)) hh
  have hres : m%11 = (2*u)%11 := by omega
  have hnd : ¬ 11 ∣ m := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  have ht : 11 ≤ (m-1)%11 + (3*m)%11 := by
    rcases hp with hp | hp | hp | hp | hp <;> omega
  intro hf
  have hcarry := hf 11 (k+1) m 1 (by decide) (by omega) hnd hm (by decide)
  simp only [pow_one] at hcarry
  omega

theorem liftThree27 (k : ℕ) :
    ∃ q : ℤ, (-8:ℤ)^((3:ℕ)^(k+1)) = 1 - (3:ℤ)^(k+3)*(19+27*q) := by
  induction k with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    obtain ⟨q,hq⟩ := ih
    let a : ℤ := 3^k
    let c : ℤ := 19+27*q
    have hh : (-8:ℤ)^((3:ℕ)^(k+1)) = 1 - 27*a*c := by
      rw [hq]
      simp only [a,c,pow_add]
      ring
    refine ⟨q - a*c^2 + 9*a^2*c^3, ?_⟩
    rw [show (3:ℕ)^(k.succ+1) = 3^(k+1)*3 by rw [pow_succ], pow_mul, hh]
    simp only [a,c,pow_add,pow_one]
    ring

theorem exactCofactorThree27 (k u : ℕ) (hu : Odd u) :
    ∃ z : ℤ, (2:ℤ)^(((3:ℕ)^(k+1)*3)*u) + 1 =
      (3:ℤ)^(k+3) * (19*(u:ℤ) + 27*z) := by
  obtain ⟨q,hq⟩ := liftThree27 k
  let a : ℤ := 3^k
  let c : ℤ := 19+27*q
  have hh : (-8:ℤ)^((3:ℕ)^(k+1)) = 1 + (-27*a*c) := by
    rw [hq]
    simp only [a,c,pow_add]
    ring
  obtain ⟨d,hd⟩ := firstOrder (-27*a*c) u
  refine ⟨(u:ℤ)*q - a*c^2*d, ?_⟩
  have hbase : (2:ℤ)^(3:ℕ) = 8 := by norm_num
  have hp : (-8:ℤ)^(((3:ℕ)^(k+1))*u) = -((2:ℤ)^(((3:ℕ)^(k+1)*3)*u)) := by
    have ho : Odd (((3:ℕ)^(k+1))*u) := (Odd.pow (by decide : Odd (3:ℕ))).mul hu
    rw [ho.neg_pow, show (3:ℕ)^(k+1)*3 = 3*((3:ℕ)^(k+1)) by ac_rfl,
      mul_assoc, pow_mul (2:ℤ) (3:ℕ), hbase]
  rw [pow_mul, hh, hd] at hp
  calc
    _ = 1 - (1 + (u:ℤ)*(-27*a*c) + (-27*a*c)^2*d) := by rw [hp]; ring
    _ = _ := by simp only [a,c,pow_add]; ring

/-- An additional family for the original congruence, not detected by the mod-9 test. -/
theorem congruenceExcludedThree27 (n k u : ℕ) (hu : Odd u) (hr : u%27=2)
    (hn : 3*n = 2*(2^(((3:ℕ)^(k+1)*3)*u)+1)) : ¬ (a n ≡ 1 [MOD n^3]) := by
  intro hc
  have hnpos : 0 < n := by
    by_contra h
    have hz : n = 0 := by omega
    rw [hz] at hn
    simp at hn
  obtain ⟨z,hz⟩ := exactCofactorThree27 k u hu
  have hn' : 3*(n:ℤ) = 2*(2^(((3:ℕ)^(k+1)*3)*u)+1) := by exact_mod_cast hn
  rw [hz] at hn'
  have hn'' : (n:ℤ) = (3:ℤ)^(k+2)*(38*(u:ℤ)+54*z) := by
    apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
    calc
      _ = _ := hn'
      _ = _ := by simp only [pow_add,pow_one]; ring
  have hd : (3:ℕ)^(k+2) ∣ n := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    exact ⟨_,hn''⟩
  obtain ⟨m,hm⟩ := hd
  have hm' : (n:ℤ) = (3:ℤ)^(k+2)*(m:ℤ) := by exact_mod_cast hm
  have hunit : (m:ℤ) = 38*(u:ℤ)+54*z :=
    mul_left_cancel₀ (pow_ne_zero _ (by decide)) (hm'.symm.trans hn'')
  have hm27 : m%27=22 := by omega
  have hcarry := carry_free_of_congruence hnpos hc 3 (k+2) m 3
    (by decide) (by omega) hm (by decide)
  norm_num at hcarry
  omega


/-- Even candidates divisible by three, after the base-three exclusions. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → 3 ∣ n →
    (∀ p e m j : ℕ, p.Prime → 0 < e → ¬ p ∣ m → n = p^e*m → 0 < j →
      (m-1)%p^j + (3*m)%p^j < p^j) →
    (∀ k u : ℕ, Odd u → (u%9=4 ∨ u%9=7 ∨ u%9=8) →
      3*n ≠ 2*(2^((3^k*3)*u)+1)) →
    (∀ k u : ℕ, Odd u → u%27=2 →
      3*n ≠ 2*(2^((3^(k+1)*3)*u)+1)) →
    ¬ (a n ≡ 1 [MOD n^3])

/-- Even candidates not divisible by three, after the base-eleven exclusion. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ¬ 3 ∣ n →
    (∀ p e m j : ℕ, p.Prime → 0 < e → ¬ p ∣ m → n = p^e*m → 0 < j →
      (m-1)%p^j + (3*m)%p^j < p^j) →
    (∀ k u : ℕ, Odd u → (u%11=3 ∨ u%11=5 ∨ u%11=7 ∨ u%11=9 ∨ u%11=10) →
      3*n ≠ 2*(2^((5*11^k)*u)+1)) →
    ¬ (a n ≡ 1 [MOD n^3])

theorem main : H1 → H2 → OMA.R_oeis_a224274_R1_H2_R1.H1 := by
  intro h₁ h₂ n hn he hfree hc
  by_cases h : 3 ∣ n
  · apply h₁ n hn he h hfree _ _ hc
    · intro k u hu hr hh
      exact excludedThree n k u hu hr hh hfree
    · intro k u hu hr hh
      exact congruenceExcludedThree27 n k u hu hr hh hc
  · apply h₂ n hn he h hfree _ hc
    intro k u hu hr hh
    exact excludedEleven n k u hu hr hh hfree

end OMA.R_oeis_a224274_R1_H2_R1_H1_R2
