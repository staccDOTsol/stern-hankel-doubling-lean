/-
  Exact doubling factorization and infinite vanishing families for shifted
  Hankel determinants of Stern's diatomic sequence (follow-up to Guo-Niu Han,
  arXiv:2612.26228v3, Dec 2026):

  Define Stern's diatomic sequence s : Nat -> Nat by
    s 0 = 0, s 1 = 1, s (2 * k) = s k, s (2 * k + 1) = s k + s (k + 1),
  and the companion sequence t (k) = (s k + s (k + 1) + s (k + 2)) / 2 (exact
  integer for every k : Nat). Write
    H_n(ell) = det (s (i + j + ell))_{0 <= i, j < n}
    T_r(ell) = det (t (i + j + ell))_{0 <= i, j < r}
  over Int (Laplace determinant, zero Mathlib, zero Std).

  Main machine-checked theorems:
  1. Exact doubling factorization (stern_hankel_doubling):
     For ALL m >= 1 and ALL ell >= 0,
       H_{2*m - 1}(2 * ell) = (-2)^(m - 1) * H_m(ell) * T_{m - 1}(ell).
     This reduces every odd-order even-shift Stern Hankel determinant directly
     to half the order and half the shift.
  2. Binary-splitting identity (stern_split):
     For ALL a, m, r with r <= 2^a,
       s (m * 2^a + r) = s (2^a - r) * s m + s r * s (m + 1).
  3. Universal zero-scaling theorem (stern_hankel_zero_scale):
     If H_n(ell) admits a nonzero Int column relation (in particular if
     H_n(ell) = 0 with an explicit witness v), then for ALL a >= 0,
       H_{2^a * (n - 1) + 1}(2^a * ell) = 0.
  4. Complete proof of the "if" direction of Han's Conjecture 5.2 (and base
     case n = 4 of Conjecture 5.1) for ALL a >= 0 (conj52_if_direction):
       H_{3 * 2^a + 1}(2^a) = 0  for ALL a >= 0,
     via the exact four-term relation s(k+3*2^a) + s(k+2*2^a) - s(k+2^a) -
     2*s(k) = 0 for all 2^a <= k <= 4*2^a.
  5. Three additional infinite shifted vanishing families for ALL a >= 0:
       H_{11 * 2^a + 1}(7 * 2^a) = 0   (from (ell, n) = (7, 12)),
       H_{6 * 2^a + 1}(12 * 2^a) = 0   (from (ell, n) = (12, 7)),
       H_{6 * 2^a + 1}(18 * 2^a) = 0   (from (ell, n) = (18, 7)),
     with the (12, 7) and (18, 7) base cases explained directly by
     T_3(6) = 0 and T_3(9) = 0 under stern_hankel_doubling.
  6. Exact mod-2 characterization (stern_mod2_eq_zero_iff):
       s k % 2 = 0 <-> k % 3 = 0  for ALL k >= 0.

  Standalone Lean 4.37.1 proof (-DautoImplicit=false, zero imports, zero
  Mathlib, zero Std, zero set_option, zero sorry, zero native_decide;
  standard axioms only).

  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace SternHankelDoubling

-- ============================================================================
-- Section 0: Small Finite Sums and Alternating Signs over Int
-- ============================================================================

def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => f i.succ)

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, h ⟨0, Nat.zero_lt_succ n⟩]
    rw [ih (fun i => h i.succ)]

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem sumFin_neg {n : Nat} (f : Fin n → Int) :
    sumFin n (fun i => -f i) = -sumFin n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih (fun i => f i.succ)]
    omega

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih (fun i => f i.succ), Int.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih (fun i => f i.succ), Int.add_mul]

theorem sumFin_eq_zero_of_all {n : Nat} {f : Fin n → Int} (h : ∀ i, f i = 0) :
    sumFin n f = 0 := by
  rw [sumFin_congr h, sumFin_zero]

theorem sumFin_single {n : Nat} (j0 : Fin n) (f : Fin n → Int)
    (h : ∀ j, j ≠ j0 → f j = 0) :
    sumFin n f = f j0 := by
  induction n with
  | zero => exact j0.elim0
  | succ n ih =>
    simp only [sumFin]
    cases j0 using Fin.cases with
    | zero =>
      have : sumFin n (fun i => f i.succ) = 0 :=
        sumFin_eq_zero_of_all (fun i => h i.succ (Fin.succ_ne_zero i))
      rw [this]; change f ⟨0, Nat.zero_lt_succ n⟩ + 0 = f ⟨0, Nat.zero_lt_succ n⟩; omega
    | succ k =>
      have h0 : f ⟨0, Nat.zero_lt_succ n⟩ = 0 :=
        h ⟨0, Nat.zero_lt_succ n⟩ (fun e => Fin.succ_ne_zero k e.symm)
      have hrest := ih k (fun i => f i.succ) (fun i hi => h i.succ (fun e => hi (Fin.succ_inj.mp e)))
      rw [h0, hrest]; omega

theorem sumFin_pair_cancel {n : Nat} {j1 j2 : Fin n} (hne : j1 ≠ j2) (f : Fin n → Int)
    (h0 : ∀ j, j ≠ j1 → j ≠ j2 → f j = 0) (hc : f j1 + f j2 = 0) :
    sumFin n f = 0 := by
  induction n with
  | zero => exact j1.elim0
  | succ n ih =>
    simp only [sumFin]
    cases j1 using Fin.cases with
    | zero =>
      cases j2 using Fin.cases with
      | zero => exact absurd rfl hne
      | succ k2 =>
        have hr : sumFin n (fun i => f i.succ) = f k2.succ :=
          sumFin_single k2 (fun i => f i.succ) (fun i hi =>
            h0 i.succ (Fin.succ_ne_zero i) (fun e => hi (Fin.succ_inj.mp e)))
        rw [hr]; exact hc
    | succ k1 =>
      cases j2 using Fin.cases with
      | zero =>
        have hr : sumFin n (fun i => f i.succ) = f k1.succ :=
          sumFin_single k1 (fun i => f i.succ) (fun i hi =>
            h0 i.succ (fun e => hi (Fin.succ_inj.mp e)) (Fin.succ_ne_zero i))
        have hc' : f k1.succ + f ⟨0, Nat.zero_lt_succ n⟩ = 0 := hc
        omega
      | succ k2 =>
        have hzero : f ⟨0, Nat.zero_lt_succ n⟩ = 0 :=
          h0 ⟨0, Nat.zero_lt_succ n⟩
            (fun e => Fin.succ_ne_zero k1 e.symm)
            (fun e => Fin.succ_ne_zero k2 e.symm)
        have hrest := ih (fun e => hne (congrArg Fin.succ e)) (fun i => f i.succ)
          (fun i h1 h2 => h0 i.succ (fun e => h1 (Fin.succ_inj.mp e)) (fun e => h2 (Fin.succ_inj.mp e)))
          hc
        rw [hzero, hrest]; omega

theorem sumFin_comm {n m : Nat} (f : Fin n → Fin m → Int) :
    sumFin n (fun i => sumFin m (fun j => f i j)) =
    sumFin m (fun j => sumFin n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero m).symm
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.succ j), ← sumFin_add]

theorem sumFin_cast {n m : Nat} (h : n = m) (f : Fin m → Int) :
    sumFin n (fun i => f ⟨i.val, by omega⟩) = sumFin m f := by
  subst h; rfl

theorem sumFin_peel_last : ∀ (m : Nat) (f : Fin (m + 1) → Int),
    sumFin (m + 1) f = sumFin m (fun t => f ⟨t.val, by omega⟩) + f ⟨m, by omega⟩
  | 0, f => by simp [sumFin]
  | m + 1, f => by
    change f ⟨0, by omega⟩ + sumFin (m + 1) (fun t => f t.succ) =
           (f ⟨0, by omega⟩ + sumFin m (fun t => f ⟨t.val + 1, by omega⟩)) + f ⟨m + 1, by omega⟩
    rw [sumFin_peel_last m (fun t => f t.succ)]
    change f ⟨0, by omega⟩ + (sumFin m (fun t => f ⟨t.val + 1, by omega⟩) + f ⟨m + 1, by omega⟩) = _
    omega

theorem sumFin_eq_sumFin_append {a b : Nat} (f : Fin (a + b) → Int) :
    sumFin (a + b) f =
    sumFin a (fun i => f ⟨i.val, by omega⟩) +
    sumFin b (fun j => f ⟨a + j.val, by omega⟩) := by
  induction a with
  | zero =>
    simp only [sumFin, Nat.zero_add, Int.zero_add]
    exact sumFin_cast (Nat.zero_add b) (fun j => f ⟨j.val, by omega⟩)
  | succ a ih =>
    have hstep : sumFin ((a + 1) + b) f =
        f ⟨0, by omega⟩ + sumFin (a + b) (fun i => f ⟨i.val + 1, by omega⟩) := by
      have hcast : sumFin ((a + 1) + b) f =
          sumFin ((a + b) + 1) (fun i => f ⟨i.val, by omega⟩) :=
        (sumFin_cast (by omega : (a + b) + 1 = (a + 1) + b) f).symm
      rw [hcast]
      rfl
    rw [hstep, ih (fun i => f ⟨i.val + 1, by omega⟩)]
    simp only [sumFin]
    have h2 : sumFin b (fun j => f ⟨a + j.val + 1, by omega⟩) =
              sumFin b (fun j => f ⟨a + 1 + j.val, by omega⟩) :=
      sumFin_congr (fun j => by congr 1; exact Fin.ext (by dsimp; omega))
    have h1 : sumFin a (fun i => f ⟨i.val + 1, by omega⟩) =
              sumFin a (fun i => f ⟨i.succ.val, by omega⟩) :=
      sumFin_congr (fun i => by congr 1)
    rw [h1, h2]
    omega

theorem sumFin_single_pred {n : Nat} (f : Fin (n + 1) → Int) (j0 : Fin (n + 1))
    (h : ∀ j : Fin (n + 1), j ≠ j0 → f j = 0) : sumFin (n + 1) f = f j0 :=
  sumFin_single j0 f h

def negPow : Nat → Int
  | 0 => 1
  | n + 1 => -negPow n

theorem negPow_succ (n : Nat) : negPow (n + 1) = -negPow n := rfl

theorem negPow_mul_self (n : Nat) : negPow n * negPow n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [negPow, Int.neg_mul_neg, ih]

theorem negPow_add (a b : Nat) : negPow (a + b) = negPow a * negPow b := by
  induction a with
  | zero => simp [negPow]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, negPow_succ, ih, negPow_succ, Int.neg_mul]

theorem negPow_eq_one_or_neg_one (n : Nat) : negPow n = 1 ∨ negPow n = -1 := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rcases ih with h | h <;> simp [negPow, h]

/-- Pure-Init equivalent of (skipIdx): skip index j in Fin (n + 1). -/
def skipIdx {n : Nat} (j : Fin (n + 1)) (k : Fin n) : Fin (n + 1) :=
  if k.val < j.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

theorem skipIdx_val_lt {n : Nat} (j : Fin (n + 1)) (k : Fin n) (h : k.val < j.val) :
    (skipIdx j k).val = k.val := by
  dsimp [skipIdx]; rw [ite_eq_left h]

theorem skipIdx_val_ge {n : Nat} (j : Fin (n + 1)) (k : Fin n) (h : ¬ k.val < j.val) :
    (skipIdx j k).val = k.val + 1 := by
  dsimp [skipIdx]; rw [ite_eq_right h]

theorem skipIdx_val {n : Nat} (j : Fin (n + 1)) (k : Fin n) :
    (skipIdx j k).val = if k.val < j.val then k.val else k.val + 1 := by
  dsimp [skipIdx]; split <;> rfl

theorem skipIdx_ne {n : Nat} (j : Fin (n + 1)) (k : Fin n) :
    skipIdx j k ≠ j := by
  intro e
  have hv := congrArg Fin.val e
  by_cases h : k.val < j.val
  · rw [skipIdx_val_lt j k h] at hv; omega
  · rw [skipIdx_val_ge j k h] at hv; omega

theorem skipIdx_inj {n : Nat} (j : Fin (n + 1)) {k1 k2 : Fin n}
    (h : skipIdx j k1 = skipIdx j k2) : k1 = k2 := by
  have hv := congrArg Fin.val h
  apply Fin.ext
  dsimp [skipIdx] at hv
  split at hv <;> split at hv <;> dsimp at hv <;> omega

theorem exists_skipIdx_eq {n : Nat} (j x : Fin (n + 1)) (hne : x ≠ j) :
    ∃ k : Fin n, skipIdx j k = x := by
  have hnv : x.val ≠ j.val := fun e => hne (Fin.ext e)
  by_cases h : x.val < j.val
  · refine ⟨⟨x.val, by omega⟩, Fin.ext ?_⟩
    exact skipIdx_val_lt j ⟨x.val, by omega⟩ h
  · refine ⟨⟨x.val - 1, by have := x.isLt; omega⟩, Fin.ext ?_⟩
    rw [skipIdx_val_ge j ⟨x.val - 1, by have := x.isLt; omega⟩ (by dsimp; omega)]
    dsimp; omega

theorem negPow_skipIdx_mul {n : Nat} (j : Fin (n + 1)) (k : Fin n) :
    negPow (skipIdx j k).val * (if k.val < j.val then (1 : Int) else -1) = negPow k.val := by
  by_cases hlt : k.val < j.val
  · rw [skipIdx_val_lt j k hlt]; simp [hlt]
  · rw [skipIdx_val_ge j k hlt]; simp [hlt, negPow_succ]

-- ============================================================================
-- Section 1: Pure-Init Int Matrices and Laplace Determinant
-- ============================================================================

abbrev Mat (n : Nat) : Type := Fin n → Fin n → Int

def submat {n : Nat} (A : Mat (n + 1)) (j : Fin (n + 1)) : Mat n :=
  fun i k => A i.succ ((skipIdx j) k)

def det : (n : Nat) → Mat n → Int
  | 0, _ => 1
  | n + 1, A => sumFin (n + 1) (fun j => negPow j.val * A ⟨0, Nat.zero_lt_succ n⟩ j * det n (submat A j))

theorem det_congr {n : Nat} {A B : Mat n} (h : ∀ i j, A i j = B i j) :
    det n A = det n B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [det]
    refine sumFin_congr (fun j => ?_)
    rw [h ⟨0, Nat.zero_lt_succ n⟩ j]
    congr 1
    exact ih (A := submat A j) (B := submat B j) (fun i k => h i.succ (skipIdx j k))

def colFn {n : Nat} (A : Mat n) (j : Fin n) : Fin n → Int := fun i => A i j

def setCol {n : Nat} (A : Mat n) (j0 : Fin n) (v : Fin n → Int) : Mat n :=
  fun i j => if j = j0 then v i else A i j

def scaleCol {n : Nat} (A : Mat n) (j0 : Fin n) (c : Int) : Mat n :=
  setCol A j0 (fun i => c * A i j0)

def addCol {n : Nat} (A : Mat n) (j0 j1 : Fin n) (c : Int) : Mat n :=
  setCol A j0 (fun i => A i j0 + c * A i j1)

theorem det_setCol_add {n : Nat} (A : Mat n) (j0 : Fin n) (u v : Fin n → Int) :
    det n (setCol A j0 (fun i => u i + v i)) =
    det n (setCol A j0 u) + det n (setCol A j0 v) := by
  induction n with
  | zero => exact j0.elim0
  | succ n ih =>
    simp only [det, ← sumFin_add]
    refine sumFin_congr (fun j => ?_)
    by_cases hjj : j = j0
    · subst hjj
      have hs1 : submat (setCol A j (fun i => u i + v i)) j = submat A j := by
        funext i k; simp [submat, setCol, skipIdx_ne]
      have hs2 : submat (setCol A j u) j = submat A j := by
        funext i k; simp [submat, setCol, skipIdx_ne]
      have hs3 : submat (setCol A j v) j = submat A j := by
        funext i k; simp [submat, setCol, skipIdx_ne]
      rw [hs1, hs2, hs3]
      simp only [setCol, ↓reduceIte]
      rw [Int.mul_add, Int.add_mul]
    · have h0 : setCol A j0 (fun i => u i + v i) ⟨0, Nat.zero_lt_succ n⟩ j = A ⟨0, Nat.zero_lt_succ n⟩ j := by
        simp [setCol, hjj]
      have h0u : setCol A j0 u ⟨0, Nat.zero_lt_succ n⟩ j = A ⟨0, Nat.zero_lt_succ n⟩ j := by
        simp [setCol, hjj]
      have h0v : setCol A j0 v ⟨0, Nat.zero_lt_succ n⟩ j = A ⟨0, Nat.zero_lt_succ n⟩ j := by
        simp [setCol, hjj]
      obtain ⟨k0, hk0⟩ := exists_skipIdx_eq j j0 (Ne.symm hjj)
      have hsm : ∀ w : Fin (n + 1) → Int,
          submat (setCol A j0 w) j = setCol (submat A j) k0 (fun i => w i.succ) := by
        intro w; funext i k
        simp only [submat, setCol]
        by_cases hkk : k = k0
        · subst hkk; simp [hk0]
        · have hne : (skipIdx j) k ≠ j0 := fun e => hkk (skipIdx_inj j (e.trans hk0.symm))
          simp [hkk, hne]
      rw [h0, h0u, h0v, hsm, hsm, hsm, ih (submat A j) k0 (fun i => u i.succ) (fun i => v i.succ),
        Int.mul_add]

theorem det_setCol_mul {n : Nat} (A : Mat n) (j0 : Fin n) (c : Int) (u : Fin n → Int) :
    det n (setCol A j0 (fun i => c * u i)) = c * det n (setCol A j0 u) := by
  induction n with
  | zero => exact j0.elim0
  | succ n ih =>
    simp only [det, ← sumFin_mul_left]
    refine sumFin_congr (fun j => ?_)
    by_cases hjj : j = j0
    · subst hjj
      have hs1 : submat (setCol A j (fun i => c * u i)) j = submat A j := by
        funext i k; simp [submat, setCol, skipIdx_ne]
      have hs2 : submat (setCol A j u) j = submat A j := by
        funext i k; simp [submat, setCol, skipIdx_ne]
      rw [hs1, hs2]; simp only [setCol, ↓reduceIte]
      have : negPow j.val * (c * u ⟨0, Nat.zero_lt_succ n⟩) = c * (negPow j.val * u ⟨0, Nat.zero_lt_succ n⟩) := by
        rw [← Int.mul_assoc, Int.mul_comm (negPow j.val) c, Int.mul_assoc]
      rw [this, Int.mul_assoc]
    · have h0c : setCol A j0 (fun i => c * u i) ⟨0, Nat.zero_lt_succ n⟩ j = A ⟨0, Nat.zero_lt_succ n⟩ j := by
        simp [setCol, hjj]
      have h0u : setCol A j0 u ⟨0, Nat.zero_lt_succ n⟩ j = A ⟨0, Nat.zero_lt_succ n⟩ j := by
        simp [setCol, hjj]
      obtain ⟨k0, hk0⟩ := exists_skipIdx_eq j j0 (Ne.symm hjj)
      have hsm : ∀ w : Fin (n + 1) → Int,
          submat (setCol A j0 w) j = setCol (submat A j) k0 (fun i => w i.succ) := by
        intro w; funext i k
        simp only [submat, setCol]
        by_cases hkk : k = k0
        · subst hkk; simp [hk0]
        · have hne : (skipIdx j) k ≠ j0 := fun e => hkk (skipIdx_inj j (e.trans hk0.symm))
          simp [hkk, hne]
      rw [h0c, h0u, hsm, hsm, ih (submat A j) k0 (fun i => u i.succ)]
      rw [← Int.mul_assoc, Int.mul_comm _ c, Int.mul_assoc]

theorem det_scaleCol {n : Nat} (A : Mat n) (j0 : Fin n) (c : Int) :
    det n (scaleCol A j0 c) = c * det n A := by
  have heq : setCol A j0 (colFn A j0) = A := by
    funext i j; simp only [setCol, colFn]; split <;> rename_i h
    · subst h; rfl
    · rfl
  change det n (setCol A j0 (fun i => c * colFn A j0 i)) = c * det n A
  rw [det_setCol_mul, heq]

theorem det_col_zero {n : Nat} (A : Mat n) (j0 : Fin n) (hz : ∀ i, A i j0 = 0) :
    det n A = 0 := by
  have h : scaleCol A j0 0 = A := by
    funext i j; simp only [scaleCol, setCol]; split <;> rename_i he
    · subst he; simp [hz i]
    · rfl
  rw [← h, det_scaleCol, Int.zero_mul]

/-- Adjacent transposition on Fin n swapping k and k + 1. -/
def adjSwap {n : Nat} (k : Fin n) (hk : k.val + 1 < n) (x : Fin n) : Fin n :=
  if x.val = k.val then ⟨k.val + 1, hk⟩
  else if x.val = k.val + 1 then k
  else x

theorem adjSwap_invol {n : Nat} (k : Fin n) (hk : k.val + 1 < n) (x : Fin n) :
    adjSwap k hk (adjSwap k hk x) = x := by
  dsimp [adjSwap]
  split <;> rename_i h1
  · simp [h1.symm]; exact Fin.ext h1.symm
  · split <;> rename_i h2
    · simp; exact Fin.ext h2.symm
    · simp

theorem adjSwap_lt_left {n : Nat} (k : Fin n) (hk : k.val + 1 < n) :
    adjSwap k hk k = ⟨k.val + 1, hk⟩ := by
  simp [adjSwap]

theorem adjSwap_lt_right {n : Nat} (k : Fin n) (hk : k.val + 1 < n) :
    adjSwap k hk ⟨k.val + 1, hk⟩ = k := by
  simp [adjSwap]

theorem adjSwap_val {n : Nat} (k : Fin n) (hk : k.val + 1 < n) (x : Fin n) :
    (adjSwap k hk x).val =
      if x.val = k.val then k.val + 1
      else if x.val = k.val + 1 then k.val
      else x.val := by
  dsimp [adjSwap]
  split
  · rfl
  · split <;> rfl

theorem adjSwap_ne_other {n : Nat} (k : Fin n) (hk : k.val + 1 < n) (x : Fin n)
    (h1 : x.val ≠ k.val) (h2 : x.val ≠ k.val + 1) : adjSwap k hk x = x := by
  simp [adjSwap, h1, h2]

def swapColAdj {n : Nat} (k : Fin n) (hk : k.val + 1 < n) (A : Mat n) : Mat n :=
  fun i j => A i (adjSwap k hk j)

def swapRowAdj {n : Nat} (k : Fin n) (hk : k.val + 1 < n) (A : Mat n) : Mat n :=
  fun i j => A (adjSwap k hk i) j

theorem det_swapColAdj : ∀ {n : Nat} (k : Fin n) (hk : k.val + 1 < n) (A : Mat n),
    det n (swapColAdj k hk A) = -det n A
  | 0, k, _, _ => k.elim0
  | 1, k, hk, _ => by have := k.isLt; omega
  | n + 2, k, hk, A => by
    simp only [det, ← sumFin_neg]
    let k1 : Fin (n + 2) := ⟨k.val + 1, hk⟩
    have hkne : k ≠ k1 := fun e => by have := congrArg Fin.val e; dsimp [k1] at this; omega
    -- Split sum into j = k, j = k1, and j ∉ {k, k1}
    let f : Fin (n + 2) → Int := fun j =>
      negPow j.val * (swapColAdj k hk A) ⟨0, by omega⟩ j * det (n + 1) (submat (swapColAdj k hk A) j)
    let g : Fin (n + 2) → Int := fun j =>
      -(negPow j.val * A ⟨0, by omega⟩ j * det (n + 1) (submat A j))
    have hfg : ∀ j : Fin (n + 2), j ≠ k → j ≠ k1 → f j = g j := by
      intro j hjk hjk1
      have hjv1 : j.val ≠ k.val := fun e => hjk (Fin.ext e)
      have hjv2 : j.val ≠ k.val + 1 := fun e => hjk1 (Fin.ext e)
      have hswap_j : adjSwap k hk j = j := adjSwap_ne_other k hk j hjv1 hjv2
      have hk'_lt : (if k.val < j.val then k.val else k.val - 1) + 1 < n + 1 := by
        have := j.isLt; split <;> omega
      let k' : Fin (n + 1) := ⟨if k.val < j.val then k.val else k.val - 1, by
        have := j.isLt; split <;> omega⟩
      have hsub : submat (swapColAdj k hk A) j = swapColAdj k' hk'_lt (submat A j) := by
        funext i c
        dsimp [submat, swapColAdj]
        congr 1
        apply Fin.ext
        have hk'v : k'.val = if k.val < j.val then k.val else k.val - 1 := rfl
        have hnat : ∀ (kv jv cv : Nat), jv ≠ kv → jv ≠ kv + 1 →
            let adj := fun (m x : Nat) => if x = m then m + 1 else if x = m + 1 then m else x
            let sk := fun (m x : Nat) => if x < m then x else x + 1
            let kv' := if kv < jv then kv else kv - 1
            adj kv (sk jv cv) = sk jv (adj kv' cv) := by
          intro kv jv cv h1 h2
          by_cases hkj : kv < jv
          · have hkj1 : kv + 1 < jv := by omega
            by_cases hc1 : cv = kv
            · subst hc1; simp [hkj, hkj1]
            · by_cases hc2 : cv = kv + 1
              · subst hc2; simp [hkj, hkj1]
              · by_cases hc3 : cv < jv
                · simp [hkj, hc1, hc2, hc3]
                · simp [hkj, hc1, hc2, hc3, show cv + 1 ≠ kv by omega]
          · have hjk : jv < kv := by omega
            have hkp : kv ≥ 1 := by omega
            by_cases hc1 : cv = kv - 1
            · subst hc1
              have hlt1 : ¬ kv - 1 < jv := by omega
              have hlt2 : ¬ kv - 1 + 1 < jv := by omega
              simp [hkj, hlt1, show kv - 1 + 1 = kv by omega]
            · by_cases hc2 : cv = kv
              · rw [hc2]
                have hlt1 : ¬ kv < jv := by omega
                have hlt2 : ¬ kv - 1 < jv := by omega
                simp [hkj, hlt2, show kv - 1 + 1 = kv by omega, show kv ≠ kv - 1 by omega]
              · by_cases hc3 : cv < jv
                · simp [hkj, hc1, hc2, hc3, show cv ≠ kv - 1 + 1 by omega, show cv ≠ kv + 1 by omega]
                · simp [hkj, hc1, hc2, hc3, show cv ≠ kv - 1 + 1 by omega, show cv + 1 ≠ kv by omega]
        simpa only [adjSwap_val, skipIdx_val, hk'v] using hnat k.val j.val c.val hjv1 hjv2
      dsimp [f, g]
      have h0 : swapColAdj k hk A 0 j = A 0 j := by
        dsimp [swapColAdj]; rw [hswap_j]
      rw [h0, hsub, det_swapColAdj k' hk'_lt (submat A j), Int.mul_neg]
    have hfk : submat (swapColAdj k hk A) k = submat A k1 := by
      funext i c
      dsimp [submat, swapColAdj]
      congr 1
      apply Fin.ext
      have hnat : ∀ (kv cv : Nat),
          (let x := if cv < kv then cv else cv + 1
           if x = kv then kv + 1 else if x = kv + 1 then kv else x) =
          if cv < kv + 1 then cv else cv + 1 := by
        intro kv cv
        by_cases h1 : cv < kv
        · simp [h1, show cv < kv + 1 by omega, show cv ≠ kv by omega, show cv ≠ kv + 1 by omega]
        · by_cases h2 : cv = kv
          · subst h2; simp
          · simp [h1, h2, show ¬ cv < kv + 1 by omega, show cv + 1 ≠ kv by omega]
      simpa only [adjSwap_val, skipIdx_val, k1] using hnat k.val c.val
    have hfk1 : submat (swapColAdj k hk A) k1 = submat A k := by
      funext i c
      dsimp [submat, swapColAdj]
      congr 1
      apply Fin.ext
      have hnat : ∀ (kv cv : Nat),
          (let x := if cv < kv + 1 then cv else cv + 1
           if x = kv then kv + 1 else if x = kv + 1 then kv else x) =
          if cv < kv then cv else cv + 1 := by
        intro kv cv
        by_cases h1 : cv < kv
        · simp [h1, show cv < kv + 1 by omega, show cv ≠ kv by omega, show cv ≠ kv + 1 by omega]
        · by_cases h2 : cv = kv
          · subst h2; simp
          · simp [h1, h2, show ¬ cv < kv + 1 by omega, show cv + 1 ≠ kv by omega]
      simpa only [adjSwap_val, skipIdx_val, k1] using hnat k.val c.val
    have hdiff : sumFin (n + 2) (fun j => f j - g j) = 0 := by
      refine sumFin_pair_cancel hkne (fun j => f j - g j) (fun j h1 h2 => ?_) ?_
      · rw [hfg j h1 h2]; omega
      · dsimp [f, g]
        have ha1 : swapColAdj k hk A 0 k = A 0 k1 := by
          dsimp [swapColAdj]; rw [adjSwap_lt_left]
        have ha2 : swapColAdj k hk A 0 k1 = A 0 k := by
          dsimp [swapColAdj]; rw [adjSwap_lt_right]
        rw [ha1, ha2, hfk, hfk1]
        have hnp : negPow k1.val = -negPow k.val := by
          change negPow (k.val + 1) = -negPow k.val; rfl
        rw [hnp]
        simp only [Int.neg_mul]
        omega
    have hsub_eq : sumFin (n + 2) (fun j => f j - g j) = sumFin (n + 2) f - sumFin (n + 2) g := by
      simp only [Int.sub_eq_add_neg, sumFin_add, sumFin_neg]
    rw [hsub_eq] at hdiff
    change sumFin (n + 2) f = sumFin (n + 2) g
    omega

theorem det_eq_zero_of_eq_adj_cols {n : Nat} (k : Fin n) (hk : k.val + 1 < n) (A : Mat n)
    (heq : ∀ i, A i k = A i ⟨k.val + 1, hk⟩) : det n A = 0 := by
  have hsame : swapColAdj k hk A = A := by
    funext i j; dsimp [swapColAdj, adjSwap]
    split <;> rename_i h1
    · rw [← heq i]; congr 1; exact Fin.ext h1.symm
    · split <;> rename_i h2
      · rw [heq i]; congr 1; exact Fin.ext h2.symm
      · rfl
  have h := det_swapColAdj k hk A
  rw [hsame] at h
  omega

/-- Swap any two distinct columns j1 < j2 using adjacent transpositions. -/
theorem det_swap_cols_lt {n : Nat} : ∀ (d : Nat) (j1 j2 : Fin n),
    j1.val < j2.val → j2.val - j1.val = d →
    ∀ A : Mat n, det n (fun i j => A i (if j = j1 then j2 else if j = j2 then j1 else j)) = -det n A
  | 0, j1, j2, hlt, hd, _ => by omega
  | 1, j1, j2, hlt, hd, A => by
    have hlt1 : j1.val + 1 < n := by have := j2.isLt; omega
    have hj2 : j2 = ⟨j1.val + 1, hlt1⟩ := Fin.ext (by dsimp; omega)
    rw [hj2]
    have h := det_swapColAdj j1 hlt1 A
    rw [← h]; apply det_congr; intro i j
    dsimp [swapColAdj]
    congr 1; apply Fin.ext
    rw [adjSwap_val]
    by_cases h1 : j = j1
    · rw [h1, ite_eq_left rfl]; simp
    · have hv1 : j.val ≠ j1.val := fun e => h1 (Fin.ext e)
      rw [ite_eq_right h1, ite_eq_right hv1]
      by_cases h2 : j = ⟨j1.val + 1, hlt1⟩
      · rw [h2, ite_eq_left rfl]; simp
      · have hv2 : j.val ≠ j1.val + 1 := fun e => h2 (Fin.ext e)
        rw [ite_eq_right h2, ite_eq_right hv2]
  | d + 2, j1, j2, hlt, hd, A => by
    have hm_lt : j1.val + 1 < n := by have := j2.isLt; omega
    let jm : Fin n := ⟨j1.val + 1, hm_lt⟩
    let B := swapColAdj j1 hm_lt A
    have hB : det n B = -det n A := det_swapColAdj j1 hm_lt A
    let C : Mat n := fun i j => B i (if j = jm then j2 else if j = j2 then jm else j)
    have hC : det n C = -det n B :=
      det_swap_cols_lt (d + 1) jm j2 (by dsimp [jm]; omega) (by dsimp [jm]; omega) B
    let D := swapColAdj j1 hm_lt C
    have hD : det n D = -det n C := det_swapColAdj j1 hm_lt C
    have hDeq : D = fun i j => A i (if j = j1 then j2 else if j = j2 then j1 else j) := by
      funext i j
      dsimp [D, C, B, swapColAdj]
      congr 1; apply Fin.ext
      have hif : ∀ (x a b : Fin n),
          (if x = a then b else if x = b then a else x).val =
          if x.val = a.val then b.val else if x.val = b.val then a.val else x.val := by
        intro x a b
        by_cases hx1 : x = a
        · rw [ite_eq_left hx1, ite_eq_left (congrArg Fin.val hx1)]
        · have hx1v : x.val ≠ a.val := fun e => hx1 (Fin.ext e)
          rw [ite_eq_right hx1, ite_eq_right hx1v]
          by_cases hx2 : x = b
          · rw [ite_eq_left hx2, ite_eq_left (congrArg Fin.val hx2)]
          · have hx2v : x.val ≠ b.val := fun e => hx2 (Fin.ext e)
            rw [ite_eq_right hx2, ite_eq_right hx2v]
      simp only [adjSwap_val, hif, jm]
      have hne12 : j1.val ≠ j2.val := by omega
      have hne21 : j2.val ≠ j1.val := by omega
      have hne_m2 : j1.val + 1 ≠ j2.val := by omega
      have hne_2m : j2.val ≠ j1.val + 1 := by omega
      by_cases h1 : j.val = j1.val
      · simp [h1, hne21, hne_2m]
      · by_cases h2 : j.val = j1.val + 1
        · simp [h2, hne12, hne_m2]
        · by_cases h3 : j.val = j2.val
          · simp [h3, hne21, hne_2m]
          · simp [h1, h2, h3]
    rw [← hDeq, hD, hC, hB]
    omega

theorem det_eq_zero_of_eq_cols {n : Nat} {j1 j2 : Fin n} (hne : j1 ≠ j2) (A : Mat n)
    (heq : ∀ i, A i j1 = A i j2) : det n A = 0 := by
  have hlt_or : j1.val < j2.val ∨ j2.val < j1.val := by
    have : j1.val ≠ j2.val := fun e => hne (Fin.ext e)
    omega
  rcases hlt_or with hlt | hlt
  · have h := det_swap_cols_lt (j2.val - j1.val) j1 j2 hlt rfl A
    have hsame : (fun i j => A i (if j = j1 then j2 else if j = j2 then j1 else j)) = A := by
      funext i j; split <;> rename_i h1
      · subst h1; exact (heq i).symm
      · split <;> rename_i h2
        · subst h2; exact heq i
        · rfl
    rw [hsame] at h; omega
  · have h := det_swap_cols_lt (j1.val - j2.val) j2 j1 hlt rfl A
    have hsame : (fun i j => A i (if j = j2 then j1 else if j = j1 then j2 else j)) = A := by
      funext i j; split <;> rename_i h1
      · subst h1; exact heq i
      · split <;> rename_i h2
        · subst h2; exact (heq i).symm
        · rfl
    rw [hsame] at h; omega

theorem det_addCol {n : Nat} (A : Mat n) {j0 j1 : Fin n} (hne : j0 ≠ j1) (c : Int) :
    det n (addCol A j0 j1 c) = det n A := by
  rw [addCol, det_setCol_add, det_setCol_mul]
  have h0 : det n (setCol A j0 (fun i => A i j1)) = 0 :=
    det_eq_zero_of_eq_cols hne _ (fun i => by
      dsimp [setCol]; rw [ite_eq_left rfl, ite_eq_right hne.symm])
  have hsame : setCol A j0 (fun i => A i j0) = A := by
    funext i j; simp only [setCol]; split <;> rename_i h
    · subst h; rfl
    · rfl
  rw [h0, hsame, Int.mul_zero, Int.add_zero]

/-- If a matrix has a nontrivial Int column relation with v j0 != 0, det = 0. -/
theorem det_eq_zero_of_col_rel {n : Nat} (A : Mat n) (j0 : Fin n) (v : Fin n → Int)
    (hv : v j0 ≠ 0) (hr : ∀ i : Fin n, sumFin n (fun j => v j * A i j) = 0) :
    det n A = 0 := by
  have step : ∀ (k : Nat) (hk : k ≤ n),
      ∀ (B : Mat n),
        (∀ i j, j ≠ j0 → B i j = A i j) →
        (∀ i, B i j0 = v j0 * A i j0 + sumFin k (fun t =>
          if (⟨t.val, Nat.lt_of_lt_of_le t.isLt hk⟩ : Fin n) ≠ j0
          then v ⟨t.val, Nat.lt_of_lt_of_le t.isLt hk⟩ * A i ⟨t.val, Nat.lt_of_lt_of_le t.isLt hk⟩
          else 0)) →
        det n B = v j0 * det n A := by
    intro k
    induction k with
    | zero =>
      intro _ B hB1 hB0
      have hBeq : B = scaleCol A j0 (v j0) := by
        funext i j; by_cases hj : j = j0
        · subst hj; dsimp [scaleCol, setCol]; simp [hB0 i, sumFin]
        · simp [scaleCol, setCol, hj, hB1 i j hj]
      rw [hBeq, det_scaleCol]
    | succ k ih =>
      intro hk B hB1 hB0
      let jk : Fin n := ⟨k, by omega⟩
      by_cases hjk : jk = j0
      · refine ih (by omega) B hB1 (fun i => ?_)
        have h0 := hB0 i
        rw [sumFin_peel_last k] at h0
        have hlast : (if (⟨k, by omega⟩ : Fin n) ≠ j0 then v ⟨k, by omega⟩ * A i ⟨k, by omega⟩ else 0) = 0 :=
          ite_eq_right (fun e => e hjk)
        rw [hlast, Int.add_zero] at h0
        exact h0
      · let B' : Mat n := addCol B j0 jk (-(v jk))
        have hdet : det n B' = det n B := det_addCol B (Ne.symm hjk) (-(v jk))
        rw [← hdet]
        refine ih (by omega) B' (fun i j hj => by simp [B', addCol, setCol, hj, hB1 i j hj]) (fun i => ?_)
        have h0 := hB0 i
        rw [sumFin_peel_last k] at h0
        have hlast : (if (⟨k, by omega⟩ : Fin n) ≠ j0 then v ⟨k, by omega⟩ * A i ⟨k, by omega⟩ else 0) =
                     v jk * A i jk :=
          ite_eq_left hjk
        rw [hlast] at h0
        dsimp [B', addCol, setCol]
        rw [ite_eq_left rfl, h0, hB1 i jk hjk, Int.neg_mul]
        simp only [Int.add_assoc, Int.add_right_neg, Int.add_zero]
  let Z : Mat n := setCol A j0 (fun _ => 0)
  have hZ0 : det n Z = 0 := det_col_zero Z j0 (fun i => by simp [Z, setCol])
  have hrel : det n Z = v j0 * det n A := by
    refine step n (Nat.le_refl n) Z (fun i j hj => by simp [Z, setCol, hj]) (fun i => ?_)
    have hsplit : sumFin n (fun t => if t ≠ j0 then v t * A i t else 0) + v j0 * A i j0 =
                  sumFin n (fun t => v t * A i t) := by
      have hdiff : sumFin n (fun t => v t * A i t - (if t ≠ j0 then v t * A i t else 0)) = v j0 * A i j0 := by
        have hs := sumFin_single j0 (fun t => v t * A i t - (if t ≠ j0 then v t * A i t else 0))
          (fun t ht => by rw [ite_eq_left ht]; omega)
        simpa using hs
      simp only [Int.sub_eq_add_neg, sumFin_add, sumFin_neg] at hdiff
      omega
    have hri := hr i
    have hsplit' : sumFin n (fun t =>
        if (⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_refl n)⟩ : Fin n) ≠ j0
        then v ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_refl n)⟩ *
             A i ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_refl n)⟩
        else 0) + v j0 * A i j0 = sumFin n (fun t => v t * A i t) := hsplit
    simp only [Z, setCol, ↓reduceIte]
    omega
  rw [hZ0] at hrel
  rcases Int.mul_eq_zero.mp hrel.symm with h1 | h2
  · exact absurd h1 hv
  · exact h2

theorem sumFin_skipIdx {n : Nat} (j : Fin (n + 1)) (F : Fin (n + 1) → Int) :
    sumFin n (fun k => F ((skipIdx j) k)) =
    sumFin (n + 1) (fun x => if x = j then 0 else F x) := by
  induction n with
  | zero =>
    simp only [sumFin]
    have hj : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1) = j := Fin.ext (by have := j.isLt; omega)
    simp [hj]
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      change sumFin (n + 1) (fun k => F (skipIdx (0 : Fin (n + 2)) k)) =
             (if (0 : Fin (n + 2)) = 0 then 0 else F 0) +
             sumFin (n + 1) (fun k => if k.succ = (0 : Fin (n + 2)) then 0 else F k.succ)
      rw [ite_eq_left rfl, Int.zero_add]
      refine sumFin_congr (fun k => ?_)
      have hne : k.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero k
      have hsa : skipIdx (0 : Fin (n + 2)) k = k.succ := by
        apply Fin.ext; rw [skipIdx_val]; simp
      rw [ite_eq_right hne, hsa]
    | succ j' =>
      have hhead : (skipIdx j'.succ) ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
        simp [skipIdx]
      have hne0 : (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) ≠ j'.succ :=
        fun e => Fin.succ_ne_zero j' e.symm
      change F ((skipIdx j'.succ) ⟨0, Nat.zero_lt_succ n⟩) +
             sumFin n (fun k => F ((skipIdx j'.succ) k.succ)) =
             (if (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) = j'.succ then 0
              else F ⟨0, Nat.zero_lt_succ (n + 1)⟩) +
             sumFin (n + 1) (fun x => if x.succ = j'.succ then 0 else F x.succ)
      rw [hhead, ite_eq_right hne0]
      congr 1
      have htail : sumFin n (fun k => F ((skipIdx j'.succ) k.succ)) =
                   sumFin n (fun k => F (((skipIdx j') k).succ)) := by
        refine sumFin_congr (fun k => ?_)
        congr 1
        apply Fin.ext
        simp only [skipIdx_val, Fin.val_succ]
        split <;> split <;> omega
      rw [htail, ih j' (fun x => F x.succ)]
      refine sumFin_congr (fun x => ?_)
      by_cases hx : x = j'
      · subst hx; simp
      · have hxs : x.succ ≠ j'.succ := fun e => hx (Fin.succ_inj.mp e)
        simp [hx, hxs]

def pairSign (a b : Nat) : Int := if a < b then 1 else -1

theorem pairSign_antisymm {a b : Nat} (hne : a ≠ b) :
    pairSign a b = -pairSign b a := by
  dsimp [pairSign]
  by_cases h : a < b
  · have : ¬ b < a := by omega
    simp [h, this]
  · have : b < a := by omega
    simp [h, this]

def skipTwo {n : Nat} (j1 j2 : Fin (n + 2)) (c : Fin n) : Fin (n + 2) :=
  let a := min j1.val j2.val
  let b := max j1.val j2.val
  if c.val < a then ⟨c.val, by omega⟩
  else if c.val + 1 < b then ⟨c.val + 1, by omega⟩
  else ⟨c.val + 2, by omega⟩

theorem skipTwo_comm {n : Nat} (j1 j2 : Fin (n + 2)) (c : Fin n) :
    skipTwo j1 j2 c = skipTwo j2 j1 c := by
  dsimp [skipTwo]
  rw [Nat.min_comm j1.val j2.val, Nat.max_comm j1.val j2.val]

theorem skipIdx_skipIdx_eq_skipTwo {n : Nat} (j1 : Fin (n + 2)) (k : Fin (n + 1)) (c : Fin n) :
    (skipIdx j1) ((skipIdx k) c) = skipTwo j1 ((skipIdx j1) k) c := by
  apply Fin.ext
  have hval : (skipTwo j1 ((skipIdx j1) k) c).val =
      if c.val < min j1.val (skipIdx j1 k).val then c.val
      else if c.val + 1 < max j1.val (skipIdx j1 k).val then c.val + 1
      else c.val + 2 := by
    dsimp [skipTwo]
    split
    · rfl
    · split <;> rfl
  rw [hval]
  simp only [skipIdx_val]
  by_cases hk : k.val < j1.val
  · simp only [hk, ↓reduceIte]
    by_cases hc1 : c.val < k.val
    · simp [hc1, show c.val < j1.val by omega, show c.val < min j1.val k.val by omega]
    · by_cases hc2 : c.val + 1 < j1.val
      · simp [hc1, hc2, show ¬ c.val < min j1.val k.val by omega,
          show c.val + 1 < max j1.val k.val by omega]
      · simp [hc1, hc2, show ¬ c.val < min j1.val k.val by omega,
          show ¬ c.val + 1 < max j1.val k.val by omega]
  · simp only [hk, ↓reduceIte]
    by_cases hc1 : c.val < j1.val
    · simp [hc1, show c.val < k.val by omega, show c.val < min j1.val (k.val + 1) by omega]
    · by_cases hc2 : c.val < k.val
      · simp [hc1, hc2, show ¬ c.val < min j1.val (k.val + 1) by omega,
          show c.val + 1 < max j1.val (k.val + 1) by omega]
      · simp [hc2, show ¬ c.val < min j1.val (k.val + 1) by omega,
          show ¬ c.val + 1 < max j1.val (k.val + 1) by omega,
          show ¬ c.val + 1 < j1.val by omega]

theorem negPow_eq_skipIdx_pairSign {n : Nat} (j1 : Fin (n + 2)) (k : Fin (n + 1)) :
    negPow k.val = negPow ((skipIdx j1) k).val * pairSign ((skipIdx j1) k).val j1.val := by
  by_cases hlt : k.val < j1.val
  · have hv : ((skipIdx j1) k).val = k.val := skipIdx_val_lt j1 k hlt
    simp [hv, pairSign, hlt]
  · have hv : ((skipIdx j1) k).val = k.val + 1 := skipIdx_val_ge j1 k hlt
    have hgt : ¬ k.val + 1 < j1.val := by omega
    rw [hv, negPow_succ, pairSign, ite_eq_right hgt]
    simp

/-- Double Laplace expansion along rows 0 and 1. -/
theorem det_double_laplace {n : Nat} (M : Mat (n + 2)) :
    det (n + 2) M =
    sumFin (n + 2) (fun j1 => sumFin (n + 2) (fun j2 =>
      if j2 = j1 then 0
      else negPow j1.val * negPow j2.val * pairSign j2.val j1.val *
           M ⟨0, by omega⟩ j1 * M ⟨1, by omega⟩ j2 *
           det n (fun i c => M i.succ.succ (skipTwo j1 j2 c)))) := by
  change sumFin (n + 2) (fun j1 => negPow j1.val * M ⟨0, by omega⟩ j1 *
    sumFin (n + 1) (fun k => negPow k.val * submat M j1 ⟨0, by omega⟩ k * det n (submat (submat M j1) k))) = _
  refine sumFin_congr (fun j1 => ?_)
  rw [← sumFin_mul_left]
  have hS := sumFin_skipIdx j1 (fun j2 =>
    if j2 = j1 then 0
    else negPow j1.val * negPow j2.val * pairSign j2.val j1.val *
         M ⟨0, by omega⟩ j1 * M ⟨1, by omega⟩ j2 *
         det n (fun i c => M i.succ.succ (skipTwo j1 j2 c)))
  have hS' : sumFin (n + 1) (fun k =>
      if skipIdx j1 k = j1 then 0
      else negPow j1.val * negPow (skipIdx j1 k).val * pairSign (skipIdx j1 k).val j1.val *
           M ⟨0, by omega⟩ j1 * M ⟨1, by omega⟩ (skipIdx j1 k) *
           det n (fun i c => M i.succ.succ (skipTwo j1 (skipIdx j1 k) c))) =
      sumFin (n + 2) (fun j2 =>
      if j2 = j1 then 0
      else negPow j1.val * negPow j2.val * pairSign j2.val j1.val *
           M ⟨0, by omega⟩ j1 * M ⟨1, by omega⟩ j2 *
           det n (fun i c => M i.succ.succ (skipTwo j1 j2 c))) := by
    rw [hS]
    refine sumFin_congr (fun j2 => ?_)
    by_cases h : j2 = j1 <;> simp [h]
  rw [← hS']
  refine sumFin_congr (fun k => ?_)
  have hne : (skipIdx j1) k ≠ j1 := skipIdx_ne j1 k
  rw [ite_eq_right hne]
  have hsm : submat (submat M j1) k = fun i c => M i.succ.succ (skipTwo j1 ((skipIdx j1) k) c) := by
    funext i c; dsimp [submat]; rw [skipIdx_skipIdx_eq_skipTwo]
  have hrow1 : submat M j1 ⟨0, by omega⟩ k = M ⟨1, by omega⟩ ((skipIdx j1) k) := rfl
  rw [hsm, hrow1, negPow_eq_skipIdx_pairSign j1 k]
  have hring : ∀ (a b c d e f : Int),
      a * d * (b * c * e * f) = a * b * c * d * e * f := by
    intro a b c d e f
    calc a * d * (b * c * e * f)
        = a * (d * ((b * c) * e)) * f := by simp only [Int.mul_assoc]
      _ = a * (((b * c) * d) * e) * f := by
            rw [← Int.mul_assoc d (b * c) e, Int.mul_comm d (b * c), Int.mul_assoc (b * c) d e]
      _ = a * b * c * d * e * f := by simp only [Int.mul_assoc]
  exact hring _ _ _ _ _ _

/-- Swapping adjacent rows 0 and 1 negates det (double Laplace expansion). -/
theorem det_swapRow01 {n : Nat} (A : Mat (n + 2)) :
    det (n + 2) (swapRowAdj ⟨0, Nat.zero_lt_succ (n + 1)⟩ (Nat.succ_lt_succ (Nat.zero_lt_succ n)) A) =
    -det (n + 2) A := by
  let B := swapRowAdj ⟨0, Nat.zero_lt_succ (n + 1)⟩ (Nat.succ_lt_succ (Nat.zero_lt_succ n)) A
  have hB0 : ∀ j, B ⟨0, by omega⟩ j = A ⟨1, by omega⟩ j := fun _ => rfl
  have hB1 : ∀ j, B ⟨1, by omega⟩ j = A ⟨0, by omega⟩ j := fun _ => rfl
  have hBr : ∀ (i : Fin n) j, B i.succ.succ j = A i.succ.succ j := by
    intro i j; dsimp [B, swapRowAdj]
    refine congrArg (fun x => A x j) (Fin.ext ?_)
    dsimp [adjSwap]
  rw [det_double_laplace B, sumFin_comm, det_double_laplace A, ← sumFin_neg]
  refine sumFin_congr (fun j1 => ?_)
  rw [← sumFin_neg]
  refine sumFin_congr (fun j2 => ?_)
  by_cases h : j2 = j1
  · subst h; simp
  · have h' : j1 ≠ j2 := Ne.symm h
    rw [ite_eq_right h', ite_eq_right h]
    simp only [hB0, hB1, hBr]
    have hsk : (fun (i : Fin n) (c : Fin n) => A i.succ.succ (skipTwo j2 j1 c)) =
               (fun (i : Fin n) (c : Fin n) => A i.succ.succ (skipTwo j1 j2 c)) := by
      funext i c; rw [skipTwo_comm]
    rw [hsk]
    have hps : pairSign j1.val j2.val = -pairSign j2.val j1.val :=
      pairSign_antisymm (fun e => h' (Fin.ext e))
    rw [hps]
    have hring : ∀ (a b c d e f : Int),
        b * a * (-c) * e * d * f = -(a * b * c * d * e * f) := by
      intro a b c d e f
      rw [Int.mul_comm b a]
      simp only [Int.mul_neg, Int.neg_mul]
      congr 1
      calc a * b * c * e * d * f
          = a * b * c * (e * d) * f := by simp only [Int.mul_assoc]
        _ = a * b * c * (d * e) * f := by rw [Int.mul_comm e d]
        _ = a * b * c * d * e * f := by simp only [Int.mul_assoc]
    exact hring _ _ _ _ _ _

/-- Swapping any two adjacent rows k and k + 1 negates det. -/
theorem det_swapRowAdj : ∀ {n : Nat} (k : Fin n) (hk : k.val + 1 < n) (A : Mat n),
    det n (swapRowAdj k hk A) = -det n A
  | 0, k, _, _ => k.elim0
  | 1, k, hk, _ => by have := k.isLt; omega
  | n + 2, k, hk, A => by
    cases k using Fin.cases with
    | zero => exact det_swapRow01 A
    | succ k' =>
      have hk' : k'.val + 1 < n + 1 := by dsimp at hk; omega
      simp only [det, ← sumFin_neg]
      refine sumFin_congr (fun j => ?_)
      have hr0 : swapRowAdj k'.succ hk A ⟨0, by omega⟩ j = A ⟨0, by omega⟩ j := by
        dsimp [swapRowAdj]
        refine congrArg (fun x => A x j) (Fin.ext ?_)
        rw [adjSwap_val, ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]
      have hsub : submat (swapRowAdj k'.succ hk A) j = swapRowAdj k' hk' (submat A j) := by
        funext i c; dsimp [submat, swapRowAdj]
        congr 1; apply Fin.ext
        simp only [adjSwap_val, Fin.val_succ]
        by_cases h1 : i.val = k'.val
        · rw [ite_eq_left h1, ite_eq_left (by omega)]
        · rw [ite_eq_right h1, ite_eq_right (by omega)]
          by_cases h2 : i.val = k'.val + 1
          · rw [ite_eq_left h2, ite_eq_left (by omega)]
          · rw [ite_eq_right h2, ite_eq_right (by omega)]
      have ih := det_swapRowAdj k' hk' (submat A j)
      change negPow j.val * swapRowAdj k'.succ hk A ⟨0, by omega⟩ j *
             det (n + 1) (submat (swapRowAdj k'.succ hk A) j) =
             -(negPow j.val * A ⟨0, by omega⟩ j * det (n + 1) (submat A j))
      rw [hr0, hsub, ih, Int.mul_neg]

def conjSwapAdj {n : Nat} (k : Fin n) (hk : k.val + 1 < n) (A : Mat n) : Mat n :=
  swapRowAdj k hk (swapColAdj k hk A)

theorem det_conjSwapAdj {n : Nat} (k : Fin n) (hk : k.val + 1 < n) (A : Mat n) :
    det n (conjSwapAdj k hk A) = det n A := by
  dsimp [conjSwapAdj]
  rw [det_swapRowAdj, det_swapColAdj, Int.neg_neg]

def moveLeftIdx (r k x : Nat) : Nat :=
  if x = r then k
  else if r < x ∧ x ≤ k then x - 1
  else x

theorem moveLeftIdx_lt {n r k : Nat} (_hrk : r ≤ k) (hk : k < n) (x : Nat) (hx : x < n) :
    moveLeftIdx r k x < n := by
  dsimp [moveLeftIdx]
  split
  · omega
  · split <;> omega

theorem det_moveLeft : ∀ {n : Nat} (r k : Nat) (hrk : r ≤ k) (hk : k < n) (A : Mat n),
    det n (fun i j => A ⟨moveLeftIdx r k i.val, moveLeftIdx_lt hrk hk i.val i.isLt⟩
                        ⟨moveLeftIdx r k j.val, moveLeftIdx_lt hrk hk j.val j.isLt⟩) = det n A
  | n, r, k, hrk, hk, A => by
    by_cases heq : k = r
    · subst heq
      apply det_congr; intro i j
      have h : ∀ x : Nat, moveLeftIdx k k x = x := by
        intro x; dsimp [moveLeftIdx]
        split
        · omega
        · split <;> omega
      congr 1 <;> exact Fin.ext (h _)
    · have hk_pos : r ≤ k - 1 := by omega
      have hkm1 : (k - 1) + 1 < n := by omega
      let kf : Fin n := ⟨k - 1, by omega⟩
      let B : Mat n := conjSwapAdj kf hkm1 A
      have hB : det n B = det n A := det_conjSwapAdj kf hkm1 A
      have ih := det_moveLeft r (k - 1) hk_pos (by omega) B
      rw [hB] at ih
      rw [← ih]
      apply det_congr; intro i j
      dsimp [B, conjSwapAdj, swapRowAdj, swapColAdj]
      have hstep : ∀ (x : Nat) (hx : x < n),
          adjSwap kf hkm1 ⟨moveLeftIdx r (k - 1) x, moveLeftIdx_lt hk_pos (by omega) x hx⟩ =
          ⟨moveLeftIdx r k x, moveLeftIdx_lt hrk hk x hx⟩ := by
        intro x hx; apply Fin.ext
        rw [adjSwap_val]
        dsimp [moveLeftIdx, kf]
        let y := if x = r then k - 1 else if r < x ∧ x ≤ k - 1 then x - 1 else x
        change (if y = k - 1 then k - 1 + 1 else if y = k - 1 + 1 then k - 1 else y) =
               if x = r then k else if r < x ∧ x ≤ k then x - 1 else x
        by_cases h1 : x = r
        · have hy : y = k - 1 := by dsimp [y]; rw [ite_eq_left h1]
          rw [hy, ite_eq_left rfl, ite_eq_left h1]; omega
        · by_cases h2 : r < x ∧ x ≤ k - 1
          · have hy : y = x - 1 := by dsimp [y]; rw [ite_eq_right h1, ite_eq_left h2]
            rw [hy, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h1,
                ite_eq_left ⟨h2.1, by omega⟩]
          · have hy : y = x := by dsimp [y]; rw [ite_eq_right h1, ite_eq_right h2]
            rw [hy]
            by_cases h3 : x = k
            · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right h1,
                  ite_eq_left ⟨by omega, by omega⟩]; omega
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h1,
                  ite_eq_right (by omega)]
      exact congr (congrArg A (hstep i.val i.isLt).symm) (hstep j.val j.isLt).symm

def interleaveIdx (r x : Nat) : Nat :=
  if x < r then 2 * x
  else if x < 2 * r then 2 * (x - r) + 1
  else x

theorem interleaveIdx_lt {m r : Nat} (hr : r ≤ m + 1) (x : Nat) (hx : x < 2 * m + 1) :
    interleaveIdx r x < 2 * m + 1 := by
  dsimp [interleaveIdx]
  split
  · omega
  · split <;> omega

theorem det_interleave : ∀ {m : Nat} (r : Nat) (hr : r ≤ m + 1) (A : Mat (2 * m + 1)),
    det (2 * m + 1) (fun i j =>
      A ⟨interleaveIdx r i.val, interleaveIdx_lt hr i.val i.isLt⟩
        ⟨interleaveIdx r j.val, interleaveIdx_lt hr j.val j.isLt⟩) = det (2 * m + 1) A
  | m, 0, _, A => by
    apply det_congr; intro i j
    have h : ∀ x : Nat, interleaveIdx 0 x = x := by
      intro x; dsimp [interleaveIdx]
    congr 1 <;> exact Fin.ext (h _)
  | m, r + 1, hr, A => by
    have ih := det_interleave r (by omega) A
    let B : Mat (2 * m + 1) := fun i j =>
      A ⟨interleaveIdx r i.val, interleaveIdx_lt (by omega) i.val i.isLt⟩
        ⟨interleaveIdx r j.val, interleaveIdx_lt (by omega) j.val j.isLt⟩
    have hm := det_moveLeft r (2 * r) (by omega) (by omega) B
    rw [ih] at hm
    rw [← hm]
    apply det_congr; intro i j
    dsimp [B]
    have hstep : ∀ x : Nat, interleaveIdx r (moveLeftIdx r (2 * r) x) = interleaveIdx (r + 1) x := by
      intro x; dsimp [interleaveIdx, moveLeftIdx]
      by_cases h1 : x < r
      · have hne : x ≠ r := by omega
        have hnr : ¬ (r < x ∧ x ≤ 2 * r) := by omega
        simp [h1, hne, hnr, show x < r + 1 by omega]
      · by_cases h2 : x = r
        · rw [h2]; simp [show r < r + 1 by omega]; intro h; omega
        · by_cases h3 : x < 2 * r + 1
          · simp [h2, show r < x ∧ x ≤ 2 * r by omega, show ¬ (x - 1 < r) by omega,
              show x - 1 < 2 * r by omega, show ¬ (x < r + 1) by omega, show x < 2 * (r + 1) by omega]
            omega
          · by_cases h4 : x = 2 * r + 1
            · rw [h4]
              simp [show ¬ (2 * r + 1 < r) by omega, show 2 * r + 1 ≠ r by omega,
                show ¬ (r < 2 * r + 1 ∧ 2 * r + 1 ≤ 2 * r) by omega,
                show ¬ (2 * r + 1 < 2 * r) by omega, show ¬ (2 * r + 1 < r + 1) by omega,
                show 2 * r + 1 < 2 * (r + 1) by omega]
              omega
            · simp [h1, h2, show ¬ (r < x ∧ x ≤ 2 * r) by omega, show ¬ (x < 2 * r) by omega,
                show ¬ (x < r + 1) by omega, show ¬ (x < 2 * (r + 1)) by omega]
    congr 1 <;> exact Fin.ext (hstep _).symm

/-- Determinant of a block lower-triangular (p + q) x (p + q) matrix. -/
theorem det_block_lower : ∀ (p q : Nat) (M : Mat (p + q)),
    (∀ (i : Fin p) (j : Fin q), M ⟨i.val, by omega⟩ ⟨p + j.val, by omega⟩ = 0) →
    det (p + q) M =
    det p (fun i j => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) *
    det q (fun i j => M ⟨p + i.val, by omega⟩ ⟨p + j.val, by omega⟩)
  | 0, q, M, _ => by
    simp only [det, Int.one_mul]
    have hcast : ∀ {n m : Nat} (h : n = m) (A : Mat n),
        det n A = det m (fun i j => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) := by
      intro n m h A; subst h; rfl
    rw [hcast (Nat.zero_add q) M]
    exact det_congr (fun i j => by
      have hi : (⟨i.val, by omega⟩ : Fin (0 + q)) = ⟨0 + i.val, by omega⟩ := Fin.ext (Nat.zero_add i.val).symm
      have hj : (⟨j.val, by omega⟩ : Fin (0 + q)) = ⟨0 + j.val, by omega⟩ := Fin.ext (Nat.zero_add j.val).symm
      exact congr (congrArg M hi) hj)
  | p + 1, q, M, hzero => by
    have heq : (p + 1) + q = (p + q) + 1 := by omega
    have hdet_cast : ∀ {n m : Nat} (h : n = m) (A : Mat n),
        det n A = det m (fun i j => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) := by
      intro n m h A; subst h; rfl
    have hdet_eq : det ((p + 1) + q) M =
        sumFin ((p + q) + 1) (fun j =>
          negPow j.val * M ⟨0, by omega⟩ ⟨j.val, by omega⟩ *
          det (p + q) (fun i c => M ⟨i.val + 1, by omega⟩ ⟨(skipIdx j c).val, by omega⟩)) := by
      rw [hdet_cast heq M]; rfl
    rw [hdet_eq]
    let Dq : Int := det q (fun i j => M ⟨(p + 1) + i.val, by omega⟩ ⟨(p + 1) + j.val, by omega⟩)
    have hsum_split : sumFin (p + q + 1) (fun j =>
          negPow j.val * M ⟨0, by omega⟩ ⟨j.val, by omega⟩ *
          det (p + q) (fun i c => M ⟨i.val + 1, by omega⟩ ⟨(skipIdx j c).val, by omega⟩)) =
        sumFin (p + 1) (fun j =>
          negPow j.val * M ⟨0, by omega⟩ ⟨j.val, by omega⟩ *
          det (p + q) (fun i c => M ⟨i.val + 1, by omega⟩ ⟨(skipIdx (⟨j.val, by omega⟩ : Fin (p + q + 1)) c).val, by omega⟩)) := by
      rw [← sumFin_cast (by omega : (p + 1) + q = (p + q) + 1)
            (fun j => negPow j.val * M ⟨0, by omega⟩ ⟨j.val, by omega⟩ *
              det (p + q) (fun i c => M ⟨i.val + 1, by omega⟩ ⟨(skipIdx j c).val, by omega⟩))]
      rw [sumFin_eq_sumFin_append (a := p + 1) (b := q)]
      have hz : sumFin q (fun j =>
          negPow (p + 1 + j.val) *
          M ⟨0, by omega⟩ ⟨p + 1 + j.val, by omega⟩ *
          det (p + q) (fun i c => M ⟨i.val + 1, by omega⟩
            ⟨(skipIdx (⟨p + 1 + j.val, by omega⟩ : Fin (p + q + 1)) c).val, by omega⟩)) = 0 := by
        refine sumFin_eq_zero_of_all (fun j => ?_)
        have h := hzero ⟨0, by omega⟩ j
        rw [h, Int.mul_zero, Int.zero_mul]
      rw [hz, Int.add_zero]
    rw [hsum_split]
    have hterm : ∀ (j : Fin (p + 1)),
        det (p + q) (fun i c => M ⟨i.val + 1, by omega⟩
          ⟨(skipIdx (⟨j.val, by omega⟩ : Fin (p + q + 1)) c).val, by omega⟩) =
        det p (submat (fun i k => M ⟨i.val, by omega⟩ ⟨k.val, by omega⟩) j) * Dq := by
      intro j
      have hbl := det_block_lower p q (fun i c => M ⟨i.val + 1, by omega⟩
        ⟨(skipIdx (⟨j.val, by omega⟩ : Fin (p + q + 1)) c).val, by omega⟩)
        (fun i k => by
          have hsa : (skipIdx (⟨j.val, by omega⟩ : Fin (p + q + 1)) ⟨p + k.val, by omega⟩).val =
                     (p + 1) + k.val := by
            rw [skipIdx_val, ite_eq_right (by dsimp; have := j.isLt; omega)]; dsimp; omega
          have hfin : (⟨(skipIdx (⟨j.val, by omega⟩ : Fin (p + q + 1)) ⟨p + k.val, by omega⟩).val, by omega⟩ : Fin ((p + 1) + q)) =
                      ⟨(p + 1) + k.val, by omega⟩ := Fin.ext hsa
          rw [hfin]
          exact hzero ⟨i.val + 1, by omega⟩ k)
      rw [hbl]
      congr 1
      · apply det_congr; intro i c
        dsimp [submat]
        have hsa : (skipIdx (⟨j.val, by omega⟩ : Fin (p + q + 1)) ⟨c.val, by omega⟩).val =
                   (skipIdx j c).val := by
          rw [skipIdx_val, skipIdx_val]
        exact congrArg (M ⟨i.val + 1, by omega⟩) (Fin.ext hsa)
      · apply det_congr; intro i c
        have hsa : (skipIdx (⟨j.val, by omega⟩ : Fin (p + q + 1)) ⟨p + c.val, by omega⟩).val =
                   (p + 1) + c.val := by
          rw [skipIdx_val, ite_eq_right (by dsimp; have := j.isLt; omega)]; dsimp; omega
        exact (congrArg (fun a => M a _) (Fin.ext (by dsimp; omega))).trans
              (congrArg (M _) (Fin.ext hsa))
    calc sumFin (p + 1) (fun j =>
            negPow j.val * M ⟨0, by omega⟩ ⟨j.val, by omega⟩ *
            det (p + q) (fun i c => M ⟨i.val + 1, by omega⟩
              ⟨(skipIdx (⟨j.val, by omega⟩ : Fin (p + q + 1)) c).val, by omega⟩))
        = sumFin (p + 1) (fun j =>
            (negPow j.val * M ⟨0, by omega⟩ ⟨j.val, by omega⟩ *
             det p (submat (fun i k => M ⟨i.val, by omega⟩ ⟨k.val, by omega⟩) j)) * Dq) := by
          refine sumFin_congr (fun j => ?_)
          rw [hterm j, ← Int.mul_assoc]
      _ = det (p + 1) (fun i j => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) * Dq := by
          rw [sumFin_mul_right]; rfl

theorem det_scaleAllCols {n : Nat} (c : Int) (A : Mat n) :
    det n (fun i j => c * A i j) = c ^ n * det n A := by
  induction n with
  | zero => simp [det]
  | succ n ih =>
    simp only [det]
    have : ∀ j : Fin (n + 1),
        negPow j.val * (c * A ⟨0, by omega⟩ j) * det n (submat (fun i k => c * A i k) j) =
        (c * c ^ n) * (negPow j.val * A ⟨0, by omega⟩ j * det n (submat A j)) := by
      intro j
      have hsm : submat (fun i k => c * A i k) j = fun i k => c * submat A j i k := rfl
      rw [hsm, ih (submat A j)]
      calc negPow j.val * (c * A ⟨0, by omega⟩ j) * (c ^ n * det n (submat A j))
          = (negPow j.val * c) * A ⟨0, by omega⟩ j * (c ^ n * det n (submat A j)) := by
              rw [← Int.mul_assoc (negPow j.val) c (A ⟨0, by omega⟩ j)]
        _ = (c * negPow j.val) * A ⟨0, by omega⟩ j * (c ^ n * det n (submat A j)) := by
              rw [Int.mul_comm (negPow j.val) c]
        _ = c * ((negPow j.val * A ⟨0, by omega⟩ j) * (c ^ n * det n (submat A j))) := by
              simp only [Int.mul_assoc]
        _ = c * (c ^ n * (negPow j.val * A ⟨0, by omega⟩ j * det n (submat A j))) := by
              congr 1
              rw [← Int.mul_assoc _ (c ^ n), Int.mul_comm _ (c ^ n), Int.mul_assoc]
        _ = (c * c ^ n) * (negPow j.val * A ⟨0, by omega⟩ j * det n (submat A j)) := by
              rw [← Int.mul_assoc c (c ^ n)]
    calc sumFin (n + 1) (fun j => negPow j.val * (c * A ⟨0, by omega⟩ j) *
            det n (submat (fun i k => c * A i k) j))
        = sumFin (n + 1) (fun j => (c ^ (n + 1)) * (negPow j.val * A ⟨0, by omega⟩ j *
            det n (submat A j))) := by
          refine sumFin_congr (fun j => ?_)
          rw [this j, Int.mul_comm c (c ^ n), ← Int.pow_succ]
      _ = (c ^ (n + 1)) * sumFin (n + 1) (fun j => negPow j.val * A ⟨0, by omega⟩ j *
            det n (submat A j)) := sumFin_mul_left _ _

/-- Determinant of a (2*m + 1) x (2*m + 1) matrix whose even-row, odd-col entries vanish. -/
theorem det_even_odd_block (m : Nat) (M : Mat (2 * m + 1))
    (hz : ∀ (i : Fin (m + 1)) (j : Fin m), M ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ = 0) :
    det (2 * m + 1) M =
    det (m + 1) (fun i j => M ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩) *
    det m (fun i j => M ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩) := by
  let P : Mat (2 * m + 1) := fun i j =>
    M ⟨interleaveIdx (m + 1) i.val, interleaveIdx_lt (Nat.le_refl _) i.val i.isLt⟩
      ⟨interleaveIdx (m + 1) j.val, interleaveIdx_lt (Nat.le_refl _) j.val j.isLt⟩
  have hP : det (2 * m + 1) P = det (2 * m + 1) M := det_interleave (m + 1) (Nat.le_refl _) M
  rw [← hP]
  have heq : 2 * m + 1 = (m + 1) + m := by omega
  have hdet_cast : ∀ {n1 n2 : Nat} (h : n1 = n2) (A : Mat n1),
      det n1 A = det n2 (fun i j => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) := by
    intro n1 n2 h A; subst h; rfl
  have hcast : ∀ (N : Mat (2 * m + 1)),
      (∀ (i : Fin (m + 1)) (j : Fin m), N ⟨i.val, by omega⟩ ⟨(m + 1) + j.val, by omega⟩ = 0) →
      det (2 * m + 1) N =
      det (m + 1) (fun i j => N ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) *
      det m (fun i j => N ⟨(m + 1) + i.val, by omega⟩ ⟨(m + 1) + j.val, by omega⟩) := by
    intro N hN
    rw [hdet_cast heq N]
    exact det_block_lower (m + 1) m _ (fun i j => hN i j)
  have hbl := hcast P (fun i j => by
    dsimp [P]
    have hi : interleaveIdx (m + 1) i.val = 2 * i.val := by
      dsimp [interleaveIdx]; rw [ite_eq_left i.isLt]
    have hj : interleaveIdx (m + 1) ((m + 1) + j.val) = 2 * j.val + 1 := by
      dsimp [interleaveIdx]
      rw [ite_eq_right (by omega), ite_eq_left (by have := j.isLt; omega)]
      omega
    have h1 : (⟨interleaveIdx (m + 1) i.val, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * i.val, by omega⟩ :=
      Fin.ext hi
    have h2 : (⟨interleaveIdx (m + 1) ((m + 1) + j.val), by omega⟩ : Fin (2 * m + 1)) =
              ⟨2 * j.val + 1, by omega⟩ := Fin.ext hj
    rw [h1, h2]
    exact hz i j)
  rw [hbl]
  congr 1
  · apply det_congr; intro i j; dsimp [P]
    congr 1 <;> apply Fin.ext <;> (dsimp [interleaveIdx]; rw [ite_eq_left (by omega)])
  · apply det_congr; intro i j; dsimp [P]
    congr 1 <;> apply Fin.ext <;> (dsimp [interleaveIdx]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega)

-- ============================================================================
-- Section 2: Stern's Diatomic Sequence, Companion t, and Binary Splitting
-- ============================================================================

/-- Stern's diatomic sequence: s(0)=0, s(1)=1, s(2k)=s(k), s(2k+1)=s(k)+s(k+1). -/
def stern : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if (n + 2) % 2 = 0 then stern ((n + 2) / 2)
    else stern ((n + 2) / 2) + stern ((n + 2) / 2 + 1)
termination_by n => n
decreasing_by all_goals omega

theorem stern_zero : stern 0 = 0 := by unfold stern; rfl
theorem stern_one : stern 1 = 1 := by unfold stern; rfl

theorem stern_two_mul (k : Nat) : stern (2 * k) = stern k := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [show 2 * (k + 1) = (2 * k) + 2 by omega, stern]
    have h1 : (2 * k + 2) % 2 = 0 := by omega
    have h2 : (2 * k + 2) / 2 = k + 1 := by omega
    simp [h1, h2]

theorem stern_two_mul_add_one (k : Nat) : stern (2 * k + 1) = stern k + stern (k + 1) := by
  cases k with
  | zero => simp [stern_zero, stern_one]
  | succ k =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, stern]
    have h2 : (2 * k + 1 + 2) / 2 = k + 1 := by omega
    simp [h2]

/-- Exact binary-splitting identity for all a, m, and r <= 2^a. -/
theorem stern_split : ∀ (a m r : Nat), r ≤ 2 ^ a →
    stern (m * 2 ^ a + r) = stern (2 ^ a - r) * stern m + stern r * stern (m + 1)
  | 0, m, r, hr => by
    have : r = 0 ∨ r = 1 := by simp at hr; omega
    rcases this with rfl | rfl
    · simp [stern_zero, stern_one]
    · simp [stern_zero, stern_one]
  | a + 1, m, r, hr => by
    have hp : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ]; rw [Nat.mul_comm]
    by_cases he : r % 2 = 0
    · let r' := r / 2
      have hrr : r = 2 * r' := by omega
      have hr' : r' ≤ 2 ^ a := by omega
      have h1 : m * 2 ^ (a + 1) + r = 2 * (m * 2 ^ a + r') := by
        rw [hp, hrr, Nat.mul_add, Nat.mul_left_comm]
      have h2 : 2 ^ (a + 1) - r = 2 * (2 ^ a - r') := by
        rw [hp, hrr, ← Nat.mul_sub_left_distrib]
      rw [h1, h2, hrr, stern_two_mul, stern_two_mul, stern_two_mul]
      exact stern_split a m r' hr'
    · let r' := r / 2
      have hrr : r = 2 * r' + 1 := by omega
      have hr' : r' + 1 ≤ 2 ^ a := by omega
      have h1 : m * 2 ^ (a + 1) + r = 2 * (m * 2 ^ a + r') + 1 := by
        rw [hp, hrr, Nat.mul_add, Nat.mul_left_comm]; omega
      have h2 : 2 ^ (a + 1) - r = 2 * (2 ^ a - r' - 1) + 1 := by
        rw [hp, hrr]; omega
      have h3 : (2 ^ a - r' - 1) + 1 = 2 ^ a - r' := by omega
      have h4 : 2 ^ a - r' - 1 = 2 ^ a - (r' + 1) := by omega
      rw [h1, h2, hrr, stern_two_mul_add_one, stern_two_mul_add_one, stern_two_mul_add_one, h3, h4]
      have ih1 := stern_split a m r' (by omega)
      have ih2 := stern_split a m (r' + 1) hr'
      rw [show m * 2 ^ a + r' + 1 = m * 2 ^ a + (r' + 1) by omega, ih1, ih2]
      simp only [Nat.add_mul]
      omega

/-- Exact companion sequence t(k) = (s(k) + s(k+1) + s(k+2)) / 2. -/
def tSeq (k : Nat) : Nat := (stern k + stern (k + 1) + stern (k + 2)) / 2

theorem stern_sum3_even : ∀ (k : Nat), (stern k + stern (k + 1) + stern (k + 2)) % 2 = 0
  | 0 => by simp [stern_zero, stern_one, show stern 2 = 1 by rw [show (2 : Nat) = 2 * 1 by rfl, stern_two_mul, stern_one]]
  | k + 1 => by
    by_cases h : (k + 1) % 2 = 0
    · let q := (k + 1) / 2
      have hq : k + 1 = 2 * q := by omega
      rw [hq, stern_two_mul, stern_two_mul_add_one,
        show 2 * q + 2 = 2 * (q + 1) by omega, stern_two_mul]
      omega
    · let q := (k + 1) / 2
      have hq : k + 1 = 2 * q + 1 := by omega
      rw [hq, stern_two_mul_add_one,
        show 2 * q + 1 + 1 = 2 * (q + 1) by omega, stern_two_mul,
        show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by omega, stern_two_mul_add_one]
      have ih := stern_sum3_even q
      rw [show q + 1 + 1 = q + 2 by omega]
      omega
termination_by k => k
decreasing_by omega

theorem two_mul_tSeq (k : Nat) :
    2 * tSeq k = stern k + stern (k + 1) + stern (k + 2) := by
  dsimp [tSeq]
  have := stern_sum3_even k
  omega

/-- Exact mod-2 characterization of Stern's diatomic sequence. -/
theorem stern_mod2_eq_zero_iff : ∀ k : Nat, stern k % 2 = 0 ↔ k % 3 = 0
  | 0 => by simp [stern_zero]
  | 1 => by simp [stern_one]
  | n + 2 => by
    by_cases he : (n + 2) % 2 = 0
    · let q := (n + 2) / 2
      have hq : n + 2 = 2 * q := by omega
      rw [hq, stern_two_mul, stern_mod2_eq_zero_iff q]
      omega
    · let q := (n + 2) / 2
      have hq : n + 2 = 2 * q + 1 := by omega
      rw [hq, stern_two_mul_add_one]
      have h1 := stern_mod2_eq_zero_iff q
      have h2 := stern_mod2_eq_zero_iff (q + 1)
      have hqmod : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hqmod with hm | hm | hm
      · have hs1 : stern q % 2 = 0 := h1.mpr hm
        have hs2 : stern (q + 1) % 2 ≠ 0 := fun e => by have := h2.mp e; omega
        omega
      · have hs1 : stern q % 2 ≠ 0 := fun e => by have := h1.mp e; omega
        have hs2 : stern (q + 1) % 2 ≠ 0 := fun e => by have := h2.mp e; omega
        omega
      · have hs1 : stern q % 2 ≠ 0 := fun e => by have := h1.mp e; omega
        have hs2 : stern (q + 1) % 2 = 0 := h2.mpr (by omega)
        omega
termination_by k => k
decreasing_by all_goals omega

-- ============================================================================
-- Section 3: Exact Stern Hankel Doubling Factorization
-- ============================================================================

def sternMat (n ell : Nat) : Mat n :=
  fun i j => (stern (i.val + j.val + ell) : Int)

def tMat (r ell : Nat) : Mat r :=
  fun i j => (tSeq (i.val + j.val + ell) : Int)

def sternH (n ell : Nat) : Int := det n (sternMat n ell)
def sternT (r ell : Nat) : Int := det r (tMat r ell)

/-- Reduced matrix after subtracting adjacent even columns from every odd column. -/
def sternReduced (m ell : Nat) : Mat (2 * m + 1) :=
  fun i j =>
    if j.val % 2 = 0 then (stern (i.val + j.val + 2 * ell) : Int)
    else (stern (i.val + j.val + 2 * ell) : Int)
       - (stern (i.val + (j.val - 1) + 2 * ell) : Int)
       - (stern (i.val + (j.val + 1) + 2 * ell) : Int)

theorem det_sternReduced_eq (m ell : Nat) :
    det (2 * m + 1) (sternReduced m ell) = sternH (2 * m + 1) (2 * ell) := by
  have step : ∀ (k : Nat), k ≤ m →
      let M : Mat (2 * m + 1) := fun i j =>
        if j.val % 2 = 1 ∧ j.val < 2 * k then
          (stern (i.val + j.val + 2 * ell) : Int)
          - (stern (i.val + (j.val - 1) + 2 * ell) : Int)
          - (stern (i.val + (j.val + 1) + 2 * ell) : Int)
        else (stern (i.val + j.val + 2 * ell) : Int)
      det (2 * m + 1) M = sternH (2 * m + 1) (2 * ell) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact det_congr (fun i j => by simp [sternMat])
    | succ k ih =>
      intro hk
      let jOdd : Fin (2 * m + 1) := ⟨2 * k + 1, by omega⟩
      let jL : Fin (2 * m + 1) := ⟨2 * k, by omega⟩
      let jR : Fin (2 * m + 1) := ⟨2 * k + 2, by omega⟩
      let Mprev : Mat (2 * m + 1) := fun i j =>
        if j.val % 2 = 1 ∧ j.val < 2 * k then
          (stern (i.val + j.val + 2 * ell) : Int)
          - (stern (i.val + (j.val - 1) + 2 * ell) : Int)
          - (stern (i.val + (j.val + 1) + 2 * ell) : Int)
        else (stern (i.val + j.val + 2 * ell) : Int)
      have hneL : jOdd ≠ jL := fun e => by have := congrArg Fin.val e; dsimp [jOdd, jL] at this; omega
      have hneR : jOdd ≠ jR := fun e => by have := congrArg Fin.val e; dsimp [jOdd, jR] at this; omega
      let M1 := addCol Mprev jOdd jL (-1)
      let M2 := addCol M1 jOdd jR (-1)
      have hd1 : det (2 * m + 1) M1 = det (2 * m + 1) Mprev := det_addCol Mprev hneL (-1)
      have hd2 : det (2 * m + 1) M2 = det (2 * m + 1) M1 := det_addCol M1 hneR (-1)
      have hM2 : M2 = fun i j =>
          if j.val % 2 = 1 ∧ j.val < 2 * (k + 1) then
            (stern (i.val + j.val + 2 * ell) : Int)
            - (stern (i.val + (j.val - 1) + 2 * ell) : Int)
            - (stern (i.val + (j.val + 1) + 2 * ell) : Int)
          else (stern (i.val + j.val + 2 * ell) : Int) := by
        funext i j
        dsimp [M2, M1, addCol, setCol, Mprev]
        by_cases hj : j = jOdd
        · rw [hj]
          simp only [jOdd, jL, jR]
          have hc1 : ¬ ((2 * k + 1) % 2 = 1 ∧ 2 * k + 1 < 2 * k) := by omega
          have hc2 : (2 * k + 1) % 2 = 1 ∧ 2 * k + 1 < 2 * (k + 1) := by omega
          have hcL : ¬ ((2 * k) % 2 = 1 ∧ 2 * k < 2 * k) := by omega
          have hcR : ¬ ((2 * k + 2) % 2 = 1 ∧ 2 * k + 2 < 2 * k) := by omega
          rw [ite_eq_right hc1, ite_eq_left hc2, ite_eq_right hcL, ite_eq_right hcR]
          have hneRL' : (⟨2 * k + 2, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * k + 1, by omega⟩ :=
            fun e => by have := congrArg Fin.val e; dsimp at this; omega
          have hsum_k : 2 * k + 1 + 1 = 2 * k + 2 := by omega
          have hsub_k : 2 * k + 1 - 1 = 2 * k := by omega
          simp only [↓reduceIte, ite_eq_right hneRL', hsum_k, hsub_k,
            Int.sub_eq_add_neg, Int.neg_one_mul, Int.add_assoc]
        · have hjv : j.val ≠ 2 * k + 1 := fun e => hj (Fin.ext e)
          simp only [hj, ↓reduceIte]
          by_cases hcond : j.val % 2 = 1 ∧ j.val < 2 * k
          · have hcond' : j.val % 2 = 1 ∧ j.val < 2 * (k + 1) := ⟨hcond.1, by omega⟩
            rw [ite_eq_left hcond, ite_eq_left hcond']
          · have hcond' : ¬ (j.val % 2 = 1 ∧ j.val < 2 * (k + 1)) := by
              intro ⟨hp, hlt⟩; exact hcond ⟨hp, by omega⟩
            rw [ite_eq_right hcond, ite_eq_right hcond']
      dsimp only
      rw [← hM2, hd2, hd1]
      exact ih (by omega)
  have h := step m (Nat.le_refl m)
  rw [← h]
  refine det_congr (fun i j => ?_)
  dsimp [sternReduced]
  have hjlt := j.isLt
  by_cases hp : j.val % 2 = 0
  · rw [ite_eq_left hp, ite_eq_right (by omega)]
  · rw [ite_eq_right hp, ite_eq_left ⟨by omega, by omega⟩]

theorem sternReduced_even_odd (m ell : Nat) (i : Fin (m + 1)) (j : Fin m) :
    sternReduced m ell ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ = 0 := by
  dsimp [sternReduced]
  have hp : ¬ (2 * j.val + 1) % 2 = 0 := by omega
  rw [ite_eq_right hp]
  let k := i.val + j.val + ell
  have h1 : 2 * i.val + (2 * j.val + 1) + 2 * ell = 2 * k + 1 := by omega
  have h2 : 2 * i.val + (2 * j.val + 1 - 1) + 2 * ell = 2 * k := by omega
  have h3 : 2 * i.val + (2 * j.val + 1 + 1) + 2 * ell = 2 * (k + 1) := by omega
  have hs1 : stern (2 * i.val + (2 * j.val + 1) + 2 * ell) = stern k + stern (k + 1) := by
    rw [h1, stern_two_mul_add_one]
  have hs2 : stern (2 * i.val + 2 * j.val + 2 * ell) = stern k := by
    rw [show 2 * i.val + 2 * j.val + 2 * ell = 2 * k by omega, stern_two_mul]
  have hs3 : stern (2 * i.val + (2 * j.val + 1 + 1) + 2 * ell) = stern (k + 1) := by
    rw [h3, stern_two_mul]
  rw [hs1, hs2, hs3]
  omega

theorem sternReduced_even_even (m ell : Nat) (i j : Fin (m + 1)) :
    sternReduced m ell ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ =
    sternMat (m + 1) ell i j := by
  dsimp [sternReduced, sternMat]
  have hp : (2 * j.val) % 2 = 0 := by omega
  rw [ite_eq_left hp]
  have h1 : 2 * i.val + 2 * j.val + 2 * ell = 2 * (i.val + j.val + ell) := by omega
  rw [h1, stern_two_mul]

theorem sternReduced_odd_odd (m ell : Nat) (i j : Fin m) :
    sternReduced m ell ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩ =
    (-2) * tMat m ell i j := by
  dsimp [sternReduced, tMat]
  have hp : ¬ (2 * j.val + 1) % 2 = 0 := by omega
  rw [ite_eq_right hp]
  let k := i.val + j.val + ell
  have h1 : 2 * i.val + 1 + (2 * j.val + 1) + 2 * ell = 2 * (k + 1) := by omega
  have h2 : 2 * i.val + 1 + (2 * j.val + 1 - 1) + 2 * ell = 2 * k + 1 := by omega
  have h3 : 2 * i.val + 1 + (2 * j.val + 1 + 1) + 2 * ell = 2 * (k + 1) + 1 := by omega
  have hs1 : stern (2 * i.val + 1 + (2 * j.val + 1) + 2 * ell) = stern (k + 1) := by
    rw [h1, stern_two_mul]
  have hs2 : stern (2 * i.val + 1 + 2 * j.val + 2 * ell) = stern k + stern (k + 1) := by
    rw [show 2 * i.val + 1 + 2 * j.val + 2 * ell = 2 * k + 1 by omega, stern_two_mul_add_one]
  have hs3 : stern (2 * i.val + 1 + (2 * j.val + 1 + 1) + 2 * ell) = stern (k + 1) + stern (k + 2) := by
    rw [h3, stern_two_mul_add_one, show k + 1 + 1 = k + 2 by omega]
  rw [hs1, hs2, hs3]
  have ht : 2 * tSeq (i.val + j.val + ell) = stern k + stern (k + 1) + stern (k + 2) :=
    two_mul_tSeq k
  omega

/-- Exact Stern Hankel doubling factorization (indexed by m : Nat, order 2*m + 1). -/
theorem stern_hankel_doubling_succ (m ell : Nat) :
    sternH (2 * m + 1) (2 * ell) = (-2 : Int) ^ m * sternH (m + 1) ell * sternT m ell := by
  rw [← det_sternReduced_eq m ell, det_even_odd_block m _ (sternReduced_even_odd m ell)]
  have hTL : det (m + 1) (fun i j => sternReduced m ell ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩) =
             sternH (m + 1) ell :=
    det_congr (sternReduced_even_even m ell)
  have hBR : det m (fun i j => sternReduced m ell ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩) =
             (-2 : Int) ^ m * sternT m ell := by
    rw [show (fun i j => sternReduced m ell ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩) =
            (fun i j => (-2 : Int) * tMat m ell i j) from funext fun i => funext fun j =>
              sternReduced_odd_odd m ell i j]
    exact det_scaleAllCols (-2) (tMat m ell)
  rw [hTL, hBR]
  rw [← Int.mul_assoc, Int.mul_comm (sternH (m + 1) ell) ((-2 : Int) ^ m), Int.mul_assoc]

/-- Main Theorem 1: For ALL m >= 1 and ALL ell >= 0,
    H_{2*m - 1}(2 * ell) = (-2)^(m - 1) * H_m(ell) * T_{m - 1}(ell). -/
theorem stern_hankel_doubling {m : Nat} (hm : 1 ≤ m) (ell : Nat) :
    sternH (2 * m - 1) (2 * ell) =
    (-2 : Int) ^ (m - 1) * sternH m ell * sternT (m - 1) ell := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 k, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show k + 1 - 1 = k by omega]
  exact stern_hankel_doubling_succ k ell

-- ============================================================================
-- Section 4: Universal Zero-Scaling Theorem
-- ============================================================================

/-- If H_n(ell) admits an explicit nonzero Int column relation v (v j0 != 0),
    then H_{2^a * (n - 1) + 1}(2^a * ell) = 0 for ALL a >= 0. -/
theorem stern_hankel_zero_scale {n : Nat} (hn : 1 ≤ n) (ell a : Nat)
    (j0 : Fin n) (v : Fin n → Int) (hv : v j0 ≠ 0)
    (hr : ∀ i : Fin n, sumFin n (fun j => v j * (stern (i.val + j.val + ell) : Int)) = 0) :
    sternH (2 ^ a * (n - 1) + 1) (2 ^ a * ell) = 0 := by
  have hpow : 0 < 2 ^ a := Nat.pow_pos (by omega)
  have hdiv_bound : ∀ x : Nat, x < 2 ^ a * (n - 1) + 1 → x / 2 ^ a ≤ n - 1 := by
    intro x hx
    have hlt : x < n * 2 ^ a := by
      have h1 : n * 2 ^ a = (n - 1) * 2 ^ a + 2 ^ a := by
        conv => lhs; rw [show n = (n - 1) + 1 by omega]
        rw [Nat.add_mul, Nat.one_mul]
      rw [h1, Nat.mul_comm (n - 1) (2 ^ a)]; omega
    have hqlt : x / 2 ^ a < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (2 ^ a) n]; exact hlt)
    omega
  let N := 2 ^ a * (n - 1) + 1
  let w : Fin N → Int := fun k =>
    if k.val % 2 ^ a = 0 then v ⟨k.val / 2 ^ a, by
      have hdiv := hdiv_bound k.val k.isLt; omega⟩
    else 0
  let j0' : Fin N := ⟨j0.val * 2 ^ a, by
    have hj := j0.isLt
    have hmul : j0.val * 2 ^ a ≤ (n - 1) * 2 ^ a := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_comm (n - 1) (2 ^ a)] at hmul
    omega⟩
  have hw0 : w j0' ≠ 0 := by
    dsimp [w, j0']
    have hmod : (j0.val * 2 ^ a) % 2 ^ a = 0 := Nat.mul_mod_left j0.val (2 ^ a)
    have hdiv : (j0.val * 2 ^ a) / 2 ^ a = j0.val := Nat.mul_div_cancel j0.val hpow
    rw [ite_eq_left hmod]
    simpa [hdiv] using hv
  refine det_eq_zero_of_col_rel (sternMat N (2 ^ a * ell)) j0' w hw0 (fun i => ?_)
  -- Filter the sparse sum down to indices j = q * 2^a (q : Fin n)
  have hcollapse : ∀ (f : Nat → Int),
      sumFin N (fun k => if k.val % 2 ^ a = 0 then f (k.val / 2 ^ a) else 0) =
      sumFin n (fun q => f q.val) := by
    intro f
    have hloop : ∀ (t : Nat), t ≤ n →
        sumFin (if t = 0 then 0 else 2 ^ a * (t - 1) + 1)
          (fun k => if k.val % 2 ^ a = 0 then f (k.val / 2 ^ a) else 0) =
        sumFin t (fun q => f q.val) := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t iht =>
        intro ht
        cases t with
        | zero =>
          change (if (0 : Nat) % 2 ^ a = 0 then f (0 / 2 ^ a) else 0) + 0 = f 0 + 0
          simp [Nat.zero_mod, Nat.zero_div]
        | succ t' =>
          have heq1 : 2 ^ a * (t' + 1) + 1 = (2 ^ a * t' + 1) + 2 ^ a := by
            rw [Nat.mul_succ]; omega
          have hleft :
              sumFin (2 ^ a * (t' + 1) + 1)
                (fun k => if k.val % 2 ^ a = 0 then f (k.val / 2 ^ a) else 0) =
              sumFin (2 ^ a * t' + 1)
                (fun k => if k.val % 2 ^ a = 0 then f (k.val / 2 ^ a) else 0) +
              sumFin (2 ^ a)
                (fun r => if (2 ^ a * t' + 1 + r.val) % 2 ^ a = 0
                          then f ((2 ^ a * t' + 1 + r.val) / 2 ^ a) else 0) := by
            rw [← sumFin_cast heq1.symm]
            exact sumFin_eq_sumFin_append _
          have htail :
              sumFin (2 ^ a)
                (fun r => if (2 ^ a * t' + 1 + r.val) % 2 ^ a = 0
                          then f ((2 ^ a * t' + 1 + r.val) / 2 ^ a) else 0) =
              f (t' + 1) := by
            let rLast : Fin (2 ^ a) := ⟨2 ^ a - 1, by omega⟩
            rw [sumFin_single rLast _ (fun r hr => by
              have hne : r.val ≠ 2 ^ a - 1 := fun e => hr (Fin.ext e)
              have hlt : 1 + r.val < 2 ^ a := by have := r.isLt; omega
              have hmod : (2 ^ a * t' + (1 + r.val)) % 2 ^ a = 1 + r.val := by
                rw [Nat.add_comm (2 ^ a * t'), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
              have hnz : (2 ^ a * t' + 1 + r.val) % 2 ^ a ≠ 0 := by
                rw [show 2 ^ a * t' + 1 + r.val = 2 ^ a * t' + (1 + r.val) by omega, hmod]; omega
              rw [ite_eq_right hnz])]
            have hlast : 2 ^ a * t' + 1 + rLast.val = (t' + 1) * 2 ^ a := by
              dsimp [rLast]; rw [Nat.succ_mul, Nat.mul_comm (2 ^ a) t']; omega
            rw [hlast, ite_eq_left (Nat.mul_mod_left _ _), Nat.mul_div_cancel _ hpow]
          have hprev := iht (by omega)
          have hprev' : sumFin (2 ^ a * t' + 1)
              (fun k => if k.val % 2 ^ a = 0 then f (k.val / 2 ^ a) else 0) =
              sumFin (t' + 1) (fun q => f q.val) := by
            simpa [show t' + 1 ≠ 0 by omega] using hprev
          rw [ite_eq_right (show t' + 1 + 1 ≠ 0 by omega)]
          change sumFin (2 ^ a * (t' + 1) + 1)
            (fun k => if k.val % 2 ^ a = 0 then f (k.val / 2 ^ a) else 0) =
            sumFin (t' + 1 + 1) (fun q => f q.val)
          rw [hleft, htail, hprev', sumFin_peel_last (t' + 1) (fun q => f q.val)]
    have h := hloop n (Nat.le_refl n)
    rwa [ite_eq_right (show n ≠ 0 by omega)] at h
  have hsum_eq : sumFin N (fun k => w k * sternMat N (2 ^ a * ell) i k) =
      sumFin n (fun j => v j * (stern (i.val + j.val * 2 ^ a + 2 ^ a * ell) : Int)) := by
    calc sumFin N (fun k => w k * sternMat N (2 ^ a * ell) i k)
        = sumFin N (fun k => if k.val % 2 ^ a = 0
            then v ⟨k.val / 2 ^ a, by
              have hk := k.isLt
              have hdiv := hdiv_bound k.val k.isLt; omega⟩ * (stern (i.val + (k.val / 2 ^ a) * 2 ^ a + 2 ^ a * ell) : Int)
            else 0) := by
          refine sumFin_congr (fun k => ?_)
          dsimp [w, sternMat]
          by_cases hm : k.val % 2 ^ a = 0
          · rw [ite_eq_left hm, ite_eq_left hm]
            have hmul : (k.val / 2 ^ a) * 2 ^ a = k.val := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)
            rw [hmul]
          · rw [ite_eq_right hm, ite_eq_right hm, Int.zero_mul]
      _ = sumFin n (fun j => v j * (stern (i.val + j.val * 2 ^ a + 2 ^ a * ell) : Int)) := by
          let g : Nat → Int := fun idx =>
            if h : idx < n then v ⟨idx, h⟩ * (stern (i.val + idx * 2 ^ a + 2 ^ a * ell) : Int) else 0
          have h1 := hcollapse g
          have hL : sumFin N (fun k => if k.val % 2 ^ a = 0
              then v ⟨k.val / 2 ^ a, by
                have hk := k.isLt
                have hdiv := hdiv_bound k.val k.isLt; omega⟩ * (stern (i.val + (k.val / 2 ^ a) * 2 ^ a + 2 ^ a * ell) : Int)
              else 0) = sumFin N (fun k => if k.val % 2 ^ a = 0 then g (k.val / 2 ^ a) else 0) := by
            refine sumFin_congr (fun k => ?_)
            by_cases hm : k.val % 2 ^ a = 0
            · have hlt : k.val / 2 ^ a < n := by
                have hdiv := hdiv_bound k.val k.isLt; omega
              simp [hm, g, hlt]
            · simp [hm]
          have hR : sumFin n (fun q => g q.val) = sumFin n (fun j => v j * (stern (i.val + j.val * 2 ^ a + 2 ^ a * ell) : Int)) :=
            sumFin_congr (fun j => by dsimp [g]; simp [j.isLt])
          rw [hL, h1, hR]
  rw [hsum_eq]
  let q := i.val / 2 ^ a
  let r := i.val % 2 ^ a
  have hi_eq : i.val = q * 2 ^ a + r := by
    have := Nat.div_add_mod i.val (2 ^ a)
    rw [Nat.mul_comm (2 ^ a) q] at this
    omega
  have hr_le : r ≤ 2 ^ a := Nat.le_of_lt (Nat.mod_lt i.val hpow)
  have hq_le : q ≤ n - 1 := hdiv_bound i.val i.isLt
  have hsplit_term : ∀ j : Fin n,
      v j * (stern (i.val + j.val * 2 ^ a + 2 ^ a * ell) : Int) =
      (stern (2 ^ a - r) : Int) * (v j * (stern (q + j.val + ell) : Int)) +
      (stern r : Int) * (v j * (stern (q + 1 + j.val + ell) : Int)) := by
    intro j
    have harg : i.val + j.val * 2 ^ a + 2 ^ a * ell = (q + j.val + ell) * 2 ^ a + r := by
      rw [hi_eq, Nat.add_mul, Nat.add_mul, Nat.mul_comm (2 ^ a) ell]; omega
    rw [harg, stern_split a (q + j.val + ell) r hr_le]
    have harg1 : q + j.val + ell + 1 = q + 1 + j.val + ell := by omega
    rw [harg1]
    simp only [Int.natCast_add, Int.natCast_mul]
    rw [Int.mul_add, ← Int.mul_assoc (v j), Int.mul_comm (v j) (stern (2 ^ a - r) : Int),
        Int.mul_assoc (stern (2 ^ a - r) : Int), Int.mul_left_comm (v j) (stern r : Int)]
  rw [sumFin_congr hsplit_term, sumFin_add, sumFin_mul_left, sumFin_mul_left]
  have hzero1 : sumFin n (fun j => v j * (stern (q + j.val + ell) : Int)) = 0 :=
    hr ⟨q, by omega⟩
  rw [hzero1, Int.mul_zero, Int.zero_add]
  by_cases hq_lt : q + 1 < n
  · have hzero2 : sumFin n (fun j => v j * (stern (q + 1 + j.val + ell) : Int)) = 0 :=
      hr ⟨q + 1, hq_lt⟩
    rw [hzero2, Int.mul_zero]
  · have hq_top : q = n - 1 := by omega
    have hr0 : r = 0 := by
      have hi_lt := i.isLt
      rw [hq_top] at hi_eq
      rw [Nat.mul_comm (n - 1) (2 ^ a)] at hi_eq
      omega
    rw [hr0, stern_zero]
    simp

-- ============================================================================
-- Section 5: Four Infinite Vanishing Families (incl. Han Conjecture 5.2 "if")
-- ============================================================================

def vConj52 : Fin 4 → Int
  | ⟨0, _⟩ => -2
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1

/-- Base case (ell=1, n=4) of Han's Conjecture 5.1 and 5.2. -/
private theorem stern_eval_0 : stern 0 = 0 := stern_zero
private theorem stern_eval_1 : stern 1 = 1 := stern_one
private theorem stern_eval_2 : stern 2 = 1 := by rw [show (2 : Nat) = 2 * 1 by rfl, stern_two_mul, stern_eval_1]
private theorem stern_eval_3 : stern 3 = 2 := by rw [show (3 : Nat) = 2 * 1 + 1 by rfl, stern_two_mul_add_one, stern_eval_1, stern_eval_2]
private theorem stern_eval_4 : stern 4 = 1 := by rw [show (4 : Nat) = 2 * 2 by rfl, stern_two_mul, stern_eval_2]
private theorem stern_eval_5 : stern 5 = 3 := by rw [show (5 : Nat) = 2 * 2 + 1 by rfl, stern_two_mul_add_one, stern_eval_2, stern_eval_3]
private theorem stern_eval_6 : stern 6 = 2 := by rw [show (6 : Nat) = 2 * 3 by rfl, stern_two_mul, stern_eval_3]
private theorem stern_eval_7 : stern 7 = 3 := by rw [show (7 : Nat) = 2 * 3 + 1 by rfl, stern_two_mul_add_one, stern_eval_3, stern_eval_4]
private theorem stern_eval_8 : stern 8 = 1 := by rw [show (8 : Nat) = 2 * 4 by rfl, stern_two_mul, stern_eval_4]
private theorem stern_eval_9 : stern 9 = 4 := by rw [show (9 : Nat) = 2 * 4 + 1 by rfl, stern_two_mul_add_one, stern_eval_4, stern_eval_5]
private theorem stern_eval_10 : stern 10 = 3 := by rw [show (10 : Nat) = 2 * 5 by rfl, stern_two_mul, stern_eval_5]
private theorem stern_eval_11 : stern 11 = 5 := by rw [show (11 : Nat) = 2 * 5 + 1 by rfl, stern_two_mul_add_one, stern_eval_5, stern_eval_6]
private theorem stern_eval_12 : stern 12 = 2 := by rw [show (12 : Nat) = 2 * 6 by rfl, stern_two_mul, stern_eval_6]
private theorem stern_eval_13 : stern 13 = 5 := by rw [show (13 : Nat) = 2 * 6 + 1 by rfl, stern_two_mul_add_one, stern_eval_6, stern_eval_7]
private theorem stern_eval_14 : stern 14 = 3 := by rw [show (14 : Nat) = 2 * 7 by rfl, stern_two_mul, stern_eval_7]
private theorem stern_eval_15 : stern 15 = 4 := by rw [show (15 : Nat) = 2 * 7 + 1 by rfl, stern_two_mul_add_one, stern_eval_7, stern_eval_8]
private theorem stern_eval_16 : stern 16 = 1 := by rw [show (16 : Nat) = 2 * 8 by rfl, stern_two_mul, stern_eval_8]
private theorem stern_eval_17 : stern 17 = 5 := by rw [show (17 : Nat) = 2 * 8 + 1 by rfl, stern_two_mul_add_one, stern_eval_8, stern_eval_9]
private theorem stern_eval_18 : stern 18 = 4 := by rw [show (18 : Nat) = 2 * 9 by rfl, stern_two_mul, stern_eval_9]
private theorem stern_eval_19 : stern 19 = 7 := by rw [show (19 : Nat) = 2 * 9 + 1 by rfl, stern_two_mul_add_one, stern_eval_9, stern_eval_10]
private theorem stern_eval_20 : stern 20 = 3 := by rw [show (20 : Nat) = 2 * 10 by rfl, stern_two_mul, stern_eval_10]
private theorem stern_eval_21 : stern 21 = 8 := by rw [show (21 : Nat) = 2 * 10 + 1 by rfl, stern_two_mul_add_one, stern_eval_10, stern_eval_11]
private theorem stern_eval_22 : stern 22 = 5 := by rw [show (22 : Nat) = 2 * 11 by rfl, stern_two_mul, stern_eval_11]
private theorem stern_eval_23 : stern 23 = 7 := by rw [show (23 : Nat) = 2 * 11 + 1 by rfl, stern_two_mul_add_one, stern_eval_11, stern_eval_12]
private theorem stern_eval_24 : stern 24 = 2 := by rw [show (24 : Nat) = 2 * 12 by rfl, stern_two_mul, stern_eval_12]
private theorem stern_eval_25 : stern 25 = 7 := by rw [show (25 : Nat) = 2 * 12 + 1 by rfl, stern_two_mul_add_one, stern_eval_12, stern_eval_13]
private theorem stern_eval_26 : stern 26 = 5 := by rw [show (26 : Nat) = 2 * 13 by rfl, stern_two_mul, stern_eval_13]
private theorem stern_eval_27 : stern 27 = 8 := by rw [show (27 : Nat) = 2 * 13 + 1 by rfl, stern_two_mul_add_one, stern_eval_13, stern_eval_14]
private theorem stern_eval_28 : stern 28 = 3 := by rw [show (28 : Nat) = 2 * 14 by rfl, stern_two_mul, stern_eval_14]
private theorem stern_eval_29 : stern 29 = 7 := by rw [show (29 : Nat) = 2 * 14 + 1 by rfl, stern_two_mul_add_one, stern_eval_14, stern_eval_15]
private theorem stern_eval_30 : stern 30 = 4 := by rw [show (30 : Nat) = 2 * 15 by rfl, stern_two_mul, stern_eval_15]
private theorem tSeq_eval_6 : tSeq 6 = 3 := by dsimp [tSeq]; rw [stern_eval_6, stern_eval_7, stern_eval_8]
private theorem tSeq_eval_7 : tSeq 7 = 4 := by dsimp [tSeq]; rw [stern_eval_7, stern_eval_8, stern_eval_9]
private theorem tSeq_eval_8 : tSeq 8 = 4 := by dsimp [tSeq]; rw [stern_eval_8, stern_eval_9, stern_eval_10]
private theorem tSeq_eval_9 : tSeq 9 = 6 := by dsimp [tSeq]; rw [stern_eval_9, stern_eval_10, stern_eval_11]
private theorem tSeq_eval_10 : tSeq 10 = 5 := by dsimp [tSeq]; rw [stern_eval_10, stern_eval_11, stern_eval_12]
private theorem tSeq_eval_11 : tSeq 11 = 6 := by dsimp [tSeq]; rw [stern_eval_11, stern_eval_12, stern_eval_13]
private theorem tSeq_eval_12 : tSeq 12 = 5 := by dsimp [tSeq]; rw [stern_eval_12, stern_eval_13, stern_eval_14]
private theorem tSeq_eval_13 : tSeq 13 = 6 := by dsimp [tSeq]; rw [stern_eval_13, stern_eval_14, stern_eval_15]


private theorem sumFin_4 (f : Fin 4 → Int) :
    sumFin 4 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  dsimp [sumFin, Fin.succ]; omega

private theorem sumFin_7 (f : Fin 7 → Int) :
    sumFin 7 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
                 f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ := by
  dsimp [sumFin, Fin.succ]; omega

private theorem sumFin_12 (f : Fin 12 → Int) :
    sumFin 12 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
                  f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ +
                  f ⟨8, by omega⟩ + f ⟨9, by omega⟩ + f ⟨10, by omega⟩ + f ⟨11, by omega⟩ := by
  dsimp [sumFin, Fin.succ]; omega

theorem vConj52_rel (i : Fin 4) :
    sumFin 4 (fun j => vConj52 j * (stern (i.val + j.val + 1) : Int)) = 0 := by
  rw [sumFin_4]
  rcases i with ⟨iv, hiv⟩
  match iv, hiv with
  | 0, _ => dsimp only [vConj52]; rw [stern_eval_1, stern_eval_2, stern_eval_3, stern_eval_4]; omega
  | 1, _ => dsimp only [vConj52]; rw [stern_eval_2, stern_eval_3, stern_eval_4, stern_eval_5]; omega
  | 2, _ => dsimp only [vConj52]; rw [stern_eval_3, stern_eval_4, stern_eval_5, stern_eval_6]; omega
  | 3, _ => dsimp only [vConj52]; rw [stern_eval_4, stern_eval_5, stern_eval_6, stern_eval_7]; omega

/-- Main Theorem 4: The "if" direction of Guo-Niu Han's Conjecture 5.2
    (arXiv:2612.26228v3) for ALL a >= 0: H_{3 * 2^a + 1}(2^a) = 0. -/
theorem conj52_if_direction (a : Nat) :
    sternH (3 * 2 ^ a + 1) (2 ^ a) = 0 := by
  have h := stern_hankel_zero_scale (n := 4) (by omega) 1 a ⟨3, by omega⟩ vConj52
    (by decide) vConj52_rel
  simpa [Nat.mul_comm (2 ^ a) 3] using h

/-- Base case n = 4 of Han's Conjecture 5.1: H_4(1) = 0. -/
theorem conj51_base_n4 : sternH 4 1 = 0 := by
  simpa using conj52_if_direction 0

def vFam7 : Fin 12 → Int
  | ⟨0, _⟩ => -8
  | ⟨1, _⟩ => 9
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => -5
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => -3
  | ⟨7, _⟩ => 3
  | ⟨8, _⟩ => 4
  | ⟨9, _⟩ => -7
  | ⟨10, _⟩ => 3
  | ⟨11, _⟩ => 1

theorem vFam7_rel (i : Fin 12) :
    sumFin 12 (fun j => vFam7 j * (stern (i.val + j.val + 7) : Int)) = 0 := by
  rw [sumFin_12]
  rcases i with ⟨iv, hiv⟩
  match iv, hiv with
  | 0, _ => dsimp only [vFam7]; rw [stern_eval_7, stern_eval_8, stern_eval_9, stern_eval_10, stern_eval_11, stern_eval_12, stern_eval_13, stern_eval_14, stern_eval_15, stern_eval_16, stern_eval_17, stern_eval_18]; omega
  | 1, _ => dsimp only [vFam7]; rw [stern_eval_8, stern_eval_9, stern_eval_10, stern_eval_11, stern_eval_12, stern_eval_13, stern_eval_14, stern_eval_15, stern_eval_16, stern_eval_17, stern_eval_18, stern_eval_19]; omega
  | 2, _ => dsimp only [vFam7]; rw [stern_eval_9, stern_eval_10, stern_eval_11, stern_eval_12, stern_eval_13, stern_eval_14, stern_eval_15, stern_eval_16, stern_eval_17, stern_eval_18, stern_eval_19, stern_eval_20]; omega
  | 3, _ => dsimp only [vFam7]; rw [stern_eval_10, stern_eval_11, stern_eval_12, stern_eval_13, stern_eval_14, stern_eval_15, stern_eval_16, stern_eval_17, stern_eval_18, stern_eval_19, stern_eval_20, stern_eval_21]; omega
  | 4, _ => dsimp only [vFam7]; rw [stern_eval_11, stern_eval_12, stern_eval_13, stern_eval_14, stern_eval_15, stern_eval_16, stern_eval_17, stern_eval_18, stern_eval_19, stern_eval_20, stern_eval_21, stern_eval_22]; omega
  | 5, _ => dsimp only [vFam7]; rw [stern_eval_12, stern_eval_13, stern_eval_14, stern_eval_15, stern_eval_16, stern_eval_17, stern_eval_18, stern_eval_19, stern_eval_20, stern_eval_21, stern_eval_22, stern_eval_23]; omega
  | 6, _ => dsimp only [vFam7]; rw [stern_eval_13, stern_eval_14, stern_eval_15, stern_eval_16, stern_eval_17, stern_eval_18, stern_eval_19, stern_eval_20, stern_eval_21, stern_eval_22, stern_eval_23, stern_eval_24]; omega
  | 7, _ => dsimp only [vFam7]; rw [stern_eval_14, stern_eval_15, stern_eval_16, stern_eval_17, stern_eval_18, stern_eval_19, stern_eval_20, stern_eval_21, stern_eval_22, stern_eval_23, stern_eval_24, stern_eval_25]; omega
  | 8, _ => dsimp only [vFam7]; rw [stern_eval_15, stern_eval_16, stern_eval_17, stern_eval_18, stern_eval_19, stern_eval_20, stern_eval_21, stern_eval_22, stern_eval_23, stern_eval_24, stern_eval_25, stern_eval_26]; omega
  | 9, _ => dsimp only [vFam7]; rw [stern_eval_16, stern_eval_17, stern_eval_18, stern_eval_19, stern_eval_20, stern_eval_21, stern_eval_22, stern_eval_23, stern_eval_24, stern_eval_25, stern_eval_26, stern_eval_27]; omega
  | 10, _ => dsimp only [vFam7]; rw [stern_eval_17, stern_eval_18, stern_eval_19, stern_eval_20, stern_eval_21, stern_eval_22, stern_eval_23, stern_eval_24, stern_eval_25, stern_eval_26, stern_eval_27, stern_eval_28]; omega
  | 11, _ => dsimp only [vFam7]; rw [stern_eval_18, stern_eval_19, stern_eval_20, stern_eval_21, stern_eval_22, stern_eval_23, stern_eval_24, stern_eval_25, stern_eval_26, stern_eval_27, stern_eval_28, stern_eval_29]; omega

/-- Infinite vanishing family at shift 7 * 2^a: H_{11 * 2^a + 1}(7 * 2^a) = 0. -/
theorem stern_zero_family_7 (a : Nat) :
    sternH (11 * 2 ^ a + 1) (7 * 2 ^ a) = 0 := by
  have h := stern_hankel_zero_scale (n := 12) (by omega) 7 a ⟨11, by omega⟩ vFam7
    (by decide) vFam7_rel
  rw [Nat.mul_comm (2 ^ a) 11, Nat.mul_comm (2 ^ a) 7] at h
  exact h

def vFam12 : Fin 7 → Int
  | ⟨0, _⟩ => -4
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => -3
  | ⟨3, _⟩ => -1
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => -2
  | ⟨6, _⟩ => 2

theorem vFam12_rel (i : Fin 7) :
    sumFin 7 (fun j => vFam12 j * (stern (i.val + j.val + 12) : Int)) = 0 := by
  rw [sumFin_7]
  rcases i with ⟨iv, hiv⟩
  match iv, hiv with
  | 0, _ => dsimp only [vFam12]; rw [stern_eval_12, stern_eval_13, stern_eval_14, stern_eval_15, stern_eval_16, stern_eval_17, stern_eval_18]; omega
  | 1, _ => dsimp only [vFam12]; rw [stern_eval_13, stern_eval_14, stern_eval_15, stern_eval_16, stern_eval_17, stern_eval_18, stern_eval_19]; omega
  | 2, _ => dsimp only [vFam12]; rw [stern_eval_14, stern_eval_15, stern_eval_16, stern_eval_17, stern_eval_18, stern_eval_19, stern_eval_20]; omega
  | 3, _ => dsimp only [vFam12]; rw [stern_eval_15, stern_eval_16, stern_eval_17, stern_eval_18, stern_eval_19, stern_eval_20, stern_eval_21]; omega
  | 4, _ => dsimp only [vFam12]; rw [stern_eval_16, stern_eval_17, stern_eval_18, stern_eval_19, stern_eval_20, stern_eval_21, stern_eval_22]; omega
  | 5, _ => dsimp only [vFam12]; rw [stern_eval_17, stern_eval_18, stern_eval_19, stern_eval_20, stern_eval_21, stern_eval_22, stern_eval_23]; omega
  | 6, _ => dsimp only [vFam12]; rw [stern_eval_18, stern_eval_19, stern_eval_20, stern_eval_21, stern_eval_22, stern_eval_23, stern_eval_24]; omega

/-- Infinite vanishing family at shift 12 * 2^a: H_{6 * 2^a + 1}(12 * 2^a) = 0. -/
theorem stern_zero_family_12 (a : Nat) :
    sternH (6 * 2 ^ a + 1) (12 * 2 ^ a) = 0 := by
  have h := stern_hankel_zero_scale (n := 7) (by omega) 12 a ⟨6, by omega⟩ vFam12
    (by decide) vFam12_rel
  rw [Nat.mul_comm (2 ^ a) 6, Nat.mul_comm (2 ^ a) 12] at h
  exact h

/-- Direct companion vanishing explaining (ell=12, n=7) via stern_hankel_doubling. -/
theorem T3_6_eq_zero : sternT 3 6 = 0 := by
  simp [sternT, det, submat, sumFin, negPow, skipIdx, tMat, tSeq_eval_6, tSeq_eval_7, tSeq_eval_8, tSeq_eval_9, tSeq_eval_10]

theorem H7_12_via_doubling : sternH 7 12 = 0 := by
  have h := stern_hankel_doubling (m := 4) (by omega) 6
  rw [T3_6_eq_zero, Int.mul_zero] at h
  simpa using h

def vFam18 : Fin 7 → Int
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => -1
  | ⟨6, _⟩ => 1

theorem vFam18_rel (i : Fin 7) :
    sumFin 7 (fun j => vFam18 j * (stern (i.val + j.val + 18) : Int)) = 0 := by
  rw [sumFin_7]
  rcases i with ⟨iv, hiv⟩
  match iv, hiv with
  | 0, _ => dsimp only [vFam18]; rw [stern_eval_18, stern_eval_19, stern_eval_20, stern_eval_22, stern_eval_23, stern_eval_24]; omega
  | 1, _ => dsimp only [vFam18]; rw [stern_eval_19, stern_eval_20, stern_eval_21, stern_eval_23, stern_eval_24, stern_eval_25]; omega
  | 2, _ => dsimp only [vFam18]; rw [stern_eval_20, stern_eval_21, stern_eval_22, stern_eval_24, stern_eval_25, stern_eval_26]; omega
  | 3, _ => dsimp only [vFam18]; rw [stern_eval_21, stern_eval_22, stern_eval_23, stern_eval_25, stern_eval_26, stern_eval_27]; omega
  | 4, _ => dsimp only [vFam18]; rw [stern_eval_22, stern_eval_23, stern_eval_24, stern_eval_26, stern_eval_27, stern_eval_28]; omega
  | 5, _ => dsimp only [vFam18]; rw [stern_eval_23, stern_eval_24, stern_eval_25, stern_eval_27, stern_eval_28, stern_eval_29]; omega
  | 6, _ => dsimp only [vFam18]; rw [stern_eval_24, stern_eval_25, stern_eval_26, stern_eval_28, stern_eval_29, stern_eval_30]; omega

/-- Infinite vanishing family at shift 18 * 2^a: H_{6 * 2^a + 1}(18 * 2^a) = 0. -/
theorem stern_zero_family_18 (a : Nat) :
    sternH (6 * 2 ^ a + 1) (18 * 2 ^ a) = 0 := by
  have h := stern_hankel_zero_scale (n := 7) (by omega) 18 a ⟨6, by omega⟩ vFam18
    (by decide) vFam18_rel
  rw [Nat.mul_comm (2 ^ a) 6, Nat.mul_comm (2 ^ a) 18] at h
  exact h

/-- Direct companion vanishing explaining (ell=18, n=7) via stern_hankel_doubling. -/
theorem T3_9_eq_zero : sternT 3 9 = 0 := by
  simp [sternT, det, submat, sumFin, negPow, skipIdx, tMat, tSeq_eval_9, tSeq_eval_10, tSeq_eval_11, tSeq_eval_12, tSeq_eval_13]

theorem H7_18_via_doubling : sternH 7 18 = 0 := by
  have h := stern_hankel_doubling (m := 4) (by omega) 9
  rw [T3_9_eq_zero, Int.mul_zero] at h
  simpa using h

end SternHankelDoubling
