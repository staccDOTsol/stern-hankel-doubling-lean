> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# Exact Doubling Factorization and Infinite Vanishing Families for Shifted Stern Hankel Determinants

**Lean 4.37.1 machine-checked proof** (zero imports, zero Mathlib, zero Std, zero `set_option`, zero `sorry`, zero `native_decide`, zero errors, zero warnings, standard axioms only) establishing an exact doubling factorization, binary-splitting identity, universal zero-scaling theorem, the "if" direction of Guo-Niu Han's Conjecture 5.2 (and base case `n = 4` of Conjecture 5.1) from `arXiv:2612.26228v3` (Dec 2026), three additional infinite shifted vanishing families, and the exact mod-2 characterization of Stern's diatomic sequence.

Define Stern's diatomic sequence `s : Nat -> Nat` by `s 0 = 0`, `s 1 = 1`, `s (2 * k) = s k`, `s (2 * k + 1) = s k + s (k + 1)`, and define the companion sequence `t (k) = (s k + s (k + 1) + s (k + 2)) / 2` (exact integer for every `k : Nat`). Write:

```
H_n(ell) = det (s (i + j + ell))_{0 <= i, j < n}
T_r(ell) = det (t (i + j + ell))_{0 <= i, j < r}
```

over `Int` using a self-contained pure-Init Laplace determinant.

## Main Machine-Checked Theorems

All proofs reside inside `SternHankelDoubling.lean` (`1,936` lines, `96,406` bytes, `127` theorems / `85` public):

| Theorem | Statement |
| --- | --- |
| `stern_hankel_doubling` | For ALL `m >= 1` and ALL `ell >= 0`, `H_{2*m - 1}(2 * ell) = (-2)^(m - 1) * H_m(ell) * T_{m - 1}(ell)`. |
| `stern_hankel_doubling_succ` | Equivalent `Nat`-indexed form: `H_{2*m + 1}(2 * ell) = (-2)^m * H_{m + 1}(ell) * T_m(ell)`. |
| `stern_split` | Exact binary-splitting identity: for ALL `a, m, r` with `r <= 2^a`, `s (m * 2^a + r) = s (2^a - r) * s m + s r * s (m + 1)`. |
| `stern_hankel_zero_scale` | Universal zero-scaling theorem: if `H_n(ell)` admits an explicit nonzero `Int` column relation `v` (`v j0 != 0`), then `H_{2^a * (n - 1) + 1}(2^a * ell) = 0` for ALL `a >= 0`. |
| `conj52_if_direction` | "If" direction of Han's Conjecture 5.2 (`arXiv:2612.26228v3`): `H_{3 * 2^a + 1}(2^a) = 0` for ALL `a >= 0`. |
| `conj51_base_n4` | Base case `n = 4` of Han's Conjecture 5.1: `H_4(1) = 0`. |
| `stern_zero_family_7` | `H_{11 * 2^a + 1}(7 * 2^a) = 0` for ALL `a >= 0` (from `(ell, n) = (7, 12)`). |
| `stern_zero_family_12` | `H_{6 * 2^a + 1}(12 * 2^a) = 0` for ALL `a >= 0` (from `(ell, n) = (12, 7)`). |
| `stern_zero_family_18` | `H_{6 * 2^a + 1}(18 * 2^a) = 0` for ALL `a >= 0` (from `(ell, n) = (18, 7)`). |
| `T3_6_eq_zero` / `H7_12_via_doubling` | `T_3(6) = 0`, giving an independent proof of `H_7(12) = 0` via `stern_hankel_doubling`. |
| `T3_9_eq_zero` / `H7_18_via_doubling` | `T_3(9) = 0`, giving an independent proof of `H_7(18) = 0` via `stern_hankel_doubling`. |
| `stern_mod2_eq_zero_iff` | Exact mod-2 characterization: `s k % 2 = 0 <-> k % 3 = 0` for ALL `k >= 0`. |

## Proof Overview

1. **Pure-Init Laplace determinants (Sections 0 and 1):** `sumFin`, `negPow`, `skipIdx`, multilinearity in columns (`det_setCol_add`, `det_setCol_mul`, `det_scaleCol`, `det_addCol`), adjacent column/row swaps (`det_swapColAdj`, `det_swapRow01` via double Laplace expansion, `det_swapRowAdj`), kernel-relation vanishing (`det_eq_zero_of_col_rel`), simultaneous row/column interleaving (`det_moveLeft`, `det_interleave`), block lower-triangular factorization (`det_block_lower`), and `det_even_odd_block`.
2. **Stern sequence and binary splitting (Section 2):** well-founded definition of `stern`, parity recurrences `stern_two_mul` and `stern_two_mul_add_one`, binary-splitting theorem `stern_split`, integrality of `tSeq` (`stern_sum3_even`, `two_mul_tSeq`), and mod-2 characterization `stern_mod2_eq_zero_iff`.
3. **Doubling factorization (Section 3):** subtracting adjacent even columns `2*j'` and `2*j' + 2` from every odd column `2*j' + 1` leaves even columns untouched, zeroes all `(even row, odd col)` entries, and transforms `(odd row, odd col)` entries to `-2 * t(i' + j' + ell)`. Applying `det_even_odd_block` and `det_scaleAllCols` yields `stern_hankel_doubling`.
4. **Universal zero-scaling and infinite families (Sections 4 and 5):** lifting a nonzero column relation `v` on `H_n(ell)` along sparse indices `k = j * 2^a` via `stern_split` proves `stern_hankel_zero_scale`, and four explicit verified integer witnesses yield `conj52_if_direction` (`[-2, -1, 1, 1]`), `stern_zero_family_7`, `stern_zero_family_12`, and `stern_zero_family_18`.

## Verification

Tested with Lean `4.37.1`:

```sh
lean -DautoImplicit=false SternHankelDoubling.lean
shasum -a 256 -c SHA256SUMS.txt
```

Axiom check (`#print axioms` on `21` checked theorems, including all headline theorems): all `21/21` depend strictly on `[propext, Classical.choice, Quot.sound]`.

No `sorry`, `admit`, `native_decide`, `bv_decide`, `set_option`, custom `axiom`, or external imports are used.

Honest scope note: this repository proves the "if" direction (`H_{3 * 2^a + 1}(2^a) = 0`) of Han's Conjecture 5.2 and the base case `H_4(1) = 0` of Conjecture 5.1; the "only if" non-vanishing directions remain open.

## Files

- `SternHankelDoubling.lean`: standalone Lean `4.37.1` proof (`SHA-256: 860b9f8f70ba89fee850f29eb4fc1a584708293fcbf4a6513998a5c2d2fa5108`).
- `README.md`: result summary and verification instructions.
- `CHANGELOG.md`: commit history and verification log.
- `LICENSE`: MIT license.
- `.github/FUNDING.yml`: GitHub Sponsors configuration.
- `SHA256SUMS.txt`: SHA-256 checksums for all tracked files.

## Author and License

Jarett Dunn (@staccoverflow). Released under the MIT License.
