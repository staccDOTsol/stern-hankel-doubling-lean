# Changelog

## 2026-12-30T02:09:09Z - Initial release (exact Stern Hankel doubling factorization and vanishing families)

- Summary: Published standalone zero-import Lean `4.37.1` proof establishing `H_{2*m - 1}(2 * ell) = (-2)^(m - 1) * H_m(ell) * T_{m - 1}(ell)` for all `m >= 1, ell >= 0`, binary-splitting identity `stern_split`, universal zero-scaling `stern_hankel_zero_scale`, the "if" direction of Guo-Niu Han's Conjecture 5.2 (`arXiv:2612.26228v3`) `H_{3 * 2^a + 1}(2^a) = 0` for all `a >= 0`, base case `H_4(1) = 0` of Conjecture 5.1, three additional infinite shifted vanishing families `(7, 12)`, `(12, 7)`, `(18, 7)`, companion identities `T_3(6) = T_3(9) = 0`, and `s k % 2 = 0 <-> k % 3 = 0`.
- Files added: `SternHankelDoubling.lean` (`1,936` lines, `96,406` bytes, `127` theorems / `85` public, SHA-256 `860b9f8f70ba89fee850f29eb4fc1a584708293fcbf4a6513998a5c2d2fa5108`), `README.md`, `CHANGELOG.md`, `LICENSE`, `.github/FUNDING.yml`, `SHA256SUMS.txt`.
- Verification status: Independently verified with `lean -DautoImplicit=false` (`0` errors, `0` warnings, `0` imports, `0` `set_option`, `0` `sorry`/`native_decide`; `21/21` checked theorems strictly within `[propext, Classical.choice, Quot.sound]`); `SHA256SUMS.txt` `5/5 OK`.
