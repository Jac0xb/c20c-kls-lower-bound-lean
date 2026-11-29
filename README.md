# Explicit Lower Bound $C_{20c} \ge \sqrt{2\pi}$ for the Kannan–Lovász–Simonovits Constant

Unconditional Lean 4 (`v4.35.0` + Mathlib) formalization proving the explicit lower bound $C_{20c} \ge \sqrt{2\pi} \approx 2.50662827$ for the Kannan–Lovász–Simonovits (KLS) inverse Cheeger constant ([`C_20c`](https://teorth.github.io/optimizationproblems/constants/20c.html)), improving upon the lower bound $\sqrt{3} \approx 1.7320508$ recorded in `teorth/optimizationproblems` via CLT/Lindeberg tensorization of $(\mathrm{Exp}(1) - 1)^{\otimes n}$, together with $C_{20c}^{\mathrm{sym}} \ge \sqrt{\pi} \approx 1.77245385 > \sqrt{3}$ for centrally symmetric isotropic log-concave measures via $\mathrm{Laplace}^{\otimes n}$.

*Priority and ancillary checks:* Improvements are stated relative to the cited table and references; broader priority across the wider literature is left open. An elementary 1D uniform non-degeneracy check (`Optim.KLS.unifIso1_admissible_and_nondegenerate`) is retained as an ancillary check in `Solution` modules rather than a selected theorem in `comparator.json`.

## Exported Theorems (`Challenge.lean`)

- `Optim.KLS.klsConstant_ge_sqrt_two_pi`
- `Optim.KLS.klsConstantSym_ge_sqrt_pi`

## Verification Summary

- **Toolchain:** Lean `v4.35.0` + Mathlib (exact pins in `lean-toolchain` and `lake-manifest.json`).
- **Local pre-submission checks:** Built locally with `lake build` and checked locally with `lake comparator --config comparator.json --paranoid` prior to submission. Authoritative server-side build, warning, and kernel verification outputs for this commit are recorded in Palomar's mechanical verification report.
- **Axiom Hygiene:** No `sorry`, `native_decide`, or custom axioms in `Solution` modules; `comparator.json` restricts all compared theorems strictly to the standard Lean axioms `[propext, Quot.sound, Classical.choice]`.
## Reproduce Locally

```bash
lake build
lake comparator --config comparator.json --paranoid
```

*(On macOS, pass `--inadvisably-no-sandbox` to `lake comparator` if bubblewrap is unavailable; on Linux, the default sandboxed comparator runs directly.)*

## References

- T. Tao, *Optimization Problems — Constant $C_{20c}$*, [constants/20c.md](https://github.com/teorth/optimizationproblems/blob/main/constants/20c.md).
- S. G. Bobkov and C. Houdré, *Isoperimetric constants for product probability measures*, Ann. Probab. **25** (1997), 184–205.
- S. G. Bobkov, *Isoperimetric and analytic inequalities for log-concave probability measures*, Ann. Probab. **27** (1999), 1903–1921.
- P. Bizeul, B. Klartag, and J. Lehec, *Presenting a proof of the Kannan–Lovász–Simonovits conjecture*, [arXiv:2610.05474](https://arxiv.org/abs/2610.05474) (2026).
- Z. Song and X. Zhang, *An $O(1)$ bound for the KLS constant*, [arXiv:2610.01447](https://arxiv.org/abs/2610.01447) (2026).

## Acknowledgments & License

Developed by Jacob (`@Jac0xb`) with AI assistance under human review and formal verification. Released under the [Apache-2.0 License](LICENSE).
