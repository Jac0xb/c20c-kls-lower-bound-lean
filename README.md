# Explicit Lower Bound $C_{20c} \ge \sqrt{2\pi}$ for the Kannan–Lovász–Simonovits Constant

Unconditional Lean 4 (`v4.35.0` + Mathlib) formalization proving the explicit lower bound $C_{20c} \ge \sqrt{2\pi} \approx 2.50662827$ for the Kannan–Lovász–Simonovits (KLS) inverse Cheeger constant ([`C_20c`](https://teorth.github.io/optimizationproblems/constants/20c.html)), improving the previously recorded lower bound $\sqrt{3} \approx 1.7320508$ via CLT/Lindeberg tensorization of $(\mathrm{Exp}(1) - 1)^{\otimes n}$. Also proves $C_{20c}^{\mathrm{sym}} \ge \sqrt{\pi} \approx 1.77245385 > \sqrt{3}$ for centrally symmetric isotropic log-concave measures via $\mathrm{Laplace}^{\otimes n}$, and certifies non-degeneracy of the formalized definitions on $\mathrm{Unif}(-\sqrt{3}, \sqrt{3})$.

## Exported Theorems (`Challenge.lean`)

- `Optim.KLS.unifIso1_admissible_and_nondegenerate`
- `Optim.KLS.klsConstant_ge_sqrt_two_pi`
- `Optim.KLS.klsConstantSym_ge_sqrt_pi`

## Verification Summary

- **Toolchain:** Lean `v4.35.0` + Mathlib (exact pins in `lean-toolchain` and `lake-manifest.json`).
- **Build:** `lake build` succeeds cleanly (3,220 jobs, `0` errors, `0` warnings outside `Challenge.lean`).
- **Multi-Kernel Verification:** Verified by `lake comparator --config comparator.json --paranoid` across all 6 independent kernels (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`, and `Lean default`).
- **Axiom Hygiene:** `0` `sorry` outside `Challenge.lean`, `0` `native_decide`, `0` `set_option`, and all exported theorems depend strictly on the standard Lean axioms `[propext, Quot.sound, Classical.choice]`.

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
