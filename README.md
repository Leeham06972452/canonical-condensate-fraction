# The Canonical Condensate Fraction in the Dilute Bose Gas

This repository contains the **89-page proof manuscript** and its **complete, machine-checked Lean 4 formalization** establishing the leading-order canonical Bose–Einstein condensate fraction law in the three-dimensional dilute Bose gas, uniformly over all positive temperatures, for both hard spheres and bounded nonnegative radial finite-range pair potentials.

- **Proof & manuscript:** Created by **GPT-6.2 Astra** with **Gemini 4 Neon**.
- **Lean 4 formalization:** Created by **GPT-6.2 Sol**.

## Paper

- **Proof manuscript (PDF, 89 pages):** [paper/condensate-law-proof.pdf](paper/condensate-law-proof.pdf)
- **LaTeX source (standalone single-file):** [paper/condensate-law-proof.tex](paper/condensate-law-proof.tex)

## Main Formalized Results

Import `BoseEinstein.StandaloneResult` ([Lean/BoseEinstein/StandaloneResult.lean](Lean/BoseEinstein/StandaloneResult.lean)) to access the unconditional proofs of the main statements defined in [Lean/BoseEinstein/Standalone.lean](Lean/BoseEinstein/Standalone.lean):

- **`BoseEinstein.standaloneTheorem1 : StandaloneTheorem1`** — **Theorem 1** (uniform dilute condensate fraction law):
  For every interaction $v$ (either a bounded, measurable, radial, nonnegative finite-range pair potential nonzero on a set of positive Lebesgue measure, periodized on $`\Lambda_L = (\mathbb{R}/L\mathbb{Z})^3`$, or hard spheres of exclusion distance $a > 0$ with Dirichlet boundary conditions and zero-extended Gibbs state), in units $`\hbar = 2m = k_B = 1`$:

  ```math
  \lim_{\rho \downarrow 0}\ \sup_{T > 0}\ \lim_{\kappa \downarrow 0}\ \limsup_{\mathrm{th}}\ \mathbb{E}_{\Gamma_{N,L,T}} \left[ \sup_{0 \le s \le \kappa} \left| Y_L(s) - \left[1 - (T / T_{\mathrm{id}})^{3/2}\right]_+ \right|^2 \right] = 0,
  ```

  where $`Y_L(s) = \frac{1}{N} \sum_{|q| \le s} n_q`$, $`T_{\mathrm{id}} = 4\pi(\rho / \zeta(3/2))^{2/3}`$, and $\mathrm{th}$ denotes the joint thermodynamic limit $L \to \infty$, $N/L^3 \to \rho$.
- **`BoseEinstein.standaloneCorollary2 : StandaloneCorollary2`** — **Corollary 2** (fixed-density condensation bounds and critical-temperature ratios):
  Given $0 < \varepsilon < 1$, for all sufficiently small fixed densities $\rho > 0$, $`\rho_- > 0`$ for all $`0 < T \le (1-\varepsilon) T_{\mathrm{id}}`$ and $`\rho_+ = 0`$ for all $`T \ge (1+\varepsilon) T_{\mathrm{id}}`$; consequently $`T_-(\rho)/T_{\mathrm{id}} \to 1`$ and $`T_+(\rho)/T_{\mathrm{id}} \to 1`$ as $\rho \downarrow 0$.
- **`BoseEinstein.standaloneTheorem1_and_corollary2`** — Combined Theorem 1 and Corollary 2.
- **`BoseEinstein.eventually_normalPhase_openCycleKernel_le_exp`** ([Lean/BoseEinstein/NormalPhaseKernelDecay.lean](Lean/BoseEinstein/NormalPhaseKernelDecay.lean)) — **Proposition 3** (exponential spatial decay of the open-cycle kernel in the normal phase $`T \ge (1+\varepsilon) T_{\mathrm{id}}`$).

All definitions entering the theorem statements — the periodic torus, bosonic Hilbert space $`L^2_{\mathrm{sym}}(\Lambda_L^N)`$, unbounded self-adjoint bounded-repulsion and Friedrichs Dirichlet hard-sphere Hamiltonians, spectral Gibbs states, and joint plane-wave occupation Born distributions — are constructed from Mathlib first principles without assuming any Feynman–Kac representation in the definitions (the path representations are proved from the Hamiltonians inside the development).

## Repository Layout

```text
.
├── paper/
│   ├── condensate-law-proof.pdf      # 89-page proof manuscript (PDF)
│   └── condensate-law-proof.tex      # Single-file LaTeX source
└── Lean/
    ├── lean-toolchain                # leanprover/lean4:v4.34.1
    ├── lakefile.toml                 # Builds BoseEinstein & vendored OAI (warningAsError = true)
    ├── lake-manifest.json            # Pinned Mathlib revision
    ├── BoseEinstein.lean             # Root library import
    ├── BoseEinstein/                 # 3,385 Lean modules (3,240 in StandaloneResult's closure)
    ├── Checks/
    │   ├── StandaloneAxioms.lean     # Direct #check and #print axioms for main results
    │   ├── Axioms.lean               # #print axioms across 618 intermediate declarations
    │   └── UpdatedModules.lean       # Programmatic axiom audit across 51,790 declarations
    └── vendor/openai-hard-sphere/    # 173 vendored Apache-2.0 modules from openai/math
```

### Scale & Verification Status

- **Dependency closure of `BoseEinstein.StandaloneResult`:** 3,412 files, 520,055 lines (3,240 `BoseEinstein.*` modules + 172 vendored `OAI.*` modules).
- **Full Lean library:** 3,558 library modules (539,010 lines) + 3 check scripts.
- **Compiler & axioms:** Compiles cleanly from scratch on `leanprover/lean4:v4.34.1` with `warningAsError = true`, **0 `sorry`s**, **0 custom axioms**, and **only Lean's standard axioms** `[propext, Classical.choice, Quot.sound]`.

## Building & Verifying

From the `Lean/` directory (on Windows, optionally dot-source `. ./lean-env.ps1` first):

```bash
cd Lean
lake exe cache get                        # Download prebuilt Mathlib .olean cache
lake build BoseEinstein.StandaloneResult  # Build Theorem 1 & Corollary 2 closure
lake build                                # Build the entire BoseEinstein library
lake env lean Checks/StandaloneAxioms.lean
lake env lean Checks/Axioms.lean
lake env lean Checks/UpdatedModules.lean
```

> **Note:** Compiling all 3,412+ modules from scratch is compute-intensive (on the order of hours on a desktop workstation depending on CPU cores and storage speed).

## AI Attribution

- The mathematical proof was produced by **GPT-6.2 Astra** with **Gemini 4 Neon** (GPT-6.2 Astra found the proof, and GPT-6.2 Astra and Gemini 4 Neon jointly prepared the manuscript).
- The Lean 4 formalization was created by **GPT-6.2 Sol**.

## Third-Party Attribution

The hard-sphere path representation uses selected modules from OpenAI's [`openai/math`](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae/lean) Lean release under the Apache 2.0 license; see [Lean/vendor/openai-hard-sphere/LICENSE](Lean/vendor/openai-hard-sphere/LICENSE) and [Lean/vendor/openai-hard-sphere/sources.json](Lean/vendor/openai-hard-sphere/sources.json).
