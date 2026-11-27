# Existence, Unique Unit Curvature, and Unreachability of the Pure Motivic Galois Core

[![Lean 4 Zero-Axiom Audit](https://github.com/cz024/pure-motivic-galois-core/actions/workflows/verify.yml/badge.svg)](https://github.com/cz024/pure-motivic-galois-core/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24583096.svg)](https://doi.org/10.5281/zenodo.24583096)

**Author:** Yiran CHEN  
**Affiliation:** School of Mathematical Sciences, Zhejiang University  
**Permanent DOI:** [`10.5281/zenodo.24583096`](https://doi.org/10.5281/zenodo.24583096)  
**Repository:** [`https://github.com/cz024/pure-motivic-galois-core`](https://github.com/cz024/pure-motivic-galois-core)  
**中文零基础导读：** [`README_CN.md`](./README_CN.md)  

---

## Overview

This repository contains the complete modular `LaTeX` source, compiled `PDF` monograph, and all **seventeen standalone zero-axiom `Lean 4.36.0` formalization modules** (`88` `#guard_msgs in #print axioms` verification gates, each outputting `does not depend on any axioms` with zero external `import` declarations, zero `Classical.choice`, zero `Quot.sound`, and zero `propext`).

### Deductive Architecture

- **Part I (§1–§3) — The Geometry of Compactification and the Only Unit-Curvature Crown**
  - **§1 (*Smash-Compactification, Hecke Correspondences, and Global Descent*):** Reflective smash-compactification ($L \circ \iota = \mathrm{id} \Rightarrow M^2 = M$, $S^2_k = S^1_{\mathrm{arith}} \wedge S^1_{\mathrm{tower}}$), Maslov–tropical Hecke pull-push operators, level-$3$ Witt carry commutator awakening ($\gamma_2(1) = 5 \neq 1$), Postnikov $2$-gerbe exactness ($\delta^2 \circ \delta^1 = 0$), $\mathbb{Z}[1/2]$ Bockstein localization, Beauville–Laszlo descent, and global reciprocity.
  - **§2 (*Rosati Positivity and the Uniqueness of Unit Curvature*):** Polarized $\mathbb{R}_\infty$ radical elimination ($\mathrm{rad}(\mathrm{tr}_\infty) = \{0\}$), polystable $(\varphi, N)$-shear annihilation onto $\mathrm{Rep}(\mathcal{G}_{\mathrm{mot}}^{\mathrm{pure}})$, and both the *existence* and *strict uniqueness* ($\exists!$) of the normalized unit-curvature ($\kappa = 1$) object—realized geometrically as $\mathcal{O}_{\mathbb{P}^1}(1) \in \mathrm{Pic}(\mathbb{P}^1)$ and algebraically as the unique perfect core $D^* = [\mathcal{G}_{\mathrm{mot}}^{\mathrm{pure}}, \mathcal{G}_{\mathrm{mot}}^{\mathrm{pure}}]$.
  - **§3 (*Curvature Pullback and Radical-Free Crystal Summands*):** Involutive $\mathfrak{sl}_2$ curvature triples ($[L, \Lambda] = H$, $\Lambda = L^\dagger$), curvature necessity/uniqueness for $\Lambda$, symmetric-power pullback on $\mathrm{Sym}^d V_1$, and radical-free self-adjoint idempotent pullback across all dimensions $d \ge 3$.
- **Part II (§4) — The Unreachable Horizon and the Silence of Finite Strata**
  - **§4 (*The Zero Law of Solvable Observation and Twisted Diagonal Escape*):** Total $0$-annihilation ($\phi(\gamma) = e_H$, $\kappa_{\mathrm{obs}} = 0$) on every $t$-step solvable observer tower $H_t$ ($t \in \mathbb{N}$) and affine chart $\mathbb{A}^1 = \mathbb{P}^1 \setminus \{\Omega_\infty\}$ ($j^* c_1 = 0$), twisted diagonal escape across stage catalogs $L_t$, and stage derivability $0$ versus horizon validity $1$.
- **Part III (§5–§7) — Three Canonical Corollaries: Coordinate Projections of the Unique Core**
  - **§5:** Grothendieck's Standard Conjectures $(A, B, C, D, I)$ and complete elimination of $d \ge 3$ phantom motives on $\mathrm{Rep}(\mathcal{G}_{\mathrm{mot}}^{\mathrm{pure}})$, together with the classical Chow adjointness criterion $\Lambda_X = L_X^\dagger$.
  - **§6:** Slope-zero gauge–arithmetic unification, global reciprocity, horizon incompleteness of effective theories, and the *Physical Grand-Unification Dictum*.
  - **§7:** The Clay Millennium $\mathbf{P}$ versus $\mathbf{NP}$ problem ($\mathbf{P} = \bigcup_{k \in \mathbb{N}} \mathrm{DTIME}(n^k)$ versus $\textsc{Circuit-SAT}$): assumption-free unit-curvature witness compilation, double-filtration separation, reflective horizon collapse ($M^2 = M \Rightarrow \mathbf{P}^A = \mathbf{NP}^A$), and the projective-geometry *Computational Dictum*.

---

## Repository Structure

```text
the_end/
├── README.md                                      # Project overview & verification guide
├── README_CN.md                                   # Chinese zero-background guide
├── main.pdf                                       # Final compiled monograph (13 pages)
├── main.tex                                       # Master LaTeX entry point
├── verify_all.sh                                  # One-click Lean 4 zero-axiom audit + PDF build
├── tex/
│   ├── notation_table.tex                         # Front-matter Summary of Principal Notation
│   ├── part1_compactification_uniqueness.tex      # Part I (§1–§2)
│   ├── part1_d_ge_3_no_phantoms.tex               # Part I (§3)
│   ├── part2_unreachability.tex                   # Part II (§4)
│   ├── part3_sec5_6_standard_unification.tex      # Part III (§5–§6)
│   ├── part3_sec7_p_vs_np_solvable_catalog.tex    # Part III (§7)
│   └── appendix_bib.tex                           # Appendix A, Faithfulness Audit & Bibliography
└── lean/
    ├── 00_MasterExistenceUnreachabilityAndCorollaries.lean
    ├── 01_UnifiedHeckeAdelicScheme.lean
    ├── 02_GlobalCohomologyCanon.lean
    ├── 03_GlobalGaloisAdelicTowerCanon.lean
    ├── 04_GodelGaloisInexhaustibilityCanon.lean
    ├── 05_MotivicGaloisTransfer.lean
    ├── 06_StandardConjecturesAdelicGalois.lean
    ├── 07_Part3ExistenceAndInexhaustibility.lean
    ├── 08_BootstrappedAndSuperoptimizedProofs.lean
    ├── 09_CorollaryGodelDiagonalSeparation.lean
    ├── 10_CurvatureHolonomyAndBarringtonNP.lean
    ├── 11_UnitCurvatureOneVsObserverZero.lean
    ├── 12_PureCoreLefschetzDGe3.lean
    ├── 13_GrandSynthesisTheEnd.lean
    ├── 14_SingularitySelfReferenceWall.lean
    ├── 15_ClayMillenniumFormulation.lean
    └── 16_SemanticFaithfulnessAudit.lean
```

---

## One-Click Verification

Requirements: `Lean 4` (`v4.36.0`, zero Mathlib/external packages required) and TeX Live (`pdflatex`).

```bash
./verify_all.sh
```

`./verify_all.sh` performs three automated checks:
1. Scans every `lean/*.lean` file to verify the absence of `import`, `axiom`, and `sorry` declarations;
2. Executes the bare `lean` kernel on all `17` modules (`88` `#guard_msgs in #print axioms` gates = `0 axioms`);
3. Compiles `main.tex` into `main.pdf`.

Any individual module can also be audited directly with bare `lean`:

```bash
lean lean/11_UnitCurvatureOneVsObserverZero.lean
lean lean/12_PureCoreLefschetzDGe3.lean
lean lean/16_SemanticFaithfulnessAudit.lean
```

---

## Citation

```bibtex
@misc{chen2026motivic,
  author       = {Chen, Yiran},
  title        = {Existence, Unique Unit Curvature, and Unreachability of the Pure Motivic Galois Core},
  year         = {2026},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24583096},
  url          = {https://doi.org/10.5281/zenodo.24583096}
}
```

## License

See [`LICENSE`](./LICENSE):
- **Monograph Manuscript (`main.pdf`, `main.tex`, `tex/*.tex`):** `© 2026 Yiran CHEN`, licensed under [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) (all commercial publishing rights reserved by the author).
- **Lean 4 Formalization Code (`lean/*.lean`, `verify_all.sh`):** Licensed under [Apache-2.0](http://www.apache.org/licenses/LICENSE-2.0).

