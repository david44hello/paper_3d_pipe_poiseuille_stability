# Laminar 3D Periodic Pipe Flow Resists Turbulence Below a Power-Law Threshold at High Reynolds Number

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/HJXHM.JJGFK  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25730236  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25639316  
**Hexagon Math:** https://hexagonmath.org/2612.09807

## Abstract

We prove the first rigorous nonlinear stability theorem with an explicit power-law threshold for 3D periodic Hagen–Poiseuille pipe flow (0, 0, 1 − r²) at high Reynolds number Re = ν⁻¹. For the incompressible Navier–Stokes equations in a unit-radius pipe of fixed axial period L_z > 0 with no-slip walls and constant axial pressure gradient (periodic perturbation pressure), we prove uniform-in-frequency resolvent bounds on non-zero axial modes in a half-plane of width c_*(ν/L_z)^{1/2} (universal c_* > 0), giving enhanced-dissipation semigroup decay at rate c_*(ν/L_z)^{1/2} up to an algebraic Re-prefactor. For all L_z > 0 and Re ≥ Re_0(L_z), real-valued solenoidal no-slip perturbations with ‖u_in‖_{H^1} ≤ ε_2(L_z) Re^{-4} or ‖u_in‖_{H^3} ≤ ε_3(L_z) Re^{-173/48} yield unique global strong solutions that decay exponentially in H^1 at rate c/Re. If ‖u_in‖_{H^3} ≤ ε_3(L_z) Re^{-25/6} or ‖u_in‖_{H^1} ≤ ε_1(L_z) Re^{-45/8}, the non-zero axial modes decay at the faster rate c_*(L_z Re)^{-1/2} up to algebraic Re-prefactors. If ‖u_in‖_{H^3} ≤ ε_0(L_z) Re^{-135/32}, the perturbations also stay small in L^∞.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/tree/main/lean

This formalization covers all five main theorems of version 4 (Theorems 1.1–1.5) under the explicit background hypotheses below. Theorem 1.1 gives the linear estimates, Theorems 1.2 and 1.3 give nonlinear stability with enhanced decay, and Theorems 1.4 and 1.5 admit larger disturbances (thresholds with exponents 4 in H¹ and 173/48 in H³ at a fixed axial period, and faster nonzero-mode decay from the start at exponent 25/6 in H³). Lean also proves the uniqueness argument of Appendix E for both smooth strong solutions and Sobolev strong competitors, as well as the disk eigenvalue bound used to choose the viscous rate.

All five theorems are conditional on explicit external background hypotheses passed as theorem parameters, not proved here: radial bounds of Chen, Wei and Zhang (2023) (`CWZ2023Inputs`) and linear Stokes and semigroup theory (`LinearBackground`). Theorems 1.2–1.5 also assume local existence and regularity for strong solutions (`LocalExistence`). Theorems 1.4 and 1.5 also assume existence and regularity for an auxiliary transport equation (`TransportRegularity`), and Theorem 1.5 adds finite-time regularity of the homogeneous linear flow (`LinearRegularity`). No step of the paper's own argument is assumed and no custom axioms are declared.

Lean 4.35.0 and nanoda 0.4.32 checked the proofs. The `lake comparator` command checked all five proved theorems against their formal statements in `RegistryChallenge.lean`. Table 1, Remark 1.6, the non-axisymmetric part of Remark A.5, Remark B.3(a), and the discussion, conjectures, and questions of Section 6 (aside from the proved delayed-decay result of Remark 1.7) are outside this formalization.

The [Lean README](lean/README.md) details all 5 compared statements, hypotheses, and omissions. The [claim map](lean/CLAIM_MAP.tsv) and [proof guide](lean/WHAT_TO_READ.md) index the individual declarations.

Theorem numbers as in version 5 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d_pipe_poiseuille_stability/

## Contents

- `paper/3d_pipe_poiseuille_stability_v5.pdf`: the paper (v5, 56 pages).
- `paper/3d_pipe_poiseuille_stability_v5.tex`: its LaTeX source.
- `paper/figures/fig1_pipe_phase_diagram.pdf, paper/figures/fig2_shear_flow_thresholds.pdf, paper/figures/fig3_frequency_regimes.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 19:53:04 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981595** (`2026-12-25 20:18:58 UTC`)
- **`v2-lean`** — [`timestamps/v2-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v2-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v2-lean/SHA256SUMS.txt) (247 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 20:05:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981886** (`2026-12-27 20:39:06 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 18:00:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981714** (`2026-12-26 18:16:39 UTC`)
- **`v3-lean`** — [`timestamps/v3-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v3-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v3-lean/SHA256SUMS.txt) (257 files: lean/) | RFC 3161 (DigiCert): `2026-12-28 00:34:03 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-28 00:34 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 20:30:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981890** (`2026-12-27 21:45:01 UTC`)
- **`v4-lean-2`** — [`timestamps/v4-lean-2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v4-lean-2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4-lean-2/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v4-lean-2/SHA256SUMS.txt) (344 files: lean/) | RFC 3161 (DigiCert): `2026-12-28 17:09:30 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982036** (`2026-12-28 17:13:07 UTC`)
- **`v4-lean`** — [`timestamps/v4-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v4-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v4-lean/SHA256SUMS.txt) (257 files: lean/) | RFC 3161 (DigiCert): `2026-12-28 10:09:36 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-28 10:09 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 11:01:35 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981995** (`2026-12-28 11:22:17 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 21:41:37 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982068** (`2026-12-28 22:18:55 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
