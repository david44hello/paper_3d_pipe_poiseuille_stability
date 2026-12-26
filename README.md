# Laminar 3D Periodic Pipe Flow Resists Turbulence Below a Power-Law Threshold at High Reynolds Number

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/HJXHM.JJGFK  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25664026  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25639316

## Abstract

We prove the first rigorous nonlinear stability theorem with an explicit power-law threshold for 3D periodic Hagen–Poiseuille pipe flow (0, 0, 1 − r²) at high Reynolds number Re = ν⁻¹. For the incompressible Navier–Stokes equations in a unit-radius pipe of fixed axial period L_z > 0 with no-slip walls and constant axial pressure gradient (periodic perturbation pressure), we prove uniform-in-frequency resolvent bounds on non-zero axial modes in a half-plane of width c_*(ν/L_z)^{1/2} (universal c_* > 0), giving enhanced-dissipation semigroup decay at rate c_*(ν/L_z)^{1/2} up to an algebraic Re-prefactor. For all L_z > 0 and Re ≥ Re_0(L_z), real-valued solenoidal no-slip perturbations with ‖u_in‖_{H^3} ≤ ε_0(L_z) Re^{-135/32} yield unique global strong solutions (smooth for t > 0) whose perturbations stay small in L^∞ and decay exponentially, with non-zero axial modes decaying at rate c_*(L_z Re)^{-1/2} up to algebraic Re-prefactors. Real-valued solenoidal no-slip data with ‖u_in‖_{H^1} ≤ ε_1(L_z) Re^{-45/8} likewise yield global strong existence and exponential H^1 decay.

## Contents

- `paper/3d_pipe_poiseuille_stability_v2.pdf`: the paper (v2, 45 pages).
- `paper/3d_pipe_poiseuille_stability_v2.tex`: its LaTeX source.
- `paper/figures/fig1_pipe_phase_diagram.pdf, paper/figures/fig2_shear_flow_thresholds.pdf, paper/figures/fig3_frequency_regimes.pdf`: the figures.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 19:53:04 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981595** (`2026-12-25 20:18:58 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 18:00:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981714** (`2026-12-26 18:16:39 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
