# Laminar 3D Periodic Pipe Flow Resists Turbulence Below a Power-Law Threshold at High Reynolds Number

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-25)  
**Permanent record:** https://mathpreprints.org/HJXHM.JJGFK  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25639317  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25639316

## Abstract

We establish the first rigorous nonlinear asymptotic stability theorem with an explicit algebraic transition threshold for three-dimensional Hagen–Poiseuille pipe flow (0, 0, 1 − r²) of the incompressible Navier–Stokes equations in a periodic circular pipe Ω_L = D × T_{L_z} of unit radius with no-slip boundary conditions at high Reynolds number Re = ν⁻¹. Building on the linear spectral stability and resolvent framework of Chen, Wei, and Zhang (Comm. Pure Appl. Math. 76 (2023), 1868–1964), we first prove a complete Fredholm existence theorem for the coupled cylindrical (W, U) resolvent systems, derive purely local forcing formulas and exact algebraic velocity recovery with zero pole singularity at r = 0 and zero (|n| + |l|) growth, and establish for every L_z > 0 and ν ∈ (0, ν₀(L_z)] uniform-in-frequency resolvent bounds and quantitative enhanced-dissipation semigroup decay ‖e^{t L_ν}‖_{H→H} ≤ C(L_z) ν⁻³³/¹⁶ exp(−c_*(ν/L_z)^{1/2} t) for all non-zero axial modes. Combining a zero-ν-loss Stokes heat subtraction, Plancherel transfer, a boundary-layer-free Stokes H²/H³ hierarchy exploiting V|_{r=1} = 0, and exact zero-mode decoupling on the smooth disk D with Δ_h u_{0,z}|_{∂D} = 0 for t > 0, we prove that for every axial period L_z > 0 there exist ν₀(L_z), ε₀(L_z) > 0 such that whenever ν ∈ (0, ν₀] and the divergence-free initial perturbation u_in ∈ H³(Ω_L) ∩ H¹_{0,σ}(Ω_L) satisfies ‖u_in‖_{H³(Ω_L)} ≤ ε₀ Re⁻¹³⁵/³², the global strong 3D Navier–Stokes solution (smooth for t > 0) exists for all time, remains uniformly small in L^∞(Ω_L), and decays exponentially back to Hagen–Poiseuille flow, with non-zero axial modes decaying on the enhanced dissipation timescale (L_z Re)^{1/2}. We also prove a self-contained pure-H¹ stability theorem for u_in ∈ H¹_{0,σ}(Ω_L) under ‖u_in‖_{H¹(Ω_L)} ≤ ε₁(L_z) Re⁻⁴⁵/⁸.

## Contents

- `paper/3d_pipe_poiseuille_stability_v1.pdf`: the paper (v1, 40 pages).
- `paper/3d_pipe_poiseuille_stability_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 19:53:04 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981595** (`2026-12-25 20:18:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
