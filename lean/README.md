<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked the proofs. Comparator checked the Lean statements.**

Theorems 1.1–1.3 have the same statements and numbers in versions 3 and 4. This formalization covers those three results under the hypotheses below. It does not cover Theorems 1.4 and 1.5 or their proofs in Appendix E, added in version 4.

The Lean proofs of Theorems 1.1–1.3 assume the radial estimates of Chen, Wei and Zhang (2023) and standard linear Stokes and semigroup theory. Theorems 1.2 and 1.3 also assume local strong-solution theory for the Navier–Stokes equations. These background results are explicit hypotheses, not proved here. The library declares no custom axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel accepts the proofs under the stated hypotheses. | Passed |
| nanoda | An independent checker accepts the exported proof terms. | Passed |
| Comparator | The proved theorems match the Lean declarations in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d_pipe_poiseuille_stability/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 4 of the paper.

**Scope of the comparison**

For each fixed axial period, Theorem 1.4 gives stability for H¹ data up to a constant times Re⁻⁴. Theorem 1.5 gives stability for H³ data up to a constant times Re^(−173/48) and faster decay of the nonzero axial modes from the start up to a constant times Re^(−25/6). The constants may depend on the period. The H³ proof in Lean uses the smaller data range of Theorem 1.2, with exponent 135/32.

**Theorems 1.1–1.3 are proved given explicit background hypotheses.**
All three results use the radial estimates in `CWZ2023Inputs` and the
linear theory in `LinearInputs`. For Theorems 1.2 and 1.3, `HighInputs`
and `LowInputs` each extend `LinearInputs` and `LocalTheory` with no
additional fields. Lean proves all H¹ and H³ elliptic, interpolation,
differentiated disk, streak-rate, and nonlinear product estimates, the
small-data bootstraps, and the decay bounds directly from `CWZ2023Inputs`,
`LinearInputs`, and `LocalTheory`. The cited background results are parameters of the
statements; Lean does not construct these records.

**The two cases in Remark B.3(b).** Lean proves the regime split for
all `m` and derives the corrected axisymmetric (`n = 0`) wall lower bound
from the frozen and Airy comparison problems described below, without
invoking Chen–Wei–Zhang Proposition 7.2 on that range. The non-axisymmetric
(`n ≠ 0`) auxiliary wall bound on the corrected `WallRegime` range remains
assumed in `CWZ2023Inputs.auxiliary_estimates`.

**Solenoidal spaces.** Lean tests orthogonality to all smooth periodic
gradients. For the H¹ no-slip space it also asks for approximation in H¹
by smooth periodic fields vanishing near the wall. The approximants need
not be divergence-free. Identifying these spaces with the closures of
smooth compactly supported divergence-free fields in Section 1.2 of
the paper is a background fact outside the formalization.

An average over rotations and axial shifts isolates one frequency of a
field. The gradient is projected in its own rotating frame. Lean derives Parseval, the
modal energy test, the component equations with their regularity, and the
bounds for the derivatives of the force. For rough data the proof uses
smooth density and a fixed-parameter inverse estimate. Lean proves
that estimate for zero-mean data from ordinary Stokes solvability at shift
two and triviality of the kernel. The semigroup argument starts with
existence of strong orbits. The two static estimates give the Fourier
transfer and the decay rate. The forced evolution in the H¹ and H³
arguments is a strong trajectory. Lean derives its transformed equation,
also after subtraction of the heat flow, and the sums over the modes.
The modal Sobolev norms differentiate the reconstructed mode, so that
transverse derivatives may shift angular frequencies. For the first Stokes
step, the proof constructs an H² remainder separately on each low mode.

# Laminar 3D Periodic Pipe Flow Resists Turbulence Below a Power-Law Threshold at High Reynolds Number

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_3d_pipe_poiseuille_stability).

## Conditional results

The declarations in `PipePoiseuille/Paper/Statements.lean` use the definitions in `PipePoiseuille/Defs/RegistryDefs.lean`. The comparison targets are in `RegistryChallenge.lean`.

1. **`PipePoiseuille.theorem_1_1` (Theorem 1.1, `thm:linear`)** — Given `CWZ2023Inputs`, there is a constant `c_* > 0` depending only on its constants. For every `L_z > 0` with `LinearInputs`, both records and `L_z` determine constants `ν₀ ∈ (0, 1)` and `C > 0` such that for all `ν ∈ (0, ν₀]` and `μ = c_* (ν / L_z)^{1/2}`:
   - Part (i): uniform-in-`τ` resolvent bounds on `Re s ≥ -μ` for `f ∈ H²(Ω_L)` with `P₀ f = 0` (`ν^{-5/8}`, `ν^{-27/32}`, summable bilinear `ν^{-5/4}`, axial derivatives of the radial and axial components `ν^{-17/16}`);
   - Part (ii): for solenoidal forcing and initial velocity of axial mean zero, resolvent bounds uniform in `τ` with no derivative loss (`ν^{-33/16}` for the radial and axial components, `ν^{-37/16}` for the full velocity) and quantitative enhanced-dissipation semigroup decay `norm(e^{t L_ν} u_in)_{L²} ≤ C ν^{-33/16} exp(-μ t) norm(u_in)_{L²}`.
2. **`PipePoiseuille.theorem_1_2` (Theorem 1.2, `thm:main`)** — Given `CWZ2023Inputs`, there are positive constants `c_*` and `c₀` independent of `L_z` and `ν`. For every `L_z > 0` with `HighInputs`, both records and `L_z` determine constants `ν₀ ∈ (0, 1)`, `ε₀ > 0`, and `C > 0` such that whenever `ν ∈ (0, ν₀]` and `u_in ∈ H³(Ω_L) ∩ H¹_{0,σ}(Ω_L)` satisfies `norm(u_in)_{H³} ≤ ε₀ ν^{135/32}`, the perturbed 3D pipe Navier–Stokes system admits a unique global strong `H²/H³` solution (smooth up to the wall for `t > 0`) satisfying the enhanced-dissipation decay on `u_{≠}` (`ν^{-5/4}`, `ν^{-33/16}`), viscous decay on `(u_{0,h}, u_{0,z})` (`1`, `ν^{-1}`), and two uniform bounds on `‖u(t)‖∞`. The first is `C (ν^{-1} exp(-c₀ ν t) + ν^{-53/32} exp(-μ t)) ‖u_in‖_{H³}`. Lean bounds that expression by `2C ε₀ ν^{41/16} exp(-c₀ ν t)` as in (1.11). It also bounds `‖u(t)‖∞` directly by `C ε₀ ν^{41/16} exp(-c₀ ν t)`.
3. **`PipePoiseuille.theorem_1_3` (Theorem 1.3, `thm:H1`)** — Given `CWZ2023Inputs`, there are positive constants `c_*` and `c₀` independent of `L_z` and `ν`. For every `L_z > 0` with `LowInputs`, both records and `L_z` determine constants `ν₀ ∈ (0, 1)`, `ε₁ > 0`, and `C > 0` such that whenever `ν ∈ (0, ν₀]` and `u_in ∈ H¹_{0,σ}(Ω_L)` satisfies `norm(u_in)_{H¹} ≤ ε₁ ν^{45/8}`, the perturbed 3D pipe Navier–Stokes system admits a unique global strong solution (smooth up to the wall for `t > 0`) obeying the decay bounds `ν^{-33/16}`, `ν^{-131/48}`, `ν^{-1/2}`, and `ν^{-3/2}`.

For the linear resolvent both uniqueness clauses compare all `SobolevResolvent` competitors. Shifting the parameter from s to two changes the forcing from f to f + (2 − s)u. Solving at two gives a continuous representative for the original solution. Weak derivatives depend only on the almost-everywhere class. The energy estimate at two identifies the representatives.

Theorem 1.1 also gives the operator statement `SemigroupBound`. On the closed solenoidal subspace of zero axial mean, the evolution is a strongly continuous semigroup of bounded complex-linear maps. Its Laplace integral equals the physical resolvent on the closed half-plane. For any square-integrable forcing admitting a physical solution, orthogonal projection onto this state space gives the same velocity. The right derivative at zero identifies the generator. The resolvent range is exactly the intersection of the state space with `InDomainLnu`. The estimate in `DissipationBound` retains both the energy at time T and the integral of 2ν exp(2μt) ‖∇u(t)‖² up to T. It also bounds the integral on the entire positive time axis. The common bound is
`4 exp(2)² (1 + μ M² + N²) ‖u_in‖²`, with `M = C ν^(-37/16)` and `N = C ν^(-33/16)`.

Both nonlinear results compare velocities at each time, almost everywhere in space. They give uniqueness against all global competitors satisfying `StrongCompetitor` on every finite interval. This includes the smooth solution class as well as the Sobolev strong class with H¹ continuity, square-integrable H² norm and an L² time derivative. In the latter class the equation holds almost everywhere with a weak pressure gradient. The local theory assumes uniqueness for these competitors, existence up to a possible H¹ blowup, smoothing on the closed pipe and higher regularity for H³ data. No uniqueness of pressure is asserted.

The inequality `c₀ < λ₁(D)/4` in both nonlinear results uses `LinearInputs.lambda1_disk_gt`, the assumption that `λ₁(D) > 5.78`.

The library proves the algebraic and functional-analytic steps listed in [the guide](WHAT_TO_READ.md). The [claim map](CLAIM_MAP.tsv) links paper labels to declarations. A supporting declaration may cover only a reduction or a quantitative bound from the corresponding paper statement.

## Assumptions and Axioms

`PrintAxioms.lean` lists kernel axioms. It does not count hypotheses supplied as arguments. `PipePoiseuille/Defs/RegistryDefs.lean` contains the definitions shared by the library and the comparison targets. `Basic.lean`, `Disk.lean`, `Dynamics.lean`, `Energy.lean` and `Testing.lean` contain additional definitions for the proofs.

  1. `CWZ2023Inputs` collects the radial inputs from Chen, Wei and Zhang,
     *Comm. Pure Appl. Math.* **76** (2023), 1868–1964. Section and lemma
     pointers here refer to the [preprint](https://arxiv.org/pdf/1910.14245).
     The non-axisymmetric estimates are the artificial boundary estimates
     of Proposition 4.2, the auxiliary scalar estimates and injectivity
     in Section 5, and the comparison and boundary estimates of Section 6.
     The record includes the regularity at the axis for application of
     the scalar estimates. `IsRadialStrongZero` describes profiles that are
     C¹ up to the ends, differentiable on both sides there, zero at the
     axis and C² in the interior. We do not formalize the background
     elliptic regularity or a general density transfer for arbitrary
     radial forcing.

     For axisymmetric modes, `meridional_estimates` is the zero-boundary
     estimate of Proposition 7.1. `harmonic_profile` gives the normalized
     harmonic test, its monotonicity, the bounds of Remark 9.2, and the
     additional lower bound `r^(1 + |l|) ≤ J(r)`.
     `frozen_profile` gives the estimates of Lemma 7.1 for a solution of
     the frozen equation. Lean constructs that solution in
     `FrozenExistence.lean`. The other comparison input, `airy_profile`,
     uses the normalized Airy solution and its primitive from Section 9.6.
     It specifies their differential identities, the three weighted L²
     estimates, decay of the primitive relative to its wall value and a
     lower bound for that value from the logarithmic derivative bound
     (Lemmas 9.8–9.9). For a negative axial frequency the Airy argument
     uses the conjugate parameter. Only the Airy argument bounds and the
     scale restriction in the input are needed for this comparison.

     Lean proves that the two regimes exhaust the required range,
     computes the residuals and bounds their harmonic moments. Two
     integrations by parts and the lower bound for the harmonic test
     give the principal Airy contribution. The error is absorbed using
     the explicit smallness conditions in the record. In choosing the
     constants, first bound the frozen problem and Proposition 7.1,
     then decrease the wall threshold, bound the Airy profile on its
     resulting parameter set, enlarge the common constant and finally
     decrease the viscosity threshold. The construction of the special
     functions and the numerical choices of background constants are
     outside the formalization.
  2. `LinearInputs` assumes the following background facts. The
     first Dirichlet eigenvalue of the disk exceeds 5.78.
     The shifted Stokes equation at two has a solution for square-integrable
     forcing of zero axial mean. Each admissible initial velocity has a
     strong linear orbit, with no prescribed decay. For each admissible
     datum, viscosity and shift, `StokesExpansion` supplies positive numbers
     and coefficient sequences satisfying scalar equations, identities
     for L² norms and weighted bounds for H¹ and H². The numbers need
     not be identified as eigenvalues. Smooth forcing gives regularity of
     the pipe resolvent up to the wall and a smooth periodic extension.
     Smooth periodic fields
     of zero axial mean approximate the data in the stated L², H¹ and H²
     norms. The constant `C_pde` is taken at least 6400.
  3. `LocalTheory` assumes uniqueness of strong velocities, local
     existence with the H¹ blow-up alternative, smoothing at positive
     time up to the wall and propagation of H² continuity and local
     square-integrability in H³ for H³ initial data. Both nonlinear
     statements include the record. The H¹ proof uses the uniqueness
     and existence alternatives, with smoothing in the solution predicate.
     The background references include Temam (2001), Galdi (2011)
     and Engel–Nagel. Their full specialization to the periodic pipe is
     assumed here.
  4. `HighInputs` and `LowInputs` each extend `LinearInputs` and
     `LocalTheory` with no further fields. All higher-order pipe and
     disk elliptic estimates, derivative interpolation bounds,
     differentiated disk energy tests, streak-rate estimates, and
     nonlinear product bounds in Theorem 1.2 are proved directly in
     Lean via `high_interval_build` (`Proofs/HighIntervalBuild.lean`).

   `Proofs/ModeTypes.lean` states the component momentum equations and the
   vectors of the modal energy test. `Proofs/LinearFacts.lean` constructs
   them. Angular differentiation multiplies a scalar mode m by i m.
   For the two circular velocity components and the axial component
   the multipliers are i(n+1), i(n−1) and i n, respectively. This gives
   the comparison with the full gradient, the Green, skew, pressure and
   lift identities and the energy inequality. On the horizontal line
   through the axis the projected smooth fields are smooth functions of
   the signed radius. Their Cartesian equation gives the three component
   equations, the kinematics and the regularity at the axis and the wall.
   The first and second derivatives of the force are bounded by its modal
   H¹ and H² norms, because their sum of squares is a radial function.
   Lean proves the differential factorization of Lemma A.1.
   No slip gives the wall values. Limits and Green's identity give the
   wall derivatives and radial energy identities. In Proposition 2.3
   the three momentum components give the pressure equation and both
   coupled equations. The axisymmetric equations give the meridional
   curl equation.

   Lean constructs all three normalized boundary solutions used in the main
   proof. Factoring out the leading power of the radius gives a Volterra
   integral equation. A weighted contraction gives a regular solution for
   each leading coefficient. The CWZ estimates show that the linear map
   from leading coefficients to wall values has trivial kernel, so it is
   onto. This proves the boundary cases needed here. The full Dirichlet
   problem for arbitrary L² forcing is covered only by an abstract reduction.

   The proof of Theorem 3.6(i) isolates one frequency and obtains a shifted
   Stokes solution. For data in a single mode, uniqueness keeps the
   solution in that mode. Lean rescales the assumed scalar identities
   and obtains three estimates on the Stokes solution. It proves the H¹
   and H² bounds for multiplication by the pipe profile and the lift
   matrix, then subtracts this solution
   before applying the smooth-data bounds by approximation.

   For the physical pipe, periodic tests determine the weak derivatives
   uniquely. Smooth approximation and integration by parts give the
   negative squared gradient norm, cancellation of axial transport and pressure
   orthogonality. These identities hold on the weak domain.

   At parameter two, the proof adds the drift in finitely many steps.
   Each step is a contraction on the forcing, using an energy estimate
   uniform as the drift increases from zero to full strength. On smooth
   periodic fields bounded in H¹, the L² error of replacing a field by
   its cell averages tends uniformly to zero with the mesh. Approximation
   gives relative compactness of the no-slip H¹ ball in L². The compact
   operator Fredholm alternative then gives solvability and a bounded
   inverse at every parameter with trivial kernel, for zero-mean forcing.

   For Theorem 3.6(ii), the strong difference quotients give the time
   derivative in L². Testing the equation gives the short-time growth
   estimate and uniqueness. The proof uses a piecewise linear cutoff
   rising from zero to one during the first unit of time. Integration
   on the two sides of its corner puts the transformed forcing and
   velocity in the closure of the static resolvent graph. The two norm
   bounds pass to that closure. A uniform Plancherel bound gives a time
   at which the weighted velocity halves. Restarting the orbit and
   iterating improves the exponential weight beyond the endpoint.
   Applying both component estimates and integrating the weighted
   kinetic inequality gives the claimed power of viscosity. The proof
   uses no spectral mapping or qualitative decay assumption.

   The linear result `theorem_1_1` uses only `LinearInputs` and the CWZ
   hypotheses. Its intermediate result `theorem_1_1_at_cStar` bounds a
   product of radial and axial modes at two independent spectral parameters.
   Theorem 1.1 bounds the sum of the products over all modes with
   nonzero axial frequency, at a single spectral parameter. For Proposition 4.1, Lean
   applies Plancherel twice with the two-frequency estimate on each mode,
   then sums over the modes. `StokesBasis.lean` and
   `HeatFlow.lean` construct the compact self-adjoint Stokes inverse
   `(2 + A_S)⁻¹`, a simultaneous countable eigenbasis of `A_S` and `∂_z` on
   `stateSpace Lz`, the damped Stokes heat flow `V₀(t)`, spectral upper
   bounds for the norms of `U` and `Z` in `DampedGraph`, and the polynomial drift jet `B`
   with `‖B‖ ≤ 80 * (‖U‖ + ‖Z‖)`, eliminating `HeatResponse` from `HighInputs`.
   The force is given by its classical derivatives; `ForceJets.lean` shows
   these are weak derivatives. Lean derives the equation of the difference,
   which starts at zero, and its transform for almost every frequency.
   Parseval in space and Plancherel in time then bound the axial derivatives
   of both components and the sum over the modes of the product of their norms on (0,T).

   For Section 4, Lean derives the weighted momentum equation directly
   from the physical equation. The mean commutes with time differentiation,
   the Laplacian, axial transport and the lift. Lean constructs the kinetic tests
   on positive subintervals and passes to the endpoints in
   `KineticSlabs.lean` and `KineticDataBuild.lean`. The differentiated
   tests use H² continuity and the forcing representatives
   in `jetSlices` (constructed in `HighProductsBuild.lean`). The time test uses a continuous forcing bound,
   its initial control and initial H³ norm at most ν. This is the
   smaller range needed here within Proposition 4.5.
   `AdvectiveDataBuild.lean` uses `jetSlices` and projection onto the
   closure of the gradients to bound the time derivatives in terms of the
   velocity, its derivatives and the forcing. `Section5Hierarchy.lean`
   combines these inequalities with the lower-order bounds to obtain the
   powers in (4.11)–(4.12) of Lemma 4.4. For (4.11) Lean uses a joint
   radial-axial L² norm. The printed sum is between that norm and √2
   times that norm.
   `PipeSobolevLinf.lean` proves the pointwise H² bound on the fundamental
   cell for periodic fields smooth on the closed pipe. The proof applies
   it at positive times and passes the forcing estimate to zero by continuity.

   `PipeNeumannBochner.lean` gives the pipe Neumann Bochner identity.
   In `NeumannRegularity.lean` the modified Bessel construction solves the
   Neumann problem on one mode with nonzero axial frequency and a smooth
   radial source compactly supported in (0,1). Density and duality give
   the pressure interpolation needed from Lemma 4.2 for smooth periodic
   fluctuations of zero axial mean
   (`stokes_pressure_interpolation`, `‖q‖ ≤ (5 + 4 L_z) ‖∇w‖^{1/2} ‖w‖_{H²}^{1/2}`).
   In `StokesDataBuild.lean`, Lean derives the slicewise Stokes elliptic
   H² estimate from `LinearInputs.stokes_spectrum` and proves both the H³
   (`stokes_energy_H3_direct`) and H¹ (`stokes_energy_H1_direct`) Level 2
   Stokes energy inequalities directly, eliminating `StokesData` and the
   pointwise `H¹` fluctuation assumptions from both `HighInputs` and
   `LowInputs`. The H³ proof derives the H² supremum in time by testing the
   stationary equation against the projected negative Laplacian, and
   derives the 3D stationary pipe Stokes H³ estimate (`HighPipeStokesGen.lean`,
   `HighPipeStokesH3.lean`) from axial differentiation, infinitesimal
   rotation, and the weighted disk Hessian identity (`HighDiskH3.lean`).
   It derives the velocity Agmon estimate as well as the non-zero-wall
   3D L⁴ and L∞ derivative interpolation bounds (`HighPipeInterp.lean`)
   and H³ time-interpolation majorants (`HighH3Signals.lean`).

   In the application of Proposition D.1, Lean uses the **full** initial
   H¹ norm in Y, together with the L² forcing norm. The printed estimate
   uses the initial fluctuation alone. The full-data version suffices for
   Theorem 1.3. In the Level 1 estimate, Y multiplies the velocity norm.
   `build_forced_orbit` takes an L² representative of the force and the
   static L² resolvent bounds. It joins the fluctuation at T to a homogeneous
   orbit from `LinearInputs.orbit_exists`. The improved rate in `faster_rate`
   exceeds μ by `rateStep`, making the weighted tail square-integrable.
   Lean applies a linear ramp on the first unit interval and proves the
   transformed equation for almost every frequency.

   The proof of Lemma 5.2 takes an interior limit at the wall.
   Periodicity cancels the axial velocity and pressure derivatives in the
   averaged equation. No slip then forces the axial Laplacian trace to
   vanish. Lean differentiates the mean in time and twice in space,
   proves the Laplacian identity and obtains continuity at the wall from
   smoothness on the closed pipe. For both disk equations Lean shows
   that the two mixed advections average to zero. It derives the
   weighted equations and their time or spatial derivatives on each
   subinterval specified by `diskLaw`. This identifies the rate, diffusion,
   mean, source and combined remaining terms. For the differentiated roll
   the grouping assigns the weight correction to the source. In Theorem 1.2,
   `HighTimeDeriv.lean` establishes unconditional L∞(0,T;L²) and L²(0,T;H¹)
   regularity of `∂_t u`, `∂_t v`, and the weighted roll time derivative
   `∂_t w_h` (with its `t → 0⁺` bound), together with L²(0,T;H¹) regularity
   of the streak time derivative `∂_t u_{0,z}`, directly from `LocalTheory`
   H² continuity and time-differentiated energy testing. `HighDiskH3.lean` proves the boundary-free weighted disk Hessian
   identity, the 2D scalar streak H³ bound `‖Z‖_{H³} ≤ 60 ‖∇ΔZ‖₂`, and the
   2D stationary disk Stokes H³ estimate. `HighDiskTests.lean` constructs
   both higher `DiskTests` instances (`.rollTime` and `.streakGradient`)
   with physical energies `U₀`, `E0h_dt`, and `E0z2`. `HighDiskElliptic.lean`
   builds the stationary disk `EllipticTest DiskSlice` and `EllipticTest DiskFirst`
   witnesses and the full three-entry `StreakRate` witness (value and both
   horizontal derivatives, measuring L² in time and H¹ on the disk).
   `HighProductsBuild.lean` constructs all `TimeL2` jet representatives and
   proves every spatial Leibniz/Hölder and time-derivative estimate in
   `UpperProducts`. `HighIntervalBuild.lean` combines these modules into
   `high_interval_build`, discharging the entire `HighInterval` predicate
   directly from `LinearInputs` and `LocalTheory`.
   For H¹ data, `LowProductsBuild.lean` constructs the three products in
   `ProductSlices` and the spatial estimates in `LowSpatial`. The proof
   obtains the L⁶, L³ and supremum estimates on the periodic pipe,
   proves axial orthogonality by Fubini and cancels mean self-advection.
   Hölder's inequality and integration in time then bound the projected
   forcing by the three products.

   In the H¹ argument, `disk_H1_dissipation` tests the two mean equations
   at each positive time. It pairs the roll with the projected negative
   Laplacian and the streak with the scalar negative Laplacian.
   Orthogonality removes the pressure. A lift to a nonzero pipe frequency
   gives the disk Stokes bound from `LinearInputs.stokes_spectrum`.
   The small roll norm lets the dissipation absorb both transport terms.
   Integration up to each endpoint and continuity at zero yield the
   weighted energy bounds. The proof constructs these estimates directly
   without assuming `DiskTests` for Theorem 1.3.

   For Theorem 1.2, Lean derives the continuity of the time signals,
   the initial roll bound, the comparisons for the full H¹ and supremum
   norms, the stationary pipe and disk H³ elliptic estimates, the
   higher disk energy tests, the streak rate bounds, and the full
   `UpperProducts` spatial and time-derivative estimates on physical
   quantities (`HighIntervalBuild.lean`), with `HighDiskSup.lean`
   proving the disk embedding applied to the mean components.

- **Further omissions** include Table 1 (literature comparison), Remarks 1.6 and 1.7 (scope and comparison of the thresholds), the non-axisymmetric part of Remark A.5 on auxiliary equations with a frozen potential and the misprints discussed in Remark B.3(a).

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for a detailed guide to the files, definitions, inputs, and verification runs, and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the theorem-to-declaration map.

## How to Verify

Install [elan](https://github.com/leanprover/elan) (which selects Lean `v4.35.0` from `lean-toolchain`), then run the following command from `lean/`.

```bash
lake build PipePoiseuille RegistrySolution RegistryChallenge && lake env lean PrintAxioms.lean
```

The build should report `Build completed successfully`. For each compared theorem, Lean prints the signature and the three standard kernel axioms. The input records appear in the signatures and do not count as kernel axioms.

The three `sorry` placeholders in `RegistryChallenge.lean` mark comparison targets. The solution imports the proof library separately. Comparator needs the bundled `nanoda_bin` on the search path and a local package directory. From `lean/`, select the toolchain's binaries, confirm that the checker is available and run the comparison.

```bash
export PATH="$(lean --print-prefix)/bin:$PATH"
command -v nanoda_bin && lake --no-cache comparator --config=comparator.json
```

The expected final message is `Your solution is okay!`.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [../LICENSE](../LICENSE).
