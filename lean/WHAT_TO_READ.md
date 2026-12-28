# Reading the Lean 4 proofs of Hagen–Poiseuille stability

The proof files cover Theorems 1.1–1.3. The references to three main theorems in the source files refer to the earlier edition. Theorems 1.4 and 1.5 and their proofs in Appendix E of version 4 are outside this formalization.

Start with the three compared theorems in [PipePoiseuille/Paper/Statements.lean](PipePoiseuille/Paper/Statements.lean) and the definitions of their hypotheses in [RegistryDefs.lean](PipePoiseuille/Defs/RegistryDefs.lean). [RegistryChallenge.lean](RegistryChallenge.lean) gives the definitions and comparison targets together. The numbering below follows the printed paper, including Appendices A–D. Lean declaration names retain their own numbering. References prefixed by CWZ refer to the 2023 paper by Chen, Wei and Zhang, reference [8] in version 4.

| Paper result and Lean name | Main argument in `PipePoiseuille/Proofs/` | Hypotheses and scope |
| --- | --- | --- |
| Theorem 1.1 · `theorem_1_1` | [Theorem11Main.lean](PipePoiseuille/Proofs/Theorem11Main.lean) · `theorem_1_1_at_cStar` | Lean proves the resolvent and semigroup bounds given `CWZ2023Inputs` and `LinearInputs`. |
| Theorem 1.2 · `theorem_1_2` | [Theorem12.lean](PipePoiseuille/Proofs/Theorem12.lean) · `theorem_1_2_proof` | `CWZ2023Inputs` and `HighInputs` (which extends only `LinearInputs` and `LocalTheory`) suffice for the H³ argument at `135/32`. Lean derives all higher-order elliptic, interpolation, disk, streak-rate, and product estimates directly via `high_interval_build`. |
| Theorem 1.3 · `theorem_1_3` | [Theorem13.lean](PipePoiseuille/Proofs/Theorem13.lean) · `theorem_1_3_proof` | `CWZ2023Inputs` and `LowInputs` suffice for the H¹ argument at `45/8`. Lean derives the product and disk estimates. |

The background records are arguments to the theorems. Their construction and the justification of their precise ranges, regularity and common constants from the cited results remain open in Lean. The [claim map](CLAIM_MAP.tsv) gives further declaration names. A supporting lemma may prove only a reduction or an inequality used in the paper.

## Background hypotheses

### Radial estimates

`CWZ2023Inputs` specifies constants and estimates for real axial frequencies `l ≠ 0`. The radial L² measure is `r dr`. `IsRadialStrongZero` requires a profile vanishing at the axis, C¹ on the closed interval with two-sided derivatives at the endpoints, and C² in the interior. The wall value is specified separately.

- For `n ≠ 0`, `prop_4_2` supplies the artificial Dirichlet estimate for the coupled system and an upper bound on the wall derivative. `auxiliary_estimates` gives injectivity for zero trace and, for unit trace, an L² upper bound and a wall derivative lower bound under `WallRegime`. `lemma_6_1_prop_6_1` supplies integrability and bounds for the two comparison forces and the coupled wall lower bound. These are the inputs from CWZ Sections 4–6 for Proposition B.1.
- For `n = 0`, `meridional_estimates` gives CWZ Proposition 7.1 for the complex parameter in the range used below. For zero boundary values it controls the radial L² norm and the integral of `r² |J₁|` against `dr`, with a constant `K ≤ frozenC`. `harmonic_profile` gives the normalized, monotone harmonic test of CWZ Remark 9.2 with `r^(1+|l|) ≤ J(r) ≤ r`.
- In `largeWallCase`, `frozen_profile` gives the CWZ Lemma 7.1 estimates for a normalized solution of the frozen problem. The estimates bound the profile and its product with `1 − r²` in radial L² and give a lower bound on the wall derivative of its elliptic primitive.
- `airy_profile` supplies the normalized Airy solution and a primitive when `ν ≤ |l|` and `airyWallCase` holds. The input from CWZ Lemmas 9.8–9.9 includes the differential equation, bounds on the solution, its derivative and its product with `(1 − r)²`, exponential decay of the primitive relative to its wall value and a lower bound on that value.
- `small_cases`, `wall_constants`, `frozen_square`, `frozen_small` and `airy_small` impose the size and compatibility conditions on the constants. The [wall argument](#axisymmetric-wall-estimate) derives the lower bound (B.7) from these inputs.

### Linear theory on the pipe

`LinearInputs` fixes `C_pde ≥ 6400` for the period `Lz`. Its Stokes and orbit existence hypotheses apply at every positive viscosity. The state space H consists of solenoidal complex L² velocities of zero axial mean.

Throughout, `IsSolenoidalPipeC` and `IsSolenoidalPipeR` test orthogonality against the gradients of smooth periodic potentials. For the H¹ no-slip condition, `InH10Pipe` separately asks for approximation by smooth periodic fields vanishing near the wall, without a divergence constraint on the approximants. The equivalence to the closures of smooth compactly supported divergence-free fields used in Section 1.2 is outside Lean. In `StateSpace.lean`, `state_iff` identifies the zero-mean orthogonal subspace with `InHPipeC`.

- `lambda1_disk_gt` assumes the first Dirichlet eigenvalue of the disk exceeds 5.78. This gives the strict upper bound on `c₀` in both nonlinear theorems.
- `stokes_at_two` supplies a shifted Stokes solution at shift 2 for every L² forcing of zero axial mean, including nonsolenoidal forcing. `ShiftedStokes` requires an H² velocity in H with a continuous periodic no-slip representative and a periodic H¹ pressure.
- `stokes_spectrum` supplies a shifted Stokes solution for data in H when `Re s ≥ 1`. `StokesExpansion` gives positive numbers, the coefficient equations, L² norm identities and weighted sums controlling H¹ and H² with a common constant `K` satisfying `4 K² ≤ C_pde`. The numbers and coefficients may vary with the datum, shift and viscosity. No condition identifies them with the eigenvalues and coordinates of a fixed basis. The proof constructs the joint basis used for the heat flow separately.
- `orbit_exists` supplies an `IsSemigroupSol` for every initial velocity in H. It is L²-continuous down to zero. At each positive time it belongs to the operator domain and solves the linear equation with a strong L² time derivative in H and a periodic H¹ pressure. Lean derives uniqueness, the semigroup law and decay.
- `smooth_extension` gives a globally smooth periodic extension of the resolvent velocity from the closed pipe and a smooth periodic pressure solving the equation for smooth periodic forcing. For each L² forcing of zero axial mean, `smooth_dense` supplies smooth periodic approximants of zero axial mean converging in L² and also in H¹ or H² when the forcing belongs to those spaces.

### Local nonlinear theory

`LowInputs` and `HighInputs` each combine `LinearInputs` and `LocalTheory` without further fields. `LocalTheory` fixes `0 < c_ns ≤ 1` and assumes the following in `ns_local_wellposedness` for each positive viscosity.

- Every solenoidal no-slip H¹ datum admits a global strong solution or a strong solution on `[0, Tmax)` with unbounded H¹ norm. `IsStrongPertNSSolOn` includes the initial trace, H¹ continuity and square-integrable H² norm on every shorter interval starting at zero.
- At positive times the velocity is jointly smooth in time and space up to the wall and belongs to H² and H³ on each slice. Pressure is spatially smooth up to the wall on each slice. Both are periodic. Velocity vanishes at the wall and the equation and divergence constraint hold pointwise in the interior.
- For H³ data, the record also gives H² membership and continuity through time zero and square-integrable H³ norm on each shorter interval. Theorem 1.3 uses the existence alternative and uniqueness with the regularity in `IsStrongPertNSSolOn`. Theorem 1.2 also uses this H³-data clause.
- Uniqueness compares a strong solution with any `StrongCompetitor` for the same data, at each time almost everywhere in space. The competitor may satisfy `IsStrongPertNSSolOn` or `SobolevStrongOn`. The latter requires solenoidal no-slip velocities continuous in H¹, square-integrable H² norm on `(0,T)`, an L² time derivative representing the increments and the equation almost everywhere with an H¹ pressure on almost every slice. The conclusion concerns velocity alone.

## Higher-order interval estimates (proved in Lean)

All higher-order estimates formerly packaged in `HighInterval` (now an internal definition in [Basic.lean](PipePoiseuille/Defs/Basic.lean)) are proved directly from `LinearInputs` and `LocalTheory` in `high_interval_build` ([HighIntervalBuild.lean](PipePoiseuille/Proofs/HighIntervalBuild.lean)):

- **Time-derivative regularity (`HighTimeDeriv.lean`).** Testing the PDE and its time derivative against `∂_t u` using `LocalTheory` H² continuity gives unconditional `L∞(0,T;L²) ∩ L²(0,T;H¹)` regularity of `∂_t u`, `∂_t v`, and `∂_t w_h` (where `w_h = e^{c₀ ν t} u_{0,h}`), `L²(0,T;H¹)` regularity of `∂_t u_{0,z}`, and the initial upper bound for `‖∂_t w_h(t)‖₂` as `t → 0⁺`.
- **Non-zero-wall 3D pipe interpolation (`HighPipeInterp.lean`, `HighH3Signals.lean`).** Slicewise 2D Ladyzhenskaya plus 1D FTC gives the 3D `L⁴` Gagliardo–Nirenberg inequality without zero wall trace; a 2nd-order Taylor average on the convex fundamental cell gives the 3D `L∞` Agmon inequality without zero wall trace. `HighH3Signals.lean` builds the `TimeL2` H³ interpolation majorants `g, j, w, k`.
- **2D disk and 3D pipe H³ elliptic regularity (`HighDiskH3.lean`, `HighPipeStokesGen.lean`, `HighPipeStokesH3.lean`).** A global Cartesian divergence-theorem identity with weight `1 − r²` plus angular derivative `L = x₀ ∂₁ − x₁ ∂₀` proves `‖D²_h g‖_{L²(D)} ≤ 10 (‖Δ_h g‖₂ + ‖∇_h(Lg)‖₂ + ‖∇_h g‖₂)` with no boundary conditions. This immediately yields the 2D scalar streak H³ bound (`‖Z‖_{H³} ≤ 60 ‖∇ΔZ‖₂`), the 2D stationary disk Stokes H³ estimate, and (combining `∂_z` and rotational invariance in `HighPipeStokesGen.lean`) the 3D stationary pipe Stokes H³ estimate and `EllipticTest PipeFirst`.
- **Higher disk energy tests, disk elliptic tests, and streak rate (`HighDiskTests.lean`, `HighDiskElliptic.lean`).** `HighDiskTests.lean` builds the `.rollTime` and `.streakGradient` `DiskTests` witnesses directly on physical energies `U₀`, `E0h_dt`, and `E0z2`. `HighDiskElliptic.lean` constructs `EllipticTest DiskSlice`, `EllipticTest DiskFirst`, and the three-entry `StreakRate` (`L²(0,T;H¹(D))`).
- **Higher nonlinear products (`HighProductsBuild.lean`).** Constructs `p, q, s, F : TimeL2 (PipeJet Lz)` and `dp, dq, ds, dF : TimeL2 (PipeSlice Lz)` satisfying `jetSlices` and all spatial Leibniz/Hölder and time-derivative bounds of `UpperProducts`.

## Where to read the proofs

The comments on the main theorems name their input records. File headings and comments on supporting results summarize the argument and may omit hypotheses. The Lean statement below each comment gives the precise conditions.

`PipePoiseuille/Defs/All.lean` collects the definitions. `Basic.lean`, `Testing.lean`, `Dynamics.lean` and `Energy.lean` describe the modes, tests, trajectories and energy data. `Disk.lean` defines `ProductSlices`, `PhysicalLow` and `LowSpatial`. `Linear.lean`, `Products.lean`, `UpperFields.lean`, `Representatives.lean`, `Semigroup.lean` and `Dissipation.lean` in that directory collect imports. Unqualified proof filenames below are relative to [PipePoiseuille/Proofs](PipePoiseuille/Proofs).

### Modes and radial equations

- `ModeTypes.lean`, `LinearFacts.lean` and `DerivedModes.lean` — The component equations and the vectors of the energy test, their construction from the pipe equation, and the estimates used in Theorem 1.1.
- `CylMeasure.lean`, `CylParseval.lean`, `ModeAverage.lean`, `ModeCircular.lean`, `ModeOperator.lean` and `ModeWeak.lean` — Averaging over rotations and axial shifts is the projection onto one frequency. Parseval, the adjoint, the shift of the angular index under circular derivatives, and weak derivatives of averages.
- `ModeFrame.lean`, `ModeVector.lean`, `ModeSobolev.lean`, `ModeAxial.lean` and `ModeDensity.lean` — The same for vectors, gradients and Hessians in a circular frame. The modal H¹ and H² norms are the corresponding pipe norms of the projected field divided by √(2π Lz). Parseval sums, axial derivatives and convergence of the modal norms.
- `ModeProject.lean`, `ModeResolvent.lean`, `ModeStokes.lean`, `ModeMultiply.lean`, `ModeBounds.lean` and `ModePhysical.lean` — The projection maps resolvent and Stokes solutions to solutions. For data in one mode the Stokes solution lies in the same mode. Lean rescales the scalar identities for that datum and derives multiplier bounds and a modal energy test.
- `ModeLine.lean`, `ModeRadial.lean`, `ModeMajorant.lean`, `ModeSystem.lean` and `SmoothModes.lean` — For smooth forcing, restriction to a line through the axis gives the regularity used from Lemma 2.2, the component equations used in Proposition 2.3 with the original forcing and bounds on derivatives of the force.
- `ModalTesting.lean` and `Section2Algebra.lean` — The momentum test gives the frequency bound (2.5) of Lemma 2.1 for nonzero axial frequency. This does not include the separate no-slip bound with λ₁(D) + l². The algebra file also treats radial Cauchy–Schwarz, the drift and coercivity estimates of Lemma A.1(2), the angular cancellation and velocity recovery in Proposition 2.4 (`n ≠ 0`) and recovery in Proposition 2.5 (`n = 0`).
- `RadialFactor.lean`, `RadialLinear.lean`, `ModalMomentum.lean` and `PressureElimination.lean` — The differential factorization from Lemma A.1(1) leads to the pressure-eliminated equations. The integrated identity for general test pairs remains open in Lean.
- `AxisMomentum.lean` and `ForceDerivatives.lean` — The meridional curl equation and local estimates in terms of the original force, given bounds on the individual derivatives of the force.
- `ProfileBounds.lean`, `PhysicalWall.lean` and `RadialGreen.lean` — The wall values follow from no slip, and the derivative traces from interior limits. Integration by parts gives the radial energies and the estimate for the axial component.

### Radial solvability in Appendix A

- `ComplexLaxMilgram.lean` and `Section2Fredholm.lean` — Complex Lax–Milgram gives the abstract compact inverse of Lemma A.2 given a compact embedding and a bounded coercive form. The triangular and scalar reductions for Theorem A.3 and Proposition A.4 take the operators, compactness, injectivity and a Fredholm alternative as hypotheses.
- `Volterra.lean`, `RadialPower.lean` and `RadialIVP.lean` — A weighted contraction constructs regular solutions with prescribed leading coefficient at the axis.
- `RadialBoundary.lean` and `RadialKernel.lean` — A finite-dimensional argument reduces wall solvability to uniqueness. A monotone flux pairing proves uniqueness for the scalar drift Laplacian.
- `AuxiliaryBoundary.lean` and `CoupledBoundary.lean` — The radial estimates give injectivity for the auxiliary, meridional and coupled boundary problems. The proof constructs the normalized profiles needed for physical forcing. The general Dirichlet theory for arbitrary radial L² data, the non-axisymmetric frozen problem of Remark A.5 and the disk-lifted density transfer of Appendix B remain open in Lean.
- `RadialCorrector.lean` — Subtracting the normalized boundary profiles constructs solutions with zero trace for the given physical forcing. The proof also derives the equations for the difference of the two boundary correctors.

### Axisymmetric wall estimate

Read [AiryRecovery.lean](PipePoiseuille/Proofs/AiryRecovery.lean) for `CWZ2023Inputs.prop_7_1_7_2`. This theorem **derives** the wall lower bound `‖deriv W2b 1‖ ≥ 1 / (C_cwz · cwzATilde l ν lam)` of Proposition B.2(ii), equation (B.7), on the corrected range of Remark B.3(b). For `l ≠ 0` it uses `0 < ν < c9 min(|l|,1)` and `l Im λ ≤ min(c7,c8) √|ν l|`, the common range for the error estimate and the wall argument. The proof does not assume CWZ Proposition 7.2.

1. `AirySplit.lean` proves `wall_regimes` by splitting at `|ν/l|^(1/3) B_m = 1/c`, where `B_m` is `wallScale`. Equality belongs to the large regime. Below this threshold the Airy argument bounds hold without a lower bound on `l Im λ`. The axisymmetric choice is `m = 1`. For `m = |n|` with `n ≠ 0`, `wall_cover` in `AiryRecovery.lean` supplies `WallRegime` to the assumed auxiliary estimates in `CWZ2023Inputs.prop_5_1_5_2_5_6`.
2. `HarmonicTest.lean` expresses the wall derivative as the integral of the vorticity profile against `r J(r)`. In the large regime, `FrozenExistence.lean` proves `frozen_existence` for the axisymmetric part of Remark A.5. The construction gives the normalized frozen solution and its zero-trace elliptic primitive before applying CWZ Lemma 7.1. `AiryFrozen.lean` derives the residual from the frozen equation and bounds the error in the harmonic moment.
3. In the complementary regime, `AiryResidual.lean` constructs the regular comparison profile `r² w(r)` from the normalized Airy solution and bounds its residual by `32 airyC ν^(5/6) |l|^(1/6)`. `AiryMoment.lean` uses the primitive and the bounds on `J` to prove a lower bound on the harmonic moment.
4. `AiryRecovery.lean` subtracts each comparison profile and applies the zero-boundary estimate (B.6) to control the L² error and its weighted integral. `AiryAbsorb.lean` absorbs the moment error in both regimes. The result gives the wall lower bound and the two profile decompositions used for Proposition 3.4.

### Theorem 1.1 from the modes to the semigroup

- `Section3Core.lean` — The constants and parameter inequalities of (B.8) and the algebra of the boundary-corrector bound in Lemma 3.2.
- `Theorem11.lean` — `lemma_3_4_spectral_margin` proves the kernel statement used from Lemma 3.1 on `Re s ≥ −2μ`. `prop_2_4_local_forcing_bound` bounds the pair of local expressions in the original forcing f by `4 C_pde` times its modal H² norm. This supplies the estimate in f used from Proposition 2.3. The identification with the expressions in the Leray projection and the second bound in (2.16) for the same pair remain open. The file treats smooth low modes in both symmetry classes.
- `Section3Uniform.lean` — The four-term multiplier bound with cancellation of `|λ|^(1/4)` in Proposition 3.3, the axisymmetric cancellation in Proposition 3.4 and the first two frequency regimes in Theorem 3.5.
- `Section3Bridge.lean` — Bilinear decay in the mode indices, scaling of infinite sums and the semigroup decay algebra of Theorem 3.6.
- `PeriodicTests.lean`, `WeakLinearity.lean`, `SolenoidalMix.lean`, `TestDerivatives.lean`, `DomainMix.lean` and `ResolventMix.lean` — Extend compactly supported tests periodically, prove uniqueness of weak derivatives and preserve the no-slip trace, weak equation and zero axial mean under linear combinations.
- `BilinearTest.lean`, `WeakPressure.lean`, `WeakDiffusion.lean` and `WeakGreen.lean` — Weak integration by parts and the three physical energy identities. The pressure test first proves weak divergence zero and then treats general H¹ pressures.
- `MeanFreeSpace.lean`, `CoerciveResolvent.lean`, `PipeDrift.lean`, `DriftBound.lean` and `DriftContinuation.lean` — Starting from `LinearInputs.stokes_at_two`, add the transport and lift terms by contraction on the forcing. The estimate at two holds uniformly as their coefficient increases from zero to one.
- `SegmentGradient.lean`, `CellOscillation.lean`, `CellVariance.lean`, `PipeGrid.lean`, `CellSamples.lean` and `SmoothCompact.lean` — On convex cells in the fundamental cylinder, bound the variance by 12 times the diameter squared times the gradient energy. The normalized cell integrals place the smooth H¹ ball within arbitrary L² accuracy of a bounded finite-dimensional set.
- `PipeRellich.lean`, `CompactStep.lean`, `StaticInverse.lean` and `PhysicalFredholm.lean` — Extend the compactness result by no-slip approximation and apply it to the solution map T at two. The nullspace hypothesis rules out eigenvalue one of (2 − s)T. Mathlib's Fredholm alternative then yields a bounded inverse at s for zero-mean data.
- `WeakRepresentatives.lean` and `PositiveParameter.lean` — Almost-everywhere equality preserves weak derivatives. The shift to parameter two and the energy estimate there extend uniqueness to `SobolevResolvent` competitors.
- `ComponentBound.lean` — For a velocity in H, Parseval bounds each component of a mode by the pipe L² norm divided by `√(2π Lz)`.
- `ModalDensity.lean` — Smooth approximation of the forcing, the Fredholm inverse and continuity of each component projection give the bounds for rough data from the smooth case.
- `StokesSpectral.lean` — For Theorem 3.6(i), sum the Stokes coefficient estimates and construct the corrected forcing on each low mode using the axial frequency and the multipliers from `ModeBounds.lean`.
- `OrbitTransfer.lean`, `OrbitEquation.lean`, `OrbitDifference.lean` and `OrbitGrowth.lean` — Derive the energy derivative from strong difference quotients and the PDE. Subtraction and growth give uniqueness.
- `IntegralFourier.lean`, `WeightedTime.lean`, `RampFTC.lean` and `GraphTransfer.lean` — The integral Fourier transform agrees almost everywhere with the L² transform. Integrate the weighted derivative on either side of time one, after passing to the quotient by the closure of the static graph. The two norm inequalities pass to the limit.
- `CylindricalMaps.lean`, `PipeGraph.lean`, `OrbitBounds.lean`, `TimeImprovement.lean`, `OrbitIteration.lean` and `FourierEnergy.lean` — Theorem 3.6(ii). The short-time bound starts an iteration of exponential weights. The full velocity estimate gives a fixed gain by restarting the orbit. The final step also uses both component estimates.
- `StateSpace.lean`, `StrongOrbits.lean`, `OrbitLaplace.lean`, `LaplaceLinear.lean`, `Generator.lean`, `GeneratorDomain.lean`, `ProjectedResolvent.lean` and `OrbitOperators.lean` — Construct the strongly continuous semigroup and identify its generator by the right derivative at zero. The range of its Laplace transform equals the intersection of H with `InDomainLnu`. Orthogonally projecting a physical forcing onto H leaves the velocity unchanged.
- `OrbitWork.lean`, `TimeBalance.lean` and `Dissipation.lean` — Integrate the kinetic identity through the initial time by using the sign of the dissipation. Bound the total weighted gradient energy as specified in `Defs/RegistryDefs.lean`.
- `Theorem11Main.lean` — `theorem_1_1_at_cStar` combines the three regimes by Parseval and applies the one-step Stokes construction. `theorem_1_1_proof` packages the resolvent and orbit estimates. The compared `theorem_1_1` in [Statements.lean](PipePoiseuille/Paper/Statements.lean) uses `theorem_1_1_at_cStar` directly and adds Sobolev and orbit uniqueness, `SemigroupBound` and `DissipationBound`.

### Time estimates and energy tests

- `ExponentAudit.lean` and `Section4And5Core.lean` — Rational exponent identities, real-power comparisons, weighted Young inequalities, the coupled continuity bootstrap on `[0, Tmax)` and its closure at both thresholds.
- `Section4Hierarchy.lean`, `Section5Hierarchy.lean` and `Section5Nonlinear.lean` — Quantitative deductions from the inequalities in Proposition 4.3, Lemma 4.4, Proposition 4.5, Theorem 4.6, Lemmas 5.1–5.2, Proposition 5.3 and Proposition D.1. In particular, `prop_4_7_H1_spacetime_derivation` concerns Proposition D.1.
- `FluctuationOrbit.lean` and `ForcedContinuation.lean` — Project the nonlinear solution and continue the trajectory after the forcing stops. `build_forced_response` uses `ProductSlices`, existence of a linear orbit and the resolvent estimates of Theorem 1.1(ii).
- `SourceFourier.lean` and `ForcedFourier.lean` — Cut off the trajectory, project the force and derive the resolvent equation at almost every temporal frequency.
- `ProjectedDerivatives.lean` and `ProjectedEquation.lean` — Commute the axial projection with the spatial derivatives and time derivative to obtain the weighted equation.
- `SlabEquation.lean` — Restrict that equation to a subinterval, including its axial and time derivatives. The inputs identify the test vectors with the physical fields there.
- `DirectionalFlow.lean`, `SlabIntegrals.lean` and `KineticEquation.lean` — Commute the derivatives of the tested fields. Integrate on each positive interval to derive kinetic endpoint terms and transport cancellation.
- `PipeSections.lean`, `PipeGreenFormula.lean`, `TestedSpatial.lean` and `SlabGreen.lean` — Integration by parts on chords and axial periods. Apply the result on time subintervals to the physical velocity and its derivatives.
- `KineticSlabs.lean` and `KineticDataBuild.lean` — Construct the `KineticData` used for the fluctuation in both arguments and its axial and time derivatives in the H³ argument. Given the forcing representatives and initial estimates, `build_kinetic_data_time` also gives boundedness of the L² norm of `∂t v` on `(0,T)` and square integrability of its gradient.
- `LiftPairing.lean` and `AxialPairing.lean` — Bound the lift work by a modal sum for H³ data and by component norms for H¹ data. The differentiated tests use the axial and time lift identities.
- `KineticEnergy.lean` — Test on each interval, insert the bound for the work of the lift term (including `time_lift` for `∂_t`), then pass to the initial time.
- `ShearFlux.lean` and `StokesFields.lean` — Derive the integrated shear identity for representatives satisfying `StokesBounds`.
- `TransportPressure.lean` and `DriftFields.lean` — Integrate the transport and lift divergence against pressure, prove the 1D axial Poincaré pairing `|⟨N, Q⟩| ≤ L_z ‖N‖ ‖∇Q‖`, and construct the explicit radial-axial contraction `slabRZ`.
- `PipeNeumannBochner.lean` and `NeumannRegularity.lean` — The Neumann Bochner identity, the modified Bessel solution for one mode with nonzero axial frequency and smooth radial source compactly supported in (0,1), and a density and duality argument lead to `stokes_pressure_interpolation` for Lemma 4.2.
- `StokesDataBuild.lean` — `stokes_elliptic_H2` supplies the stationary comparison for fluctuations. `stokes_energy_H3_direct` gives the Level 2 inequality used in Proposition 4.3 (4.10). `stokes_energy_H1_direct` gives the intermediate bound used in the full-data version of Proposition D.1 (D.2). Both energy estimates control the H¹ supremum and H² dissipation of the fluctuation.
- `AdvectivePressure.lean` gives a conditional estimate. `AdvectiveDataBuild.lean` uses the gradient projection to bound the time derivative in terms of the velocity, derivatives and forcing. After the lower-order bounds are inserted, `Section5Hierarchy.lean` gives the viscosity powers of Lemma 4.4. In (4.11) the joint radial-axial L² norm used here and the printed sum agree up to a factor of √2.

### Theorem 1.3 and the basic disk estimates

- `ForcedPairing.lean` gives the energy inequality on the first unit interval. `ForcedCutoff.lean` compares the complex forcing norm with the real one. `ForcedFourier.lean` accounts for differentiating the ramp and `ForcedEnergy.lean` bounds its integrated cost.
- `ForcedEnergy.lean` and `ForcedTransfer.lean` — For Theorem 1.3 the argument of Proposition D.1 uses the full initial H¹ norm in Y, a weaker bound than the printed one using the fluctuation alone. Bound the first unit of time in eight subintervals, apply both L² resolvent estimates and Plancherel to the cutoff and restore the initial segment.
- `LowSobolev.lean`, `LowSobolevPart2.lean` and `LowAgmon.lean` prove the L⁶, L³ and L∞ bounds on the pipe. `LowProductsBuild.lean` constructs the forcing, the three product representatives and the spatial bounds from a strong solution and its energy norms.
- `AxialProjection.lean` and `ConvectionSplit.lean` — Volume decomposition, axial orthogonality, projection of mean self-advection and the three-product bound on the actual H¹ solution. `ProductSlices` specifies the L² representatives.
- `LowHolder.lean` and `MixedTime.lean` — The advection bound from Cauchy–Schwarz, spatial Hölder on the three physical products and their time integrals. `LowProductsBuild.lean` supplies the Sobolev and interpolation estimates used here.
- `DiskAnalysis.lean` and `DiskGrisvardL4.lean` give integration by parts, Poincaré, the scalar H² estimate and transport bounds. `DiskStokesRegularity.lean` removes the harmonic gradients from a divergence-free field. `DiskStokesLift.lean` derives the disk Stokes estimate by lifting to a nonzero pipe frequency.
- `Defs/Basic.lean` defines `zeroRollEnergy` as the square root of the squared weighted H¹ supremum plus `ν` times the squared weighted L² in time H² norm. `DiskEnergy.lean` proves continuity, initial control and the pointwise roll bound. It also defines `zeroStreakEnergy`. `DiskSource.lean` bounds the averaged force.
- `DiskMeanSlices.lean` gives the two weighted mean equations. `DiskDivCommute.lean` and `DiskScaling.lean` supply the divergence and scaling identities for the tests.
- `DiskTimeParts.lean` and `DiskRollTime.lean` integrate the time derivative against the negative Laplacian. `DiskSliceLoss.lean` proves the common absorption inequality. `DiskRollSlice.lean` and `DiskStreakSlice.lean` apply it to the projected vector and scalar equations.
- `DiskIntegrate.lean` and `DiskWeighted.lean` pass to the initial trace and control the supremum and dissipation. `DiskTestsBuild.lean` combines these estimates in `disk_H1_dissipation`. The H¹ proof goes directly from the two equations to the bounds, with the smallness condition supplied by the bootstrap argument.
- `Theorem13.lean` — `route1_step_on_interval` gives the estimates used to exclude the H¹ blow-up alternative. `theorem_1_3_proof` concludes global existence, velocity uniqueness and the four decay estimates.

### Theorem 1.2 and the estimates on each interval

**Heat subtraction and products**

- `StokesBasis.lean` constructs the compact self-adjoint Stokes inverse at 2 and a joint basis for the Stokes operator and axial derivative. `HeatFlow.lean` constructs the damped heat flow. Its `build_heat_response` uses the resolvent estimates of Theorem 1.1(ii) and the forcing representatives in `jetSlices`.
- `BilinearTime.lean` and `ModeSignal.lean` — Proposition 4.1 uses estimates at two independent temporal frequencies for each spatial mode. Each coefficient is a bounded map. Applying Plancherel twice and summing proves the transfer. The axial derivative uses Parseval's identity in space.
- `JetSpace.lean` and `HeatRemainder.lean` — Fields with their weak derivatives form a closed subspace, which the transform in time preserves. The difference of the forced trajectory and the heat flow starts at zero, and its transform solves the resolvent equation.
- `StokesHeat.lean`, `RestoreHeat.lean` and `HeatTransfer.lean` — The weighted heat integral, source estimate and restoration of the heat flow, including mixed terms. `transfer_H2` takes the constructed `HeatResponse`, a trivial kernel and the strengthened modal resolvent estimate.
- `HeatSlices.lean` — Compare the complex forcing to its real entries and restrict time norms to the original interval.
- `ForceJets.lean` — The classical derivatives of the projected convection up to order two are weak derivatives.
- `MeanSmooth.lean` and `HighSplit.lean` — Smoothness of parameter integrals and the physical self, streak and roll terms in the upper estimate.
- `JetProjection.lean` and `IntegratedProjection.lean` — Compare the projected nonlinear forcing with these terms in the thirteen spatial entries of H² and in its time derivative.
- `TimeMajorant.lean` and `UpperProducts.lean` — `upper_products` integrates the spatial product bounds packaged in `UpperProducts` (constructed in `HighProductsBuild.lean`). `mixed_product_rates` compares the powers of viscosity in the mixed terms of Proposition 5.3.

**Continuity, suprema and the mean equations**

- `HighJetTime.lean` identifies the running L² norms of the forcing jet and the time derivative of the forcing by restricting the representatives from longer intervals. Both norms are continuous and vanish at zero. `HighJetSup.lean` integrates the derivative of the spatial L² energy to extend the running essential supremum continuously to the initial time. Its initial value need not vanish. `HighSignals.lean` combines these facts into three continuous functions compatible with `HighInterval` for every `T`.
- `PipeSobolevLinf.lean` gives a pointwise estimate on the fundamental cell for periodic fields smooth on the closed pipe. It uses the H² norm at positive times and passes to zero by continuity for `initial_forcing_bound`. `InitialTrace.lean` uses the resulting quadratic bound on the initial forcing in `start_H3_bootstrap`.
- `HighContinuity.lean` transfers H² continuity to the weighted fluctuation norm and gives the H¹ decomposition. `HighStokesSup.lean` applies `high_stokes_slice` from `StokesDataBuild.lean` with the almost-everywhere forcing bound and the uniform L² bound on `∂t v`. Continuity extends the H² estimate to both endpoints. `HighAgmonSup.lean` bounds the fluctuation in space-time L∞ by the geometric mean of the H¹ and H² suprema times `√(agmonConst Lz)`.
- `HighDiskSup.lean` bounds point values of smooth fields by 100 times the disk H² norm. `HighPointwise.lean` combines the two means and the fluctuation and extends the L∞ estimate to the endpoints. `HighComparisons.lean` obtains the full velocity H¹ and L∞ estimates on `[0,T]`.
- `HighRoll.lean` derives `high_roll_bound` by testing the horizontal equation under the bootstrap smallness condition. The source bound uses the fluctuation supremum and its gradient in space-time L². `HighConstants.lean` defines `highRollCost`, `highCost` and `highSmall` so that both the direct roll test and the higher disk tests apply.
- `MeanDerivative.lean` — Differentiation under the integral in time and space from a local compactness bound on the derivatives.
- `MeanLaplacian.lean` and `WallContinuity.lean` — Commutation of the Laplacian with integration over the period and continuity of averaged fields on the closed disk.
- `MeanConvection.lean` and `MeanEquation.lean` — Derive the averaged nonlinear forcing and the weighted equations on the four types of disk test.
- `StreakWall.lean` proves `ZeroStreakTrace` by taking the interior equation to the wall. `StreakRate.lean` gives the differentiated identity for (5.9).
- `DiskDissipation.lean` derives the energy inequality from `DiskTests`. In `ZeroModes.lean`, `roll_and_streak_H3` combines the basic roll bound with the supplied higher disk tests to bound the auxiliary scalars `E0h_dt` and `E0z2`. Only the latter is required to control the weighted streak H² values. `EllipticBounds.lean` combines the terms in the pipe and disk elliptic tests and derives the streak rate estimate.

**Closing the H³ argument**

- `HighTimeDeriv.lean`, `HighPipeInterp.lean`, `HighH3Signals.lean`, `HighDiskH3.lean`, `HighPipeStokesGen.lean`, `HighPipeStokesH3.lean`, `HighDiskElliptic.lean`, `HighDiskTests.lean`, `HighProductsBuild.lean`, and `HighIntervalBuild.lean` construct all `HighInterval` witnesses directly from `LinearInputs` and `LocalTheory`.
- `HighEstimates.lean` assembles the continuous forcing norms, roll energy, supremum bounds and comparisons with the physical solution. [UpperInterval.lean](PipePoiseuille/Proofs/UpperInterval.lean) invokes `high_interval_build` in `route2_step_on_interval` and combines `high_interval_estimates` with the energy and nonlinear estimates.
- `Theorem12.lean` uses the coupled bootstrap to exclude finite-time H¹ blow-up. Given `CWZ2023Inputs` and `HighInputs` (`LinearInputs` and `LocalTheory`), it obtains global H² continuity, local L² in time H³ regularity, velocity uniqueness and the decay estimates (1.9)–(1.11). `DecayComparison.lean` bounds the first right-hand side of (1.11) by the expression with `2C`. The theorem also bounds the velocity directly by the threshold expression with `C`.

## Verification

[RegistrySolution.lean](RegistrySolution.lean) imports the library through `PipePoiseuille.lean`. The three `sorry` placeholders in `RegistryChallenge.lean` mark the comparison targets. The proof library declares no custom axioms. [comparator.json](comparator.json) names the three theorems and the permitted axioms. [PrintAxioms.lean](PrintAxioms.lean) requests their signatures and kernel axioms. The hypotheses passed as arguments are separate from that axiom report.

See the [build instructions](README.md#how-to-verify) for the Lean build and axiom checks. Comparator compares the proved declarations with the Lean targets. The independent checker nanoda checks the proof terms. Comparing the Lean statements with the paper requires a separate reading.
