# Claim: the lightest 0++ glueball mass does not depend on the probe

**Pairs with:** `GlueballMassInvariance.su3Wilson_glueballMass_probeInvariance`, in `GlueballMassInvariance.lean`.

The abstract, proved half of the same claim is `GlueballMassInvariance.extractedMass_independent_of_probe` (using `GlueballMassInvariance.Probe.tendsto_effectiveMass`).

## The claim

Fix an anisotropic lattice Yang–Mills ensemble in the setting of Shen, arXiv:2611.39042: the `SU(N)` Wilson measure with a coupling for each plaquette orientation, on a finite free-boundary box, or on the unique infinite-volume Gibbs measure when that measure exists. The physics target is `N = 3`.

For that *fixed* ensemble, the lightest `0++` glueball mass extracted from Euclidean correlators is the same for any two local gauge-invariant probe (or coarse-graining) operators that have nonzero overlap with the `0++` ground state. The extraction is the effective-mass limit

\[
m_{\mathrm{eff}}(t) = -\log\frac{C(t+1)}{C(t)},\qquad m = \lim_{t\to\infty} m_{\mathrm{eff}}(t).
\]

Any apparent shift between probes is estimator bias — finite-time excited-state contamination, or finite statistics — not a change in the physical gap.

This is the reframed **estimator-bias** version of the claim. It is **not** the original hypothesis that “observation renders the gap.”

## What the Lean file does and does not prove

In a finite-dimensional spectral model, a probe is a vector of nonnegative weights (squared overlaps) on a transfer-matrix energy spectrum. The correlator is \(C(t)=\sum_i a_i e^{-E_i t}\). `Probe.tendsto_effectiveMass` proves that \(m_{\mathrm{eff}}(t)\) tends to the smallest energy with positive weight. `extractedMass_independent_of_probe` then says that any two probes whose lightest contributing energy is the same `0++` ground-state energy \(\Delta\) have the same extracted-mass limit, namely \(\Delta\).

The paired declaration `su3Wilson_glueballMass_probeInvariance` is the same statement for a tagged, unconstructed `SU(3)` Wilson ensemble, now written as a *conditional* theorem: it takes `hShen : ShenGapHypotheses μ` as an assumed hypothesis and has no `sorry`. `Is0ppTransferSpectrum` is a definition used inside that packet (a finite `0++` spectrum, `Δ > 0`, and two probes with ground-state overlap). Once that packet is assumed, probe-independence is the proved lemma above. The packet is not formalized from, and not stated by, Shen. Mathlib does not contain the Wilson measure; Shen’s clustering theorems cover only a semi-strong anisotropic regime and are not used as a proof of the spectral hypotheses. Nothing is claimed about continuum Yang–Mills or the Millennium mass gap.

## Physics-flavored and philosophy-flavored

**Physics-flavored.** The transfer matrix of a reflection-positive lattice gauge theory; the decomposition of a correlator into overlaps and energies; the `0++` ground-state mass as the lightest contributing exponent; the effective-mass limit; and the reading of a finite-\(t\) or finite-sample shift as estimator bias. These are standard statements in lattice spectroscopy. They are what the Lean model encodes.

**Philosophy-flavored.** The reading of a “probe” or “coarse-graining operator” as “observation,” and the link from that reading back to the original hypothesis that observation renders the Yang–Mills gap. The formalization does not make that link. A probe here is only a vector with a stated overlap; it is not an act of measurement that could move the spectrum of a *fixed* ensemble.

## Companion lattice probe (not run)

A minimal numerical check, in the same physics spirit but **not** covered by Shen’s theorems, would be:

- **Ensemble.** Anisotropic `SU(3)` Wilson gauge theory, Morningstar–Peardon style, with bare anisotropy \(\xi = a_s/a_t > 1\), typically \(\xi \sim 3\)–\(5\). Spatial and temporal plaquette couplings are *both* of ordinary working-point size. That is not Shen’s regime: Theorems 1.1–1.2 and 6.1 of arXiv:2611.39042 require some orientation couplings to satisfy \(N^2\beta_r \le b_*\), and the explicit sufficient \(b_*\) is of order \(10^{-9}\) to \(10^{-11}\). The probe therefore tests the physics claim at a standard lattice point; it is not a numerical check of Shen’s theorems.
- **Probes.** Two distinct `0++` operator classes on the same ensemble: (A) plaquette-based (unsmeared or lightly smeared spatial plaquettes, vacuum subtracted); (B) APE-fuzzed, or otherwise smeared, Wilson-loop based operators in the same channel. A GEVP on a small basis in each class is the preferred extractor; a single-correlator effective mass is the fallback.
- **Pass criterion.** \(|m_A - m_B| \le\) the combined statistical and systematic error on the difference. Systematics to vary and report: effective-mass or GEVP fit window, number of states kept (excited-state contamination), scale setting (\(r_0\) or \(t_0\), and the conversion from temporal lattice units), and finite volume.
- **Feasibility on this machine.** The public `yangmills-fingerprint-pilot` is isotropic `SU(2)` Kennedy–Pendleton heatbath plus overrelaxation. There is no `SU(3)` heatbath or overrelaxation code in that pilot, and none on this box. Cabibbo–Marinari `SU(3)` updates, an anisotropic action, APE smearing, and a GEVP would have to be written. This is an 8-core CPU box with no GPU workflow in the pilot. After the code existed, a *smoke* ensemble (for example \(4^3\times 8\), a few dozen configurations) might run in minutes to a couple of hours and would not extract a trustworthy mass. A serious spectroscopy point (for example \(12^3\times 24\) or \(16^3\times 32\), \(\xi\sim 3\), thousands of configurations, smearing and GEVP) is a thousands-of-CPU-hour campaign, not a box job. No simulation was run for this claim file.
