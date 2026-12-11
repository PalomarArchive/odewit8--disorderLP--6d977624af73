# Disorder-induced traveling waves in the stochastic Kuramoto model

This Lean 4 project proves the long-time traveling-wave result of Eric Luçon and Christophe Poquet for finite symmetric disorder with positive weight in every frequency class. [Palomar statement](Challenge.lean) · [Lean proof](Solution.lean) · [Luçon–Poquet, Theorem 2.3](https://arxiv.org/abs/1505.00497v2)

## What the theorem says

Fix a coupling strength $K>1$, unit noise strength and sufficiently small disorder $\delta$. Fix an admissible sequence of frequency classes. If the classwise empirical measures at time zero converge in probability to an initial profile $p_0$ sufficiently close to the synchronized stationary manifold, then the empirical measures follow a rotating stationary profile on the $\sqrt N$ time scale.

More precisely, the proof chooses a phase $\theta_0$ from the initial profile. For every $\varepsilon>0$, the probability that the supremum of the weighted $H^{-1}$ error over $[C_0 N^{-1/2}\log N,t_f]$ is at least $\varepsilon$ tends to zero. At time $t$ this error compares the empirical measure at particle time $\sqrt N\,t$ with the profile at phase $\theta_0+b(\xi_N)t$. Here $t_f$ is fixed, and $\xi_N^k=\sqrt N(\lambda_N^k-\lambda^k)$ measures the excess or deficit of particles in each class. The proof constructs a linear drift $b$ and bounds its first-order approximation by

$$
\left|b(\xi)-\delta\sum_k\xi^k\omega^k\right|
\le C\delta^2\sum_k|\xi^k|,
\qquad \sum_k\xi^k=0.
$$

**Frequency classes.** The theorem requires $\lambda^k>0$ for every label $k=-d,\ldots,d$. In particular, the central class has frequency $\omega^0=0$ and positive probability $\lambda^0>0$. Positivity ensures that every class eventually contains particles in an admissible sequence, so its empirical average is defined. It also ensures that the weighted norm detects differences in every class. [Parameters and admissibility](KuramotoLean/Basic.lean)

A more general proof could index the frequencies by any finite set $I$ and require each frequency $\omega^i$ to have a reflected partner of equal weight at $-\omega^i$. Taking $I$ to be the support of the frequency law would retain positive weights for every listed class. For example, LP’s two-frequency law would have just the labels $-1$ and $+1$, each of weight $1/2$, and reflection would swap them. Extending the Lean proof to this choice of labels remains future work.

**Initial data and stationary profiles.** Lean allows an initial datum in the weighted Sobolev space and expresses nearness by the existence of a stationary profile within the stated radius. The profiles lie on a chosen positive self-consistent branch through the synchronized zero-disorder state. Global uniqueness of the positive fixed point at nonzero disorder, as described in §1.5 of the paper, remains open in this development.

**Particle systems.** At each size $N$, the theorem takes a system of independent real Brownian motions and lifted angle processes on a probability space. Noise and angles are measurable at each fixed time, the angle paths are continuous, the joint initial angles are independent of the driving noises, and the paths solve the integral equation almost surely. The proof constructs the filtration, the restarted systems and their stochastic estimates. [Particle system](KuramotoLean/Particles.lean) · [Stochastic inputs](KuramotoLean/MainTheorem.lean)

## Build and verification

Run the following commands in this directory. The toolchain file pins Lean to `v4.37.0-rc1`, and the Lake manifest pins Mathlib and its dependencies. The default target builds the proof library. [Toolchain](lean-toolchain) · [Lake manifest](lake-manifest.json)

```sh
lake build
lake env lean --stdin <<'LEAN'
import KuramotoLean
#check Kuramoto.main_theorem
#print axioms Kuramoto.main_theorem
LEAN
```

The theorem uses the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Palomar verification

The selected configuration is `comparator.json` in this directory. It compares a single declaration for Luçon–Poquet Theorem 2.3. The Challenge states the result using Mathlib and includes its deliberate proof placeholder. The Solution derives the same statement from the proof library.

```sh
lake build Challenge Solution
lake env lean --stdin <<'LEAN'
import Solution
#print axioms KuramotoLP.theorem_2_3
LEAN
```

For independent replay, run `./scripts/verify-palomar.sh` in a fresh checkout on Linux with bubblewrap installed. [Palomar submission guide](https://palomar-registry.org/how-to-submit)
