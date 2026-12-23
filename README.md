# Frobenius subspace theorem over finitely generated fields

Version 2.1.0 — December 22, 2026. Palomar submission layout.

## Registry submission

- The Challenge (`Challenge.lean`) imports only Mathlib. It defines the
  actual normalized places, inertia-degree weights, projective logarithmic
  height, proximity sum, and separating rational presentation. It contains
  exactly two intentional theorem-statement holes, as required by the
  Challenge/Solution workflow. Its auxiliary definitions and well-definedness
  proofs are concrete.
- `Solution.lean` proves exactly the same two statements, using the full
  development. The principal result is
  `PalomarFrobenius.finitelyGenerated_schmidt_subspace_theorem`,
  with `PalomarFrobenius.finite_of_fg_trdeg_zero` covering the finite case.
- The comparison configuration is `comparator.json`. Both declarations
  are selected; no definition holes are used.
- The Lean version is v4.35.0-rc2. Mathlib v4.35.0-rc2 is pinned at
  `065356127b1dc0016f66b7283ce0ce2c4055aa55`, and the manifest pins
  Mathlib's dependencies.
- Licence: Apache-2.0. See `formalization.yaml` for the provenance and
  AI-assisted development disclosure.

The standalone theorem uses a compatible separating presentation, whose
existence is proved, and quantifies over all marked places and independent
linear forms for its height. All constants defining orders and heights
are fixed concretely; the theorem does not assume an abstract height
system, Northcott, a p-basis, or local affine models. In degree zero the
field itself is finite, and there are no positive-height solutions for
the empty-place height.

The mathematical source is Jason P. Bell's manuscript *An effective
subspace theorem in positive characteristic and the rationality of
irrationality exponents*, dated 22 December 2026. This formalization
adapts its main scaled subspace theorem: it is noneffective and uses the
specific height induced by a separating presentation, not an arbitrary
prescribed projective model and ample polarization. Its bounds are
existential. The manuscript's irrationality-exponent results are not
claimed as formalized. No novelty or priority claim is made.

The mathematical proofs in the source manuscript were obtained by ChatGPT
(Astra) under Bell's direction. ChatGPT (Sol and coding agents) assisted
with exposition and generated and checked the Lean development and
registry wrapper. Bell posed the question and directed and maintains the
project. No independent human review of all the code is claimed.

## Local verification and rebuilding

All 60 proof modules were recompiled after porting to the Lean module system.
Both the independent Challenge and the Solution compiled and the two
selected Solution theorems reported only `propext`, `Classical.choice`
and `Quot.sound`. A separate local traversal of 30,250 reachable constants
found no signature or definition-value mismatches (this was not the
official Comparator run). Only the two intentional Challenge statements use
`sorry`. The default Lake targets include the full proof and Solution.
The Challenge can be checked separately.

To rebuild from a checkout with Lean installed via elan:

    lake exe cache get
    lake build
    lake build Challenge

The checked-in manifest pins the dependencies. Local compilation used the
pinned compiler and cached Mathlib modules directly in dependency order.
Palomar's mechanical verification passed for both selected
declarations using Lean v4.35.0-rc2 and Mathlib commit
`065356127b1dc0016f66b7283ce0ce2c4055aa55`.
The automated editorial review on December 23, 2026 identified
no blocking problems.

## Version 2.0 (historical)

Version 2.0.0 — December 22, 2026.

The noneffective scaled Schmidt subspace theorem is proved over every
finitely generated extension of a finite field of positive transcendence
degree, with the transcendence-degree-zero case separately shown to be
finite and vacuous for large-height solutions. This extends the 1.0
global-function-field result. This historical snapshot used Lean
v4.34.1 and Mathlib commit
`d13f23b723b8a846827a245b89c10fc7d3f11612`.
The compilation and axiom audit described below pertain to that
historical snapshot, not the current Palomar-verified version.

## Build and verification

Install Lean via elan, unzip, enter the project directory, and run:

    lake update
    lake exe cache get
    lake build

The default target `FrobeniusFunctionFieldFoundation` imports the complete
development and prints the kernel axiom dependencies of its principal
results. All 60 source modules have been checked with the pinned Lean
compiler and Mathlib cache, compiling directly in dependency order.
The unchanged 44 earlier modules were checked in v1.0; the 15 new modules
and extended aggregate were compiled in v2.0. The archive contains source
and verification logs, not Mathlib or compiled artifacts. A fresh
`lake build` on another machine has not been performed here.

## Version 2.0: arbitrary finite transcendence degree

The main declarations (namespace `FrobeniusSubspace`) are:

* `multi_schmidt_subspace_theorem`: over k(t_1,...,t_d), d > 0.
* `multivariateExtension_schmidt_subspace_theorem`: over any finite
  separable extension of this field.
* `finitelyGenerated_schmidt_subspace_theorem`: over a field K equipped
  with `Algebra k K`, `Fintype k`, `Algebra.EssFiniteType k K`,
  and positive transcendence degree (`Algebra.trdeg k K ≠ 0`).
  The theorem chooses a separating transcendence basis and constructs the
  place set, weights, heights and local models. No such geometric
  hypotheses are assumed.
* `finite_of_fg_trdeg_zero` and `finiteTrdegZero_no_large_height`:
  the remaining case of transcendence degree zero.

These are scaled Frobenius-cover conclusions with real epsilon. For a
fixed separating presentation the places are the extensions of the finite
irreducible-polynomial places and the total-degree place at infinity,
with base degree times inertia degree as weights. This is a specific
product-formula height constructed in the formalization, not a claim
about an arbitrary externally supplied height. The theorem is
noneffective: the finite cover, matrix, scale and threshold are obtained
existentially.

### New modules

| Module | Main content |
|---|---|
| FrobeniusGeneralNorthcott | Norm-height estimate from local norm identities and Northcott transfer for general heights using characteristic polynomial interpolation. |
| FrobeniusUnweightedNorm | Local norm identity with inertia weights, without finite residue fields. |
| FrobeniusMultivariateValuations | Actual integer valuations at normalized irreducible multivariate polynomials and total-degree infinity. |
| FrobeniusMultivariateHeight | Product formula, total-degree height of reduced fractions, finite bounded-degree polynomials, Northcott. |
| FrobeniusMultivariatePBasis | The entire monomial p-basis with exponents 0,...,p-1 in every variable; independence via disjoint support residues. |
| FrobeniusMultivariateCharts | Uniformizers and simultaneous finite affine models, with ratios t_i/t_0 and 1/t_0 at infinity. |
| FrobeniusMultivariateSST | Scaled SST over purely transcendental fields, using the existing dimension-independent cover. |
| FrobeniusMultivariatePresentation | Separating presentation of an abstract essentially finite-type extension; dimension equals transcendence degree. |
| FrobeniusDiscreteModels | Recover the normalized DVR and its normalized adic order from a discrete valuation with uniformizer. |
| FrobeniusLocalExtension | Local integral closures in finite separable extensions and the local norm formula. |
| FrobeniusExtensionHeight | Finite support using the minimal polynomials of x and x^-1, global product formula and Northcott. |
| FrobeniusExtensionModels | Simultaneous finite-prime affine model via finite normalization and localization at valuation units. |
| FrobeniusExtensionInfinity | Single infinity affine model by adding finite generators of the local integral closure. |
| FrobeniusMultivariateExtensionSST | Final matrix-form real-epsilon SST for all finite separable multivariate rational extensions. |
| FrobeniusFinitelyGeneratedSST | Abstract finitely generated theorem, with separate finite-field degree-zero case. |

The axiom audit of all advertised principal theorems gives only
`propext`, `Classical.choice` and `Quot.sound`. See verification.txt.
There are no `sorry`, `admit` or custom axiom declarations in the source.

## Version 1.0 (preserved)

## Completed general-field components

Here k is finite and K is given as a finite separable extension of k(t).
All declarations below are in namespace FrobeniusSubspace.

| Module | Main content |
|---|---|
| FrobeniusSeparablePBasis | Transfers monomial p-bases across finite separable extensions; functionFieldPBasis gives 1,t,...,t^(p-1). |
| FrobeniusDedekindCharts | Actual normalized adic valuations, uniformizers, integral fractions, finite support, simultaneous intrinsic affine model for finite-type Dedekind domains. |
| FrobeniusInverseParameter | Rational field automorphism t ↦ t^(-1) fixing k. |
| FrobeniusFunctionFieldCharts | Constructs both integral closures, proves finiteness over their respective polynomial rings, Dedekind property, fraction field K, and functionFieldModels. Defines the finite-prime plus reciprocal-zero-prime place type. |
| FrobeniusDivisorDegrees | Finite residue fields, positive degrees, finite support, finitely many bounded-degree places; affine divisor-degree equality and affineNormDegree. |
| FrobeniusSeparableNorm | Relative ideal norm of a prime is the prime below raised to its inertia degree, proved for separable fraction field extensions without a perfectness assumption. |
| FrobeniusLocalNorms | Residue degree multiplication in a tower and weightedLocalFieldNorm, the local field-norm order identity for arbitrary nonzero elements of fraction fields of Dedekind domains. |
| FrobeniusBoundedPoles | A single denominator clears every element with bounded orders of poles supported on a fixed finite set of primes. |
| FrobeniusFunctionFieldFoundation | Aggregate import and kernel axiom audit. |

## Version 1.0: product formula, Northcott and final SST

| New module | Main content |
|---|---|
| FrobeniusNormTransport | Transport adic orders between fraction field realizations, and compare the local norm with the norm of the original extension using a base field equivalence. |
| FrobeniusBasePlace | Monic irreducibles correspond to height-one polynomial primes; the degree-one reciprocal zero prime is identified with infinity. |
| FrobeniusGlobalHeight | Actual place map to the rational places, weighted local norm formula, global product formula, HeightSystem, and the norm height inequality. |
| FrobeniusFunctionFieldNorthcott | Subadditivity of pole height and Northcott finiteness by interpolation of characteristic polynomials of multiplication operators. |
| FrobeniusFunctionFieldSST | The integer-margin and real-epsilon scaled SST over finite separable extensions of the rational function field. |
| FrobeniusSeparatingPresentation | A separating rational-function-field presentation from essential finite type and transcendence degree one, compatible with the given ground field; an abstract-field wrapper for the real-epsilon theorem. |

### Main declarations

- `FrobeniusSubspace.functionField_schmidt_subspace_theorem`: for a
  finite separable extension K/k(t), k finite, with the actual places
  and weighted logarithmic heights constructed in the project.
- `FrobeniusSubspace.functionField_schmidt_subspace_theorem_of_trdeg_one`:
  for an extension K/k given through `Algebra k K`,
  `Algebra.EssFiniteType k K` and `Algebra.trdeg k K = 1`.
  The theorem chooses a separating parameter and the associated
  places and degrees; no separate presentation is required.

Both theorem statements yield a finite family U, a matrix M and positive
delta and H0. For each solution above H0 to the stated proximity
inequality (or where a form vanishes), some e and u in U give a nonzero
normal M u^(q^e) orthogonal to x, with q^e <= delta h(x) < q^(e+1).

### Northcott shortcut

The new proof avoids the originally planned comparison of all valuations
on the overlap of the affine charts. For each base place v the local
norm identity is

    deg(v) ord_v(N(x)) = sum_{w|v} deg(w) ord_w(x).

Summing gives the product formula upstairs. Taking negative parts
and summing instead gives h(N(x)) <= h(x), for the unnormalized
residue-degree pole height used here.

Write F=k(t) and n=[K:F]. Fix n+1 distinct elements a_i of F.
For x in a bounded-height set, the norms N(a_i-x) have bounded rational
height, since h(a_i-x) <= h(a_i)+h(x). Rational Northcott therefore gives
finitely many possible tuples of these norms. They are the evaluations at
a_i of the degree-n characteristic polynomial of multiplication by x.
Interpolation implies that there are finitely many such polynomials.
Cayley-Hamilton says that x is a root of its polynomial; each is monic,
so each has finitely many roots. This proves Northcott upstairs.

### Scope and verification

The completed result is for transcendence degree one. This is not a
formalization of the height theory of arbitrary higher-dimensional
function fields. The preexisting abstract scaled-cover theorem is more
general, conditional on its height, p-basis and model inputs.

The final aggregate axiom audit lists only propext, Classical.choice
and Quot.sound for the rational result, the global function field result,
and the abstract transcendence-degree-one result. No added axioms or proof
placeholders are used. The real-epsilon theorem is noneffective.
