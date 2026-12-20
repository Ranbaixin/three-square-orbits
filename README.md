# Short prime paths on integral three-square spheres

Ranbaixin · 20 December 2026 · Lean 4.35.0

Fix a positive integer $R$ and write $S_R=\{x\in\mathbb Z^3: x\cdot x=R\}$. A seed $x$ is primitive when its three coordinates generate the unit ideal. We give a finite-radius search principle on this sphere. The seed must be primitive for the path theorem. The target and all intermediate points may be imprimitive. The results allow square divisors of $R$.

**Main result.** From a primitive seed, every point of $S_R$ can be reached by odd prime quaternion steps with product at most $\sqrt R$, allowing a unit at the start and a signed coordinate permutation at the end. One integer root parameter works throughout. Moreover, the steps with $p^4\le R$ and the signed permutations generate a set whose union with its single large-prime neighbors and their signed permutations covers the sphere. A final large prime, when needed, satisfies $p^2\le R<p^4$. Both the denominator bound and the fourth-root cutoff are attained for infinitely many squared radii, as shown in Section 4.

## 1. Denominators

For an integral $3\times3$ matrix $M$ and $d>0$, write $M^TM=d^2I$. Its action is $x\mapsto Mx/d$. A denominator is reduced if no prime divisor of $d$ divides every entry of $M$.

- [short_denominator](Solution.lean#L853). For any two points on the same positive sphere there is a transformation between them with reduced odd denominator $d$, $d^2\le R$ and $-R$ a square modulo $d$. Neither point needs to be primitive.
- [exact_iff](Solution.lean#L1010). For a fixed primitive seed and a prescribed positive $d$, some reduced transformation of denominator $d$ takes the seed to an integral point if and only if $d$ is odd and $-R$ is a square modulo $d$. The output is allowed to vary.

An ingredient for the size bound is parity in a binary lattice. After permuting the target $y$ to agree with $x$ modulo two, put $s=(x+y)/2$ and $h=(x-y)/2$. Orthogonality of $s$ and $h$ makes the integral bivector with triples $-s,h$ decomposable, with squared area $R$. One can remove extraneous prime factors in an integral wedge decomposition by elimination modulo each prime. Reduction of the pair gives squared lengths $n,m$ and absolute inner product $T$ with $0<n\le m$, $2T\le n$ and $nm-T^2=R$. If $n^2>R$, then $n,m,n+m-2T$ are all at most $2\sqrt R$ and one is even. The matrix of quaternion conjugation for an even norm has all entries even. This recovers the bound $\sqrt R$ after division by two.

## 2. Prime paths with a common root

Identify $x$ with a pure integer quaternion and put $A_x(t)=t-x$. A step $x\to y$ with data $(d,t)$ means there is a Lipschitz quaternion $q$ of norm $d$ with $q A_x(t)=A_y(t)q$ and $q A_x(t)\in d\mathbb Z^4$. This records the actual endpoint and implies $d\mid t^2+R$. The divisibility condition keeps track of which modular root is used.

- [move_factor](Solution.lean#L1394). From a primitive seed, every step of norm $de$ with $d,e>0$ and $d$ odd splits into steps of norms $d,e$ at the same integer parameter. Repeated prime factors are allowed.
- [move_commute](Solution.lean#L1422). From a primitive seed, two steps of coprime positive norms $d,e$ with $e$ odd can be interchanged, keeping the endpoints and the parameter attached to each norm.
- [prime_path_iff](Solution.lean#L1497). Membership in the seed sphere is equivalent to a path starting with a unit, then odd prime steps of total product $D$ with $D^2\le R$ and $D\mid t^2+R$, followed by a signed permutation. The unit and all prime steps use the same $t$. The empty prime list has product one.

For a primitive seed $x$, a positive odd modulus $d$ and a root $t$ of $-R$ modulo $d$, the left ideal of integral $q$ with $qA_x(t)$ divisible by $d$ has a shortest nonzero generator of norm $d$. This is proved by nearest-integer division and primitivity. On removing powers of two from the norm of the short quaternion, the residual power-of-two rotation acts through a signed permutation. The common-root step can now be split by successively removing the last prime factor, so the initial point remains primitive at each induction stage.

## 3. A fourth-root cutoff

- [fourth_root_cover](Solution.lean#L1565). Any subset of $S_R$ containing a primitive seed and closed under integral orthogonal matrices and odd prime steps with $p^4\le R$ contains every target up to one final step with $p^2\le R<p^4$ and an integral orthogonal matrix. Such matrices are exactly signed permutation matrices.
- [region_iff](Solution.lean#L1603). For any predicate on triples, existence of a sphere point satisfying it is equivalent to finding a witness in that subset or in its large-prime neighbors, including the final signed permutations.
- [orbit_iff](Solution.lean#L1644). The same test works for the smallest such closed set, defined inductively.

Indeed, at most one prime factor of $D$ can exceed $R^{1/4}$. Split this factor off last. All prime factors of the remaining norm lie below the cutoff. This gives a finite search since the sphere is finite, the prime norms are bounded, and parameters can be reduced modulo each norm. No complexity bound or existence claim for a specific region is asserted.

## 4. Sharpness for infinitely many squared radii

Both bounds are attained on the same infinite family. For every prime $p\equiv1\pmod4$, there are a primitive point $x$ on $S_{p^4}$ and the axial point $y=(p^2,0,0)$ with the following properties.

1. The least positive denominator of a rational orthogonal transformation sending $x$ to $y$ is exactly $p^2=\sqrt R$.
2. Two steps of norm $p$ with a common root, followed by a signed permutation, suffice.
3. Allowing only odd prime steps of norm strictly less than $p=R^{1/4}$, with signed permutations, then at most one step of **any** prime norm and a final signed permutation, cannot yield $y$.

Thus changing the weak small-prime cutoff to a strict one fails even if the last prime is unrestricted. This sharpness statement uses imprimitive targets.

**Proof.** If $Mx=dy$ and $M^TM=d^2I$, then $M^Ty=dx$. Every common divisor of the coordinates of $y$ divides $d$ when $x$ is primitive. Here $p^2$ divides $d$, and the general upper bound supplies equality. The short quaternion construction also has scalar denominator $p^2$. Splitting that step into factors $p,p$ gives the stated path. In contrast, each smaller prime step preserves the property that some coordinate is nonzero modulo $p$. A final step of prime norm $q$ leading to the axial point up to signed permutation would force $p^2$ to divide every coordinate of $q$ times its input. Since $q$ contains at most one factor $p$, that input would have every coordinate divisible by $p$.

For the seed, write $p=a^2+b^2$ and take the real and imaginary parts of $(a+bi)^4$, followed by a zero coordinate. Its real part $X=p^2-8a^2b^2$ is prime to $p$, since $p$ divides neither $a$ nor $b$. Any common prime divisor of both parts would divide $p^4$, proving primitivity. For example, $p=5$ gives $x=(-7,-24,0)$ from $a=1,b=2$ and $y=(25,0,0)$.

The four formal targets are [strict_cut_obstruction](Solution.lean#L1703) for the divisibility obstruction, [axial_pair](Solution.lean#L1767) for two steps from every primitive seed at the stated radius, [sharp_at_prime](Solution.lean#L1797) for the simultaneous endpoint examples, and [unbounded_sharp](Solution.lean#L1815) for arbitrarily large such primes. In the definition of `BelowCut`, the argument $p^4-1$ controls only the permitted steps in `SmallOrbit`. The points remain on $S_{p^4}$.

## Sources and scope

The motivating problem is [Zhi-Wei Sun's representation question, OEIS A160324](https://oeis.org/A160324). [Our earlier formalization](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000003&version=1) concerns a square divisor of $6n+1$ and a classification of multipliers that change the squared radius. Here the squared radius stays fixed. For $R=12n+2$ the test still requires a separate proof that the desired region is hit. The original universality conjecture remains outside these results.

Prescribed-norm quaternion divisors are classical. See G. Pall, [On the Arithmetic of Quaternions](https://doi.org/10.2307/1989965), Theorem 1, as stated and proved in A. Machiavelo and L. Roçadas, [Some Connections Between the Arithmetic and the Geometry of Lipschitz Integers](https://arxiv.org/abs/1201.5817), Theorem 3.2. For a class group approach to the sphere in the squarefree setting see J. S. Ellenberg, Ph. Michel and A. Venkatesh, [Linnik's ergodic method and the distribution of integer points on spheres](https://arxiv.org/abs/1001.0897), Section 3. We give a self-contained Lean argument for the simultaneous bounds, root constraints and endpoint conditions above. We make no priority claim for the underlying quaternion theory.

## Reproduction and attribution

Use the toolchain and Mathlib commit in this repository. Run `lake exe cache get`, `lake build Solution` and `lake build Challenge`. The [comparison file](comparator.json) identifies twelve declarations in the namespace `TernaryTransfer.Short`. The [challenge](Challenge.lean) has twelve deliberate proof holes. The [solution](Solution.lean) imports Mathlib directly and proves all twelve statements. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

Ranbaixin directs and maintains this work. OpenAI Codex developed the mathematical argument, wrote the Lean proofs and prepared this exposition under the maintainer's direction. The included source is licensed under Apache-2.0.
