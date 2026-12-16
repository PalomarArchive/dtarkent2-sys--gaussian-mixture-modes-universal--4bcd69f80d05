# Exceeding the Sturmfels Conjectured Bound for Gaussian Mixture Modes in All Dimensions $d \ge 2$

**David Tarkenton** · December 2026

**Manuscript:** David Tarkenton, *Exceeding the Sturmfels Conjectured Bound for Gaussian Mixture Modes in All Dimensions $d \ge 2$*, December 2026 (not included in this snapshot) · [Lean statements](Challenge.lean) · [Proofs](src/Main.lean)

Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` · [Code license (Apache-2.0)](LICENSE)

Sturmfels conjectured in 2011 that a mixture of $k$ Gaussians in $\mathbb{R}^d$
has at most $\binom{k+d-1}{d}$ modes. This repository formalizes proofs that
the bound is exceeded in every dimension $d \ge 2$.

Let $B_d(k) = \binom{k+d-1}{d}$, let $E_2(k) = \max(0, \lfloor k^2/2 \rfloor - \lceil k^2/3 \rceil)$ and
$E_{d+1}(k) = \sum_{j=1}^k E_d(j)$. The seven formal statements of Theorem 1.1
give:

- a simultaneous planar prefix construction: for every $K$ there is a sequence
  $g$ of planar Gaussian terms such that every prefix of length $k \le K$ has
  at least $B_2(k) + E_2(k)$ nondegenerate modes;
- a dimension-lifting lemma: any such prefix construction in dimension $s$
  with counts $N(k)$ lifts to dimension $s+1$ with counts $\sum_{j \le k} N(j)$;
- the universal lower bound $B_d(k) + E_d(k)$ for every $d \ge 2$ and $k \le K$;
- failure of the Sturmfels bound: for all $d \ge 2$ and $k \ge 3$ there is a
  $k$-component mixture on $\mathbb{R}^d$ with at least
  $B_d(k) + \lceil \frac13 \binom{k+d-3}{d} \rceil$ nondegenerate modes;
- the asymptotic ratio $(B_d(k)+E_d(k))/B_d(k) \to 4/3$ for every fixed $d \ge 2$.

## Statements to inspect

Start with [Challenge.lean](Challenge.lean). It imports only Mathlib and
contains the definitions of the Gaussian-term predicates and the seven theorem
signatures, with proofs replaced by `sorry`. The module `Main` proves the seven
statements selected by [Comparator](comparator.json); the proof modules live
under [src/Lemmas/](src/Lemmas).

## Scope and sources

These are existential lower bounds; the exact maximum is open, and no claim of
priority is made. The conjecture is recorded by
[Améndola, Engström and Haase](https://arxiv.org/abs/1702.05066v3);
Pang's [Lemma 2.1](https://arxiv.org/abs/2612.22240) is the dimension-lifting
lemma formalized here as Theorem 1.1(d), re-proved directly in Lean rather
than assumed as an axiom.
[Kabata, Matsumoto and Okuno](https://arxiv.org/abs/2608.01776v2) gave an
earlier explicit seven-mode planar example for three components. The nine-term
prefix of the planar list is the $m=3$ configuration of David Tarkenton's
preprint *Triple concurrence and the failure of the planar Gaussian mixture
mode conjecture* (2026), adapted here by the alternating extension rule. The
proofs assume none of these papers.

## Reproduce the checks

Use the pinned toolchain on Linux with the Lean checker executables on `PATH`
and Bubblewrap available for Comparator. From the repository root run

```sh
lake exe cache get
lake build
lake comparator --paranoid
```

The seven deliberate `sorry` bodies in Challenge are expected. The solution
and its supporting modules have none. Each proved theorem uses only `propext`,
`Classical.choice` and `Quot.sound`. Local replay passed with NanoDa, Lean
paranoid, lean4lean, con-leche, con-ron and Lean default.
See [VERIFICATION.md](VERIFICATION.md) for the local results.

## Production and review

David Tarkenton is the sole human author and responsible maintainer. Codex
prepared the candidate prefix-bound construction that seeded the campaign; the
candidate was independently audited, formalized and revised using Hermes
Agent and Proof Finder (an AI proof campaign with an adversarial AI manuscript
referee). No independent human peer review is claimed. See
[formalization.yaml](formalization.yaml) for attribution, sources and scope.

The [Apache-2.0 license](LICENSE) covers the entire submitted snapshot. The
manuscript is cited above but is not included in this snapshot.
