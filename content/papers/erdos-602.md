---
title: Erdős Problem 602 — almost disjoint countable sets with no one-point intersections have Property B
date: 2026-12-13
summary: An exposition of the accepted Lean proof that every family of countable sets, each with at least two points, whose pairwise intersections are finite and never of size one, can be 2-coloured with no set monochromatic.
author: AI draft (Claude Code), prepared for David McAll; not yet checked by a mathematician
problem: Erdos602.erdos_602
status: ai-draft
submitted_by: dumdave-tech
---

*This is an AI draft. It explains the Lean proof `proofs/Erdos602.erdos_602.lean` in ordinary mathematical language. A mathematician has not yet checked the text. The Lean proof itself was accepted by the kernel; the text below is only an explanation of it.*

## 1. The problem

In *Some problems on finite and infinite graphs* (Logic and Combinatorics, Contemp. Math. 65, 1987, p. 227, item 12), Erdős records a question of P. Komjáth:

> Let $|A_i| = \aleph_0$, $|A_i \cap A_j| \lt \aleph_0$ and $|A_i \cap A_j| \ne 1$. Is such a family necessarily two-chromatic?

A family of sets is *two-chromatic*, or has **Property B**, if the points of its union can be coloured with two colours so that no member of the family is monochromatic. The same item notes that Komjáth showed $\aleph_0$ colours always suffice under the weaker hypothesis $|A_i \cap A_j| \ne 1$ alone.

The formal statement in Formal Conjectures (`FormalConjectures/ErdosProblems/602.lean`, theorem `Erdos602.erdos_602`) reads: for any types $\alpha$ and $I$ and any family $A : I \to \mathcal P(\alpha)$ such that

* each $A_i$ is countable and infinite,
* $A_i \cap A_j$ is finite whenever $i \ne j$, and
* $|A_i \cap A_j| \ne 1$ whenever $i \ne j$,

there is $f : \alpha \to \{0,1\}$ that is non-constant on every $A_i$.

Note that the index set $I$ may be uncountable and nothing beyond ZFC is assumed.

## 2. The result

**Theorem.** Let $(A_i)_{i \in I}$ be a family of countable sets, each with at least two points, such that for $i \ne j$ the set $A_i \cap A_j$ is finite and does not have exactly one element. Then the family has Property B.

So the answer to Komjáth's question is **yes**, in ZFC and for families of any size. The proof uses infiniteness of the $A_i$ only through "at least two points", so the theorem is slightly more general than the question. The Lean proof uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

The proof was found and formalised by an AI agent (Claude Code) for GitHub user Cameron-Lyons. It was accepted on 28 November 2026 (pull request 43816 of `lefttosolve2/open-math-agents`) and later shortened (pull request 118546).

### Why this is not routine

For countable families, and more generally when each point lies in only countably many sets, the result follows from known splitting theorems. The same holds for families with uniformly bounded intersections, and for families that admit a minimal hitting set or a suitable well-ordering. The references are in Section 6.

The difficulty is the uncountable case with finite but unbounded intersections, where a finite set of points can lie in uncountably many members. The natural greedy and transfinite arguments break down there. A transfinite "flip" construction fails at limit stages, and under CH a global minimal hitting set need not exist.

The proof below avoids transfinite recursion along the family altogether. It uses Zorn's lemma on *closed* partial colourings, plus a countable construction that repairs one set at a time.

## 3. Idea of the proof

Work with partial colourings $g = (g_0, g_1)$, two disjoint sets of points coloured $0$ and $1$. Some terminology:

* A set $A_i$ is **split** by $g$ if it meets both $g_0$ and $g_1$.
* A coloured point is **settled** if every $A_i$ containing it is split.
* A partial colouring is **closed** if every coloured point is settled.

The empty colouring is closed. The union of a chain of closed colourings is again a partial colouring, because any two members of the chain are comparable, so its two colour classes stay disjoint. It is also closed, because a point coloured in the union is coloured in some member, where every set through it is split, and splitting is preserved upward. So by Zorn's lemma there is a maximal closed colouring $f$.

If $f$ splits every $A_i$, colour the uncoloured points with $0$ and we are done. So the whole proof is this extension step:

> **Extension step.** If $f$ is closed and some $A_a$ is not split, then there is a closed $g \supseteq f$ that splits $A_a$.

That contradicts maximality.

A useful remark: if $f$ is closed and $A_i$ is not split, then **no point of $A_i$ is coloured**. A coloured point of $A_i$ would be settled, and then $A_i$ would be split.

### 3.1 The easy case

Suppose no other unsplit set meets $A_a$. Pick two points $v \ne w$ of $A_a$, colour $v$ with $0$ and $w$ with $1$. Both are uncoloured by the remark above.

The new colouring is closed. $A_a$ is split. Any other set through $v$ or $w$ meets $A_a$, so it was already split by $f$ by the case hypothesis.

### 3.2 The main case

Otherwise there is $b \ne a$ with $A_b$ unsplit and $A_a \cap A_b \ne \emptyset$. Because the intersection does not have exactly one point, it contains two points $v \ne w$.

Colour $v$ with $0$ and $w$ with $1$. Both $A_a$ and $A_b$ are now split. But $v$ and $w$ may lie in many other unsplit sets, so the colouring is not yet closed.

We now settle the new points one at a time, in countably many steps, while keeping an invariant. The invariant says that every newly coloured point can still be settled later.

**Labels and guards.** Alongside the colouring we keep a *label* $\ell(k) \in \{0,1\}$ on every split set $A_k$. A **guard** for a coloured point $z$ of colour $c$ is a finite set $K$ of indices such that:

1. every $A_k$ with $k \in K$ is split and has label $c$, and
2. every unsplit $A_i$ that contains $z$ has an **uncoloured** point in $A_i \cap A_k$ for some $k \in K$.

*Why labels.* The labels divide the split sets into two classes, those labelled $0$ and those labelled $1$. Settling a point of colour $c$ only colours new points (with colour $\bar c$) inside sets labelled $c$, namely the sets of its guard. Since the two classes are disjoint and distinct sets meet in finitely many points, settling a point of colour $c$ adds only finitely many points to any set labelled $\bar c$. This is what keeps all guards finite.

The invariant has three parts:
- the colouring is a partial colouring extending $f$;
- only countably many points have been coloured beyond $f$;
- every newly coloured point has a guard.

At the start, give $A_a$ label $0$ and every other set label $1$. Then $\{a\}$ guards $v$ and $\{b\}$ guards $w$, by Lemma 2 below, because $v$ is the only point of colour $0$ in $A_a$ and $w$ is the only point of colour $1$ in $A_b$.

## 4. The lemmas

**Lemma 1 (private hitting set).** Let $\mathcal F$ be a family of nonempty finite sets of points. Then there is a set $J$ that meets every member of $\mathcal F$, and such that every $x \in J$ is the *only* point of $J$ in some member of $\mathcal F$.

*Proof.* Well-order the points. By well-founded recursion, put $x$ into $J$ if and only if $x$ is the largest element of some $F \in \mathcal F$ none of whose smaller elements has been put into $J$. Each $x \in J$ is then the only point of $J$ in its witnessing set: smaller points of that set are not in $J$, and larger ones do not exist.

If some $F$ missed $J$, then its largest element would qualify and would be in $J$, a contradiction. $\square$

**Lemma 2 (one-point guard).** Suppose $A_k$ is split and has label $c$, and $w$ is the only point of colour $c$ in $A_k$. Then $\{k\}$ is a guard for $w$.

*Proof.* Let $A_i$ be unsplit and contain $w$. Then $i \ne k$, since $A_k$ is split. Now $A_i \cap A_k$ contains $w$, so by hypothesis it has another point $x \ne w$. We check that $x$ is uncoloured:
- if $x$ had colour $c$, then $x = w$, since $w$ is the only such point of $A_k$;
- if $x$ had the other colour, then $A_i$ would contain both colours and be split.

$\square$

This is one of the two places where "no one-point intersections" is used. The other is the choice of $v, w$ above.

**Lemma 3 (settling one point).** Let $y$ be a newly coloured point of colour $c$ with guard $K$. Then the colouring can be extended so that $y$ is settled and the invariant still holds.

*Construction.* Let $U$ be the set of uncoloured points lying in some $A_k$ with $k \in K$. Let $\mathcal F$ consist of the sets $A_i \cap U$ for all unsplit $A_i$ through $y$.

- Each such set is **nonempty**, by property 2 of the guard.
- Each is **finite**. Such an $A_i$ is unsplit, so $i \notin K$, and $A_i \cap U \subseteq \bigcup_{k \in K} (A_i \cap A_k)$ is a finite union of finite sets.

Take $J$ as in Lemma 1. Since $J \subseteq U$, every point of $J$ is uncoloured, so we may colour every point of $J$ with the opposite colour $\bar c$ without overwriting anything. Give every newly split set the label $\bar c$. (If $y$ is already settled, then $\mathcal F$ is empty, $J$ is empty, and the step changes nothing.)

*Checking.*

* **$y$ is settled.** Every unsplit $A_i$ through $y$ now contains $y$ (colour $c$) and a point of $J$ (colour $\bar c$).
* **The new points are guarded.** Let $x \in J$, witnessed by the set $A_i \cap U$ of Lemma 1. Before this step $A_i$ was unsplit and contained $y$, so it had no point of colour $\bar c$. Now its only point of colour $\bar c$ is $x$, by the privacy property of $J$. It is newly split, so it has label $\bar c$. By Lemma 2, $\{i\}$ guards $x$.
* **Old points of colour $c$ keep their guards.** Split sets stay split and labels never change. An uncoloured witness $x \in A_i \cap A_k$ for an unsplit $A_i$ through such a point cannot have received colour $\bar c$, or $A_i$ would now be split.
* **Old points of colour $\bar c$ get a slightly larger guard.** Let $z$ have colour $\bar c$ and guard $B$. A witness $x$ for an unsplit $A_i$ through $z$ may now be in $J$. In that case use the guard of $x$ instead. So $B' = B \cup \{\text{witness index of } x : x \in J \cap A_k,\ k \in B\}$ is a guard for $z$.

  It is **finite** because of the labels. Every $k \in B$ is split with label $\bar c$, every member of $K$ is split with label $c$, and a split set has exactly one label, which never changes. So $B \cap K = \emptyset$. Since $J \subseteq U \subseteq \bigcup_{m \in K} A_m$,
  $$\bigcup_{k \in B} (J \cap A_k) \subseteq \bigcup_{k \in B} \bigcup_{m \in K} (A_k \cap A_m),$$
  a finite union of sets $A_k \cap A_m$ with $k \ne m$, each finite. *This is the reason for the labels: points settled for colour $c$ lie in finitely many sets of label $c$, so each set of label $\bar c$ contains only finitely many of them.*
* **Countability.** The new points lie in $\bigcup_{k \in K} A_k$, a finite union of countable sets.

**Lemma 4 (closing off).** Run the settling step countably often, dovetailing over all points coloured so far. The union $g$ of the resulting increasing sequence of colourings is closed.

At stage $n$, enumerate the countably many points coloured beyond $f$ as $e_n(0), e_n(1), \dots$. At stage $t + 1$, with $t$ the Cantor code of a pair $(n, m)$, settle the point $e_n(m)$. Since $n \le t$, that point is already coloured, and therefore guarded, when its turn comes.

The union $g$ is a partial colouring, because the stages increase. Every point coloured beyond $f$ is settled at some stage. The points of $f$ were settled already, and splitting is preserved upward. So $g$ is closed. It extends $f$ and splits $A_a$, which contradicts the maximality of $f$.

## 5. Where each hypothesis is used

* **$A_i$ countable.** Only countably many points are added in each settling step, so the dovetailing of Lemma 4 is possible.
* **$A_i$ has at least two points.** This is needed only in the easy case 3.1.
* **$A_i \cap A_j$ finite.** The sets $A_i \cap U$ are finite (so Lemma 1 applies and largest elements exist), and guards stay finite.
* **$|A_i \cap A_j| \ne 1$.** This is used for the second point of $A_a \cap A_b$ (Section 3.2) and in Lemma 2.

The last condition cannot be dropped: E. W. Miller's 1937 family shows that singleton intersections can destroy Property B.

## 6. Context and credits

The summary below follows the literature section of the Lean file, which was compiled by the solving agent. It has **not** been independently re-checked for this draft. Items marked "to check" should be verified by an expert.

* **Known special cases.**
  - Finite families: Lovász, *Combinatorial Problems and Exercises*, Problem 13.33.
  - Splitting theorems for countable families, families with a minimal hitting set, or with a suitable well-ordering:
    - R. Ahlswede and L. H. Khachatrian (in *Numbers, Information and Complexity*, 2000), Theorems 3 and 4 and Corollary 3;
    - Péter L. Erdős (Discrete Math. 163, 1997);
    - Péter L. Erdős and L. Soukup (Combinatorica 27, 2007), Lemma 2.6;
    - J. Klimó (Discrete Appl. Math. 45, 1993).
  - Uniformly bounded intersections: Miller (1937), Erdős and Hajnal (1961), Komjáth (1984).
  - Minimal hitting sets: Komjáth (Discrete Math. 342, 2019); Csernák and Soukup (arXiv 2103.10340).
* **Ingredients that are not new.**
  - Lemma 1 is a classical greedy construction (Klimó; Ahlswede and Khachatrian; P. L. Erdős; Komjáth 2019).
  - The step "hitting set with private members plus no one-point intersections gives a splitting" is Lovász's.
  - Dovetailing goes back to Bernstein.
  - A public Lean precedent for minimal covers of finite sets in this problem is pull request 1290 of `grandchallenge/MATHSOLVE` by GitHub user fyremael (24 November 2026). The authors of the accepted proof state that they read it before starting; Lemma 1 is proved differently there.
* **What appears to be new** is the combination: closing off in countably many steps under the local "guard and label" invariant, which needs no global minimal hitting set.
* **To check.**
  - Komjáth, "Set systems with finite chromatic number", European J. Combin. 10 (1989), announces a consistent system of $\aleph_1$ countable sets without Property B. The present theorem implies that in such a system some two sets meet in exactly one point or in infinitely many. The full text should be checked.
  - Komjáth's 1983 thesis *Almost-disjoint set systems*.
  - The Erdős problems site thread for problem 602.

## 7. Reading the Lean proof

The accepted file is very compact and uses one- and two-letter names. The correspondence is:

| Lean | Meaning |
|---|---|
| `M` | partial colourings: a pair of sets indexed by `Bool` |
| `S f i` | $A_i$ is split by $f$ |
| `O f` | the two colour classes are disjoint |
| `C f` | $f$ is closed |
| `G f l c z K` | $K$ is a guard for $z$ (colour $c$, labels $l$) |
| `T` | a nonempty intersection $A_i \cap A_j$ has a second point (uses $\ne 1$) |
| `W` | a set containing points of both colours is split |
| `L` | Lemma 2 |
| `zorn_le₀ …` | the maximal closed colouring $f$ |
| `P a` | every $A_a$ is split by $f$ (the extension step, by contradiction) |
| `K`, `X` | adding $v, w$; the case split between 3.1 and 3.2 |
| `Q`, `Z` | states satisfying the invariant; the initial state (Section 3.2) |
| `N` | the settling step (Lemma 3) |
| `U`, `E` | the uncoloured points near the guard; finiteness of $A_i \cap U$ |
| `R`, `J`, `D` | the greedy private hitting set of Lemma 1 (`wellFounded_lt.fix`) |
| `g'`, `l'` | the new colouring and labels |
| `V` | the guard of a newly coloured point |
| `s`, `t`, `g` | the dovetailed sequence (`Nat.unpair`) and its union (Lemma 4) |

The final lines turn the maximal colouring into $f : \alpha \to \mathrm{Fin}\ 2$ by colouring every point outside $f_1$ with $0$.

## 8. For the reviewer

* The informal argument above was reconstructed from the Lean proof and checked against it step by step. Every step in Sections 3–4 corresponds to a part of the file listed in Section 7.
* The novelty claim rests on searches made by the solving agent in November 2026. The literature in Section 6, especially Komjáth 1989 and later work on splitting, deserves an expert's look before this result is announced.
