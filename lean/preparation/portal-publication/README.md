# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Graphs with Both Detour Different-Distance Numbers Equal to One (Alsinai–Ahmed, Problem 4.4)

## Original statement

    Characterize the graphs for which the lower and upper detour different-distance numbers both equal $1$ by proving the following test.
    
    For each pair of distinct vertices $u,v$, start with $S_0=\{u,v\}$. In each round, keep the current set and simultaneously add each outside vertex $w$ for which some distinct $x,y$ in the current set satisfy $D(w,x)=D(w,y)$.
    
    Prove that $\mathrm{dd}_D(G)=\mathrm{DD}_D(G)=1$ if and only if every starting pair yields all of $V(G)$ after $n$ rounds.

## Source or original work

    Ammar Alsinai and Hanan Ahmed, Detour different-distance sets in graphs, arXiv:2611.26653v1, 17 November 2026. DOI 10.48550/arXiv.2611.26653. §4, Problem 4.4, opening clause, printed p. 13 and PDF p. 13. Definition 1.1 and its discussion are on pp. 1–2.

## Definitions and assumptions

    Let $G$ be a finite connected simple graph of order $n\ge 2$. The geodesic distance $d(u,v)$ is the smallest edge length of a $u$–$v$ path and the detour distance $D(u,v)$ is the greatest edge length of a simple $u$–$v$ path, with both diagonal values $0$. Here the distances tested are detour distances.
    
    A detour different-distance set is a nonempty proper subset $S$ of $V(G)$ such that for every $w\notin S$ and every pair of distinct $x,y\in S$ we have $D(w,x)\ne D(w,y)$. It is maximal if no detour different-distance set strictly contains it. The lower number $\mathrm{dd}_D(G)$ and upper number $\mathrm{DD}_D(G)$ are the minimum and maximum cardinalities of these inclusion-maximal sets.
