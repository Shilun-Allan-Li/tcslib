# GraphTheory

Verified graph theory and combinatorial optimization modules in `TCSlib`.

## Layout

- `Kruskal.lean` / `Kruskal/`: executable Kruskal's algorithm with union-find correctness, spanning property, and optimality (Harsha Polavaram).
- `Bridge/Kruskal.lean`: bridge from `Kruskal` to Mathlib's `SimpleGraph`, proving acyclicity (`IsAcyclic`), spanning tree (`IsTree`), and `SimpleGraph` weight optimality.
- `Flow.lean` / `Flow/`: clean-room network flows (skew-symmetric integer flows, s-t cuts, residual graphs, computable BFS augmenting path search, executable Ford–Fulkerson, Augmenting Path Theorem, and Max-Flow Min-Cut with Integrality).
- `KargerMinCut.lean` / `KargerMinCutTrace.lean`: Karger's randomized minimum cut algorithm (Joon Kim).

## Historical note

The legacy 12-chapter Bondy & Murty sorry-skeletons (`TCSlib/GraphTheory/Core/`, 575 `sorry`s, 12 cross-chapter name collisions, 0 downstream imports) were retired in favor of self-contained, 0-`sorry`, `TCSlib.lean`-integrated modules. Full history remains preserved in git (see commit `3a211c0cd` and prior commits).
