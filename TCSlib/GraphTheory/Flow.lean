/-
Copyright (c) 2026 Angela Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Angela Wu
-/

import TCSlib.GraphTheory.Flow.Network
import TCSlib.GraphTheory.Flow.Cut
import TCSlib.GraphTheory.Flow.Residual
import TCSlib.GraphTheory.Flow.Search
import TCSlib.GraphTheory.Flow.FordFulkerson

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Network Flows and Max-Flow Min-Cut

A self-contained formalization of capacitated directed network flows, skew-symmetric
integer flows, `s`-`t` cuts, residual graphs, computable breadth-first simple augmenting
path search, and the executable integer Ford–Fulkerson algorithm culminating in the
Augmenting Path Theorem, the Max-Flow Min-Cut Theorem, and the Integrality Theorem.

## Contents

- `TCSlib.GraphTheory.Flow.Network`: directed capacitated `FlowNetwork`, skew-symmetric
  integer `NetFlow`, net outflow, `flowValue`, and outgoing capacity bound `outCapBound`.
- `TCSlib.GraphTheory.Flow.Cut`: `STCut`, `cutCapacity`, flow-cut identity
  (`flowValue_eq_netFlowAcross`), weak duality (`flowValue_le_cutCapacity`), and
  complementary slackness (`flowValue_eq_cutCapacity_iff`).
- `TCSlib.GraphTheory.Flow.Residual`: residual capacity `resCap`, residual reachability
  `resReach`, `reachableCut`, simple augmenting paths (`IsAugmentingPath`), bottleneck
  capacity, and computable flow augmentation (`augmentFlow`).
- `TCSlib.GraphTheory.Flow.Search`: `Classical`-free computable breadth-first search
  (`findAugmentingPath`) with soundness (`findAugmentingPath_sound`) and completeness
  (`findAugmentingPath_complete`).
- `TCSlib.GraphTheory.Flow.FordFulkerson`: fuel-bounded executable `fordFulkerson`,
  termination (`ffAux_not_resReach`), Augmenting Path Theorem
  (`isMaxFlow_iff_not_resReach`), and Max-Flow Min-Cut Theorem (`max_flow_eq_min_cut`).
-/
