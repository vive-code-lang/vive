import Vive.Core.IR.ValueIdentity

open Vive.Core.IR.ValueIdentity

-- Each branch copies four slots from two independent inputs, then overwrites
-- both inputs. Compare every surviving pair with its concrete source on both
-- branches. One incoming class can split into two classes at the join.
private def source (pattern slot : Nat) := (pattern >>> slot) % 2

private def branch (pattern : Nat) : Facts :=
  forget ((List.range 4).foldl (fun facts i => copy facts i (4 + source pattern i)) empty) [4,5]

#guard (List.range 16).all fun left => (List.range 16).all fun right =>
  let joined := meet (branch left) (branch right)
  (List.range 4).all fun i => (List.range 4).all fun j =>
    let equal := source left i == source left j && source right i == source right j
    (representative joined i == representative joined j) == equal
