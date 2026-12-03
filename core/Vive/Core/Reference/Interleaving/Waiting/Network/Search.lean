-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Waiting.Network.Moves
import Vive.Analysis.Reachable

/-! Reachability over control and communication. Revisiting an existing
    state accounts for a loop. Recursive calls or launches can extend
    the tree indefinitely, so this analysis declines a repeated caller
    on a live path. The instruction-only check also handles recursion. -/
namespace Vive.Core.Reference.Interleaving.Waiting.Network

private def recursive : Cursor → List String → Bool
  | .done .., _ | .fault, _ => false
  | .run name _ _ ks, outer => decide (¬ (name :: ks.map Return.name ++ outer).Nodup)
  | .join name _ ks _ l r, outer =>
    let names := name :: ks.map Return.name ++ outer
    recursive l names || recursive r names

private def locations : Cursor → List String
  | .run name pc .. => [s!"{name}[{pc}]"]
  | .join _ _ _ _ l r => locations l ++ locations r
  | .done .. | .fault => []

def successors (p : Checked) (s : State) : Result (List State) :=
  if recursive s.1 [] then .error "nested calls or launches revisit a live procedure"
  else if stops p s.2 true s.1 || stops p s.2 false s.1 then
    .error ("the control graph admits simultaneous waits at " ++ String.intercalate ", " (locations s.1))
  else .ok (moves p s.2 s.1)

def initial (q : CheckedProc) : State :=
  let g := Runtime.Service.Grants.ofEntry q.decl.capabilities.entry.model
  (.run q.decl.name 0 (g.initial 17).2.1 [],signals g.shared)

def explore (p : Checked) (q : CheckedProc) : Result (List State) :=
  Analysis.Reachable.reachableFromRoots [initial q] (successors p)

end Vive.Core.Reference.Interleaving.Waiting.Network
