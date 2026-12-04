-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Transactions.Sites

/-!
# Exclusive access to both transaction globals

Infer the likely transaction holder from the parsed call graph.
Every actual access must pass the check against the inferred
assignment in each enclosing parallel scope. The exact assignment
is constant at a site throughout execution, so two accesses in
opposing arms of that site cannot both have been admitted.
-/
namespace Vive.C.Service.Body.Scheduling.Transactions

open Vive.Runtime.Service (RunOptions)

private def reaches (known : List String) (block : Block) :=
  block.before.any (fun op => op matches .commit _) ||
    match block.last with
    | .invoke c => known.contains c.symbol
    | .fork s => known.contains s.left.call.symbol || known.contains s.right.call.symbol
    | op => (action (.inr op)).any Runtime.Transaction.Call.touches

private def close (defs : Definitions) : Nat → List String → List String
  | 0,xs => xs
  | n+1,xs =>
    let next := defs.filterMap fun fn =>
      if fn.proc.blocks.any (fun b => reaches xs b.2) then some fn.symbol else none
    if next == xs then xs else close defs n next

def users (defs : Definitions) := close defs defs.length []

def Held (writers : List String) (e : Mark) :=
  e.touches → ∀ arm ∈ e.arms, writers.contains arm.1.right = arm.2
instance : Decidable (Held ws e) := by unfold Held; infer_instance

theorem same_arm (left : Held writers e) (right : Held writers f)
    (use_ : e.touches) (also : f.touches) (a : (site,x) ∈ e.arms) (b : (site,y) ∈ f.arms) : x = y :=
  (left use_ _ a).symm.trans (right also _ b)

end Vive.C.Service.Body.Scheduling.Transactions
