-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Tables
import Vive.Analysis.Reachable.Indexed
import Vive.Core.Loans.State

/-! Decide whether every possible parent of a projection reaches
    a declared lender through eligible descriptors. -/
namespace Vive.Core

/-- Follow only exact projections, stopping when a slot already meets the goal.
    A bound of one step per slot suffices for a simple path. -/
@[specialize] def BorrowPath.follows (via done : Nat → Bool) (slots : Array SlotState)
    (source fuel : Nat) : Bool :=
  done source || match fuel with
    | 0 => false
    | n+1 => match slots[source]? with
      | some (.borrowed parent _) => via source && follows via done slots parent n
      | _ => false

def BorrowPath.reaches (slots : Array SlotState) (root source : Nat) : Nat → Bool :=
  follows (fun _ => true) (root == ·) slots source

/-- A storage projection follows borrowed descriptors to the named roots.
    An owned position can depend on its anchor while its own fields live
    in separate storage. Such a position ends the path. -/
inductive CoveredBy (via : Nat → Bool) (slots : Array SlotState) (roots : List Nat) : Nat → Prop
  | named (mem : n ∈ roots) : CoveredBy via slots roots n
  | projection (loan : via n) (atSlot : slots[n]? = some (.borrowed parent field))
      (covered : CoveredBy via slots roots parent) : CoveredBy via slots roots n
  | choices (loan : via n) (atSlot : slots[n]? = some (.alternatives first second rest))
      (covered : ∀ p ∈ first :: second :: rest, CoveredBy via slots roots p) : CoveredBy via slots roots n

namespace CoveredBy

namespace Search

private abbrev Known := Std.HashSet Nat
private abbrev Users := Std.HashMap Nat (List Nat)

def parentsOf (f : Array SlotState) (i : Nat) : List Nat :=
  match f[i]? with
  | some (.borrowed k _) => [k]
  | some (.alternatives a b rest) => a :: b :: rest
  | _ => []

def enabled (via : Nat → Bool) (f : Array SlotState) (known : Known) (i : Nat) :=
  let ps := parentsOf f i
  !ps.isEmpty && ps.all known.contains && via i

/-- Each newly justified parent wakes its users. Only a fresh
    slot can expand, even when several parents queue the same user. -/
def walk (via : Nat → Bool) (frame : Array SlotState) (goal : Nat) (idx : Users) (todo : List Nat) (known : Known) : Bool :=
  if known.contains goal then true else match todo with
  | [] => false
  | i :: rest =>
    if !known.contains i && enabled via frame known i then
      let pending := idx.getD i [] ++ rest
      walk via frame goal idx pending (known.insert i)
    else walk via frame goal idx rest known
termination_by Analysis.Reachable.rank idx known todo
decreasing_by
  · rename_i hit
    exact Analysis.Reachable.expand_lt idx known rest (by simpa using (Bool.and_eq_true_iff.mp hit).1)
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)

def indexUsers (frame : Array SlotState) :=
  Analysis.groupRows ((List.range frame.size).flatMap fun i => (parentsOf frame i).map (·,i)) id

end Search

open Search

def check (via : Nat → Bool) (frame : Array SlotState) (roots : List Nat) (source : Nat) := Id.run do
  if roots.contains source then return true
  let known := Std.HashSet.ofList roots
  -- Follow exact links until every parent of the current slot is named.
  -- More complex alternatives still use the general worklist.
  if BorrowPath.follows via (enabled via frame known) frame source frame.size then return true
  let users := indexUsers frame
  return walk via frame source users (roots.flatMap fun i => users.getD i []) known

def accepts := check

end CoveredBy
end Vive.Core
