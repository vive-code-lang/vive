-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Analysis.Difference

namespace Vive.Core.GapPlan
open Analysis.Difference

/-- Facts at a PC name incoming SSA definitions. A demanded home without an
    SSA binding uses its frame coordinate. Including the home makes transport
    independently certifiable even for coalesced uses and programmatic graphs. -/
structure Names where
  sites : Nat
  row : Std.TreeMap Nat SSA.Value

private def stamp (sites : Nat) : SSA.Value → Option Nat
  | .input i => some (4*i)
  | .result pc i ok => some (4*(sites*i + pc) + (if ok then 1 else 2))
  | .param pc i => some (4*(sites*i + pc) + 3)
  | _ => none

@[inline] def Names.stamp? (names : Names) (i : Nat) := (names.row[i]?).bind (stamp names.sites)

@[inline] def key (names : Names) (i : Nat) : Value :=
  (names.stamp? i).elim (.word i) (.version i)

def atNames (names : Names) : Value → Value
  | .word i => key names i
  | v => v

/-- Arithmetic consumes entry names and defines a fresh result. Transfer to a
    successor publishes the result under its next SSA name (including a phi).
    Renaming is simultaneous. A backedge overwrites the previous dynamic phi. -/
structure EdgeTransfer where
  effect : Transfer
  writes : Option (List Nat)
  before : Names
  after : Names

def EdgeTransfer.wrote (t : EdgeTransfer) (i : Nat) := (t.writes.map (·.contains i)).getD true

def EdgeTransfer.renameWord (t : EdgeTransfer) (i : Nat) (v : Value) : Option Value :=
  let src := if t.wrote i then Value.result i else key t.before i
  let dst := key t.after i
  if v == src then some dst else if v == dst || v == .result i then none else some v

@[inline] def EdgeTransfer.rename (t : EdgeTransfer) : Value → Option Value
  | v@(.word i) | v@(.version i _) | v@(.result i) => t.renameWord i v
  | v => some v

/-- Recover the incoming name of a successor coordinate for diagnostics. -/
def EdgeTransfer.source (t : EdgeTransfer) : Value → Value
  | v@(.word i) | v@(.version i _) =>
    if v == key t.after i then (if t.wrote i then .result i else key t.before i) else v
  | v => v

/-- After applying the operation, an unwritten home with the same SSA
    definition keeps all its names. Fresh results still need publication. -/
@[inline] def EdgeTransfer.stable (t : EdgeTransfer) : Value → Bool
  | .zero | .extent _ => true
  | .result _ => false
  | .word i | .version i _ =>
    !t.wrote i && t.before.sites == t.after.sites && t.before.row[i]? == t.after.row[i]?

def EdgeTransfer.apply (t : EdgeTransfer) (f : Facts) :=
  let result := t.effect.apply f
  if result.gaps.all (fun e => t.stable e.low && t.stable e.high) &&
      result.definitions.all (fun d => t.stable d.result && t.stable d.low && t.stable d.high)
  then result else result.rename t.rename

end Vive.Core.GapPlan
