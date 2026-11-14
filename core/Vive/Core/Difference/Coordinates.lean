-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Dependencies
import Vive.Core.IR.Program
import Vive.Analysis.Difference

namespace Vive.Core.GapPlan
open Analysis.Difference

/-- Facts at a PC name incoming SSA definitions. A demanded home without an
    SSA binding uses its frame coordinate. Including the home makes transport
    independently certifiable even for coalesced uses and programmatic graphs. -/
abbrev Names := Std.TreeMap Nat Nat

def key (names : Names) (i : Nat) : Value :=
  (names[i]?).elim (.word i) (.version i)

def atNames (names : Names) : Value → Value
  | .word i => key names i
  | v => v

private def stamp (sites : Nat) : SSA.Value → Option Nat
  | .input i => some (4*i)
  | .result pc i ok => some (4*(sites*i + pc) + (if ok then 1 else 2))
  | .param pc i => some (4*(sites*i + pc) + 3)
  | _ => none

def coordinates (g : SSA.Graph) (words : Std.HashSet Nat) : Array Names :=
  g.values.map fun row => row.foldl (init := {}) fun names home value =>
    if words.contains home then (stamp g.sites.size value).elim names (names.insert home) else names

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

def EdgeTransfer.rename (t : EdgeTransfer) : Value → Option Value
  | v@(.word i) | v@(.version i _) | v@(.result i) => t.renameWord i v
  | v => some v

/-- Recover the incoming name of a successor coordinate for diagnostics. -/
def EdgeTransfer.source (t : EdgeTransfer) : Value → Value
  | v@(.word i) | v@(.version i _) =>
    if v == key t.after i then (if t.wrote i then .result i else key t.before i) else v
  | v => v

def EdgeTransfer.apply (t : EdgeTransfer) (f : Facts) := (t.effect.apply f).rename t.rename

end Vive.Core.GapPlan
