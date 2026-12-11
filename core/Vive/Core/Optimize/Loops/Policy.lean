-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap

/-! Loop goals, prices and observed work exchanged by the optimizer,
    the loop report and saved profiles. -/
namespace Vive.Core.Loops

inductive Goal where | speed | size
  deriving BEq, Repr, Inhabited

def Goal.parse? : String → Option Goal
  | "speed" => some .speed
  | "size" => some .size
  | _ => none

inductive Kind where
  | ordered | span | lanes | affine | channels
  | structured | short | counted | strip | version
  | copy | repeatStore | move | countShifts | byteRun | record
  | finiteFma | linearFold | counterCycle | predicate | equalFields
  deriving BEq, Hashable, Repr, Inhabited

/-- Unqualified names used in reports and saved histories. -/
def Report.name [Repr α] (value : α) : String :=
  ((reprStr value).splitOn ".").getLast!

private def kindsByName : Std.HashMap String Kind :=
  let supported : List Kind := [.ordered,.span,.lanes,.affine,.channels,.structured,.short,.counted,.strip,
    .version,.copy,.repeatStore,.move,.countShifts,.byteRun,.record,.finiteFma,.linearFold,.counterCycle,
    .predicate,.equalFields]
  Std.HashMap.ofList (supported.map fun k => (Report.name k,k))

def Kind.parse? (name : String) : Option Kind := kindsByName[name]?

/-- The portable estimate counts issued operations. Calls include the transfer
    and return at the ABI boundary. A backend can supply its measured prices. -/
structure Prices where
  load : Nat := 1
  store : Nat := 1
  branch : Nat := 1
  call : Nat := 2
  convert : Nat := 1
  instructionBytes : Nat := 4
  deriving Inhabited, Repr

/-- Counts from the same target and concrete offer. Scalar steps include
    tails and bypassed entries. Replay steps count the observed scalar prefix
    of a rejected group, including the first refusal. -/
structure History where
  entries : Nat
  attempts : Nat
  committedGroups : Nat
  rejectedGroups : Nat
  replaySteps : Nat
  scalarSteps : Nat
  deriving Inhabited, Repr

abbrev Histories := Std.HashMap (Nat × Kind × Nat × Option Nat) History

structure Policy where
  prices : Prices := {}
  growthBytes : Option Nat := none
  histories : Histories := {}
  laneWidths : List Nat := []
  deriving Inhabited

abbrev PolicyFile := Std.HashMap String Policy

end Vive.Core.Loops
