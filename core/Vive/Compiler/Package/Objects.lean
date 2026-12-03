-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable
import Vive.Core.IR.Program

namespace Vive.Compiler.Package
open Core

/-- An opaque worker's symbol names the native object supplied by its provider. -/
def installedSymbol? (q : CheckedProc) : Option String :=
  match q.decl.nativeLeaf with
  | some (.linked w) => some w.symbol
  | _ => none

def linkedObjects (byName : Std.HashMap String CheckedProc) : List String :=
  byName.fold (fun roots _ q => match installedSymbol? q with
    | some n => n :: roots
    | none => roots) []

/-- A local definition replaces the installed object at that symbol, ending
    this path through the archive's index. -/
def installedCalls (workers : Std.HashSet String)
    (objects : Std.HashMap String (List String)) (symbol : String) : List String :=
  if workers.contains symbol then [] else objects.getD symbol []

/-- Native objects can refer to workers outside the ordinary procedure graph.
    Mark their symbols so local replacements retain a linkable definition.
    With no archived calls there are no such boundaries to discover. -/
def nativeReferences (byName : Std.HashMap String CheckedProc) (workers : Std.HashSet String)
    (objects : Std.HashMap String (List String)) : Std.HashSet String :=
  if objects.isEmpty then {} else
    let refs := Analysis.Reachable.reachableFromRoots (linkedObjects byName)
      (fun n => .ok (installedCalls workers objects n))
    Std.HashSet.ofList (refs.toOption.getD [])

/-- Count distinct owning procedures before optional body imports. Several
    calls from one procedure and a helper's own recursion keep the same owner. -/
def workerOwners (byName : Std.HashMap String CheckedProc) (workers : List String)
    (materialized : Std.HashSet String) (dependencies : CheckedProc → List String) :
    Std.HashMap String (Option String) := Id.run do
  -- Compiler-generated local bodies inherit their concrete caller. A second
  -- caller changes their owner to none, which propagates sharing to their callees.
  let mut callers : Std.HashMap String (Option String) := {}
  let mut pending := workers.map fun n => (n, some n)
  while !pending.isEmpty do
    let (name, owner) := pending.head!
    pending := pending.tail!
    for n in dependencies byName[name]! do
      if owner == some n then continue
      let mut next := owner
      if let some previous := callers[n]? then
        if previous.isNone || previous == owner then continue
        next := none
      callers := callers.insert n next
      unless materialized.contains n do pending := (n,next) :: pending
  return callers

/-- Multiple host wrappers can name one scalar leaf. They share its object. -/
def hostCounts (names : List String) : Std.HashMap String Nat :=
  names.foldl (fun counts n => counts.insert n (counts.getD n 0 + 1)) {}

/-- Select the symbols with separate object files. A sole host wrapper can
    contain a scalar leaf that has no other callers. A private helper with
    one owner belongs in that owner's object unless a prebuilt object needs it. -/
def objectRoots (byName : Std.HashMap String CheckedProc) (workers exports hostLeaves : List String)
    (dependencies : CheckedProc → List String) (objects : Std.HashMap String (List String))
    (closed : Bool) : List String :=
  let materialized := Std.HashSet.ofList workers
  let required := (nativeReferences byName materialized objects).insertMany exports
  let hosts := hostCounts hostLeaves
  let callers := workerOwners byName workers materialized dependencies
  workers.filter fun n =>
    required.contains n || match hosts.getD n 0 with
      | 0 => (!closed && !byName[n]!.decl.isPrivate) || callers[n]?.join.isNone
      | 1 => callers.contains n
      | _ => true

end Vive.Compiler.Package
