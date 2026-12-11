-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Fold
import Vive.Core.IR.Program
import Vive.Compiler.Package.Propagation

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

/-- A generated helper transmits its owner's identity to its callees.
    After a second owner it transmits a requirement for shared linkage. -/
inductive WorkerOwner where
  | missing
  | one (name : String)
  | shared
  deriving DecidableEq, Repr

/-- A recursive call from the current owner contributes no other owner. -/
def WorkerOwner.receive (n : String) (owner : WorkerOwner) :=
  if owner == .one n then WorkerOwner.missing else owner

def WorkerOwner.extend : WorkerOwner → WorkerOwner → Option WorkerOwner
  | _, .missing | .shared, _ => none
  | .missing, v => some v
  | .one a, .one b => if a == b then none else some .shared
  | .one _, .shared => some .shared

def placement (materialized : Std.HashSet String) (successors : String → List String) :
    Propagation WorkerOwner :=
  { empty := .missing, targets := successors
    fixed := fun n => if materialized.contains n then some (.one n) else none
    extend := fun n current offered => current.extend (offered.receive n) }

/-- Materialized workers offer their own identities to their callees.
    Generated helpers pass on the identities of the workers containing them. -/
def workerOwners (byName : Std.HashMap String CheckedProc) (workers : List String)
    (materialized : Std.HashSet String) (dependencies : CheckedProc → List String) :
    Std.HashMap String WorkerOwner :=
  (placement materialized fun name => dependencies byName[name]!).solve {} workers

/-- Count hosts that need each worker or state type. -/
def hostCounts [BEq α] [Hashable α] (names : List α) : Std.HashMap α Nat :=
  names.foldl (fun counts n => counts.insert n (counts.getD n 0 + 1)) {}

/-- Each host and each proposed object gives the workers it contains a
    common owner. A shared worker still starts its own group of callees. -/
def objectGroups (byName : Std.HashMap String CheckedProc) (workers : List String)
    (required : Std.HashSet String) (hosts : Std.HashMap String Nat)
    (callers : Std.HashMap String WorkerOwner) (closed : Bool) :=
  workers.filter fun n =>
    required.contains n || hosts.getD n 0 != 0 || (!closed && !byName[n]!.decl.isPrivate) ||
      !(callers.getD n .missing matches .one _)

/-- Keep the second worklist outside the filter, even after specialization. -/
@[noinline] def groupOwners (byName : Std.HashMap String CheckedProc) (workers : List String)
    (required : Std.HashSet String) (hosts : Std.HashMap String Nat)
    (callers : Std.HashMap String WorkerOwner) (closed : Bool)
    (dependencies : CheckedProc → List String) : Thunk (Std.HashMap String WorkerOwner) :=
  Thunk.mk fun _ =>
    let groups := objectGroups byName workers required hosts callers closed
    workerOwners byName groups (.ofList groups) dependencies

/-- Select separate objects. Several callers of a private helper can
    belong to one object. Propagate the groups once if such a helper occurs. -/
def objectRoots (byName : Std.HashMap String CheckedProc) (workers exports hostRoots : List String)
    (dependencies : CheckedProc → List String) (objects : Std.HashMap String (List String))
    (closed : Bool) : List String :=
  let materialized := Std.HashSet.ofList workers
  let required := (nativeReferences byName materialized objects).insertMany exports
  let hosts := hostCounts hostRoots
  let callers := workerOwners byName workers materialized dependencies
  let owners := groupOwners byName workers required hosts callers closed dependencies
  workers.filter fun n =>
    let owner := callers.getD n .missing
    required.contains n || match hosts.getD n 0 with
      | 0 => match owner with
        | .missing => true
        | .one _ => !closed && !byName[n]!.decl.isPrivate
        | .shared => !byName[n]!.decl.isPrivate || !(owners.get.getD n .missing matches .one _)
      | 1 => owner != .missing
      | _ => true

end Vive.Compiler.Package
