-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.StorageProvider

/-! Host authority described by a selected procedure and its storage. -/
namespace Vive.Core

/-- Grants for the selected binding. A linked worker carries the
    transitive requirements of the object that supplied it. -/
def CheckedProc.providerGrants (q : CheckedProc) : List String :=
  match q.decl.nativeLeaf with
  | some (.assembly _) => ["asm:" ++ q.decl.origin]
  | some (.region ..) => ["region:" ++ q.decl.origin]
  | some (.external _) | some (.indirect _) | some (.ambient _) => [q.decl.origin]
  | some (.linked w) => w.grants
  | none => []

/-- Resolve only storage providers reachable through this graph's slot types. -/
def Checked.storageProviders (p : Checked) : Result (List (Record × StorageProvider)) := do
  let some select := StorageProvider.required? p.records | return []
  select (p.procs.flatMap fun q => q.decl.slots.map (·.ty))

end Vive.Core
