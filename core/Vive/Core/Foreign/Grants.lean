-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.StorageProvider

/-! Host authority described by a selected procedure and its storage. -/
namespace Vive.Core

/-- Grants for the selected binding. A linked worker carries the
    transitive requirements of the object that supplied it. -/
abbrev Proc.providerGrants (d : Proc) : List String :=
  match d.nativeLeaf with
  | some (.assembly _) => ["asm:" ++ d.origin]
  | some (.region ..) => ["region:" ++ d.origin]
  | some (.external _) | some (.indirect _) | some (.ambient _) => [d.origin]
  | some (.linked w) => w.grants
  | none => []

def CheckedProc.providerGrants (q : CheckedProc) := q.decl.providerGrants

/-- Resolve only storage providers reachable through this graph's slot types. -/
def Checked.storageProviders (p : Checked) : Result (List (Record × StorageProvider)) := do
  let some select := StorageProvider.required? p.records | return []
  select (p.procs.flatMap fun q => q.decl.slots.map (·.ty))

end Vive.Core
