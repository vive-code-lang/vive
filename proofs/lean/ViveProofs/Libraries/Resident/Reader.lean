-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Core.IR.Program

namespace ViveProofs.Libraries.Resident

open Vive.Core

/-- Recognition of a specific named source operation. The witness
    describes a single concrete implementation in the selected graph. -/
structure Reader where
  name : String
  Witness : List Record → Checked → CheckedProc → Type
  inspect : (rs : List Record) → (p : Checked) → (q : CheckedProc) → Option (Witness rs p q)

structure Family where
  ordinary : Reader
  supplied : Reader
  extra : List Reader := []

namespace Family

def applies (r : Family) (q : CheckedProc) := q.decl.sourceName == r.ordinary.name || q.decl.sourceName == r.supplied.name ||
  r.extra.any fun op => q.decl.sourceName == op.name

abbrev Found (op : Reader) (rs : List Record) (p : Checked) (q : CheckedProc) :=
  q.decl.sourceName = op.name → Nonempty (op.Witness rs p q)

def find (op : Reader) (rs : List Record) (p : Checked) (q : CheckedProc) :
    Except String (PLift (Found op rs p q)) := do
  if name : q.decl.sourceName = op.name then
    let some worker := op.inspect rs p q | throw s!"{q.decl.name}: unsupported {op.name} worker"
    return ⟨fun _ => ⟨worker⟩⟩
  else
    return ⟨fun h => (name h).elim⟩

structure Verified (r : Family) (rs : List Record) (p : Checked) (q : CheckedProc) : Prop where
  natural : Found r.ordinary rs p q
  byOrder : Found r.supplied rs p q
  extra : ∀ op ∈ r.extra, Found op rs p q

private def one (r : Family) (rs : List Record) (p : Checked) (q : CheckedProc) :
    Except String (PLift (Verified r rs p q)) := do
  let natural ← find r.ordinary rs p q
  let policy ← find r.supplied rs p q
  let extra ← Vive.Certification.all (fun op => find op rs p q) r.extra
  return ⟨⟨natural.down,policy.down,extra.down⟩⟩

def check (r : Family) (rs : List Record) (p : Checked) :=
  Vive.Certification.all (one r rs p) p.procs

end Family

end ViveProofs.Libraries.Resident
