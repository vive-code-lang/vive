-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Window

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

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

private def others (rs : List Record) (p : Checked) (q : CheckedProc) : (ops : List Reader) →
    Except String (PLift (∀ op ∈ ops, Found op rs p q))
  | [] => .ok ⟨by simp⟩
  | op::tail => do
    let one ← find op rs p q
    let rest ← others rs p q tail
    return ⟨by
      intro which mem
      rcases List.mem_cons.mp mem with rfl|more
      · exact one.down
      · exact rest.down _ more⟩

private def one (r : Family) (rs : List Record) (p : Checked) (q : CheckedProc) :
    Except String (PLift (Verified r rs p q)) := do
  let natural ← find r.ordinary rs p q
  let policy ← find r.supplied rs p q
  let extra ← others rs p q r.extra
  return ⟨⟨natural.down,policy.down,extra.down⟩⟩

private def each (r : Family) (rs : List Record) (p : Checked) : (qs : List CheckedProc) →
    Except String (PLift (∀ q ∈ qs, Verified r rs p q))
  | [] => .ok ⟨by simp⟩
  | q::qs => do
    let head ← one r rs p q
    let tail ← each r rs p qs
    return ⟨by
      intro worker h
      rcases List.mem_cons.mp h with rfl|rest
      · exact head.down
      · exact tail.down _ rest⟩

structure Certificate (r : Family) (files : Vive.Source.Files) (root : String) where
  source : Surface.Translation files root
  verified : ∀ q ∈ source.selected.graph.procs, Verified r source.input.records source.selected.graph q

def Certificate.workers (g : Certificate r files root) := g.source.selected.graph.procs.filter r.applies

def check (r : Family) (rs : List Record) (p : Checked) := each r rs p p.procs

def certify (r : Family) (files : Vive.Source.Files) (root : String) : Except String (Certificate r files root) := do
  let src ← Surface.certify files root
  let h ← check r src.input.records src.selected.graph
  return ⟨src,h.down⟩

end Family

end ViveProofs.Libraries.Resident
