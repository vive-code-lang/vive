-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Header
import ViveProofs.Libraries.Resident.Capture

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

def Operation.reader (op : Operation) : Reader :=
  ⟨op.name,fun rs p q => Header rs p q op,fun rs p q => inspect rs p q op⟩

abbrev Verified (rs : List Record) (p : Checked) (q : CheckedProc) := ∀ op : Operation, Family.Found op.reader rs p q

def applies (q : CheckedProc) := [Operation.direction,.permutation,.sort].any (fun op => q.decl.sourceName == op.name)

private def each (rs : List Record) (p : Checked) : (qs : List CheckedProc) →
    Except String (PLift (∀ q ∈ qs, Verified rs p q))
  | [] => .ok ⟨by simp⟩
  | q::qs => do
    let d ← Family.find Operation.direction.reader rs p q
    let k ← Family.find Operation.permutation.reader rs p q
    let s ← Family.find Operation.sort.reader rs p q
    let t ← each rs p qs
    return ⟨by
      intro worker h op
      rcases List.mem_cons.mp h with rfl | rest
      · cases op with
        | direction => exact d.down
        | permutation => exact k.down
        | sort => exact s.down
      · exact t.down _ rest op⟩

def check (rs : List Record) (p : Checked) := each rs p p.procs

structure Certificate (files : Vive.Source.Files) (root : String) where
  source : Surface.Translation files root
  verified : ∀ q ∈ source.selected.graph.procs, Verified source.input.records source.selected.graph q

def Certificate.workers (g : Certificate files root) := g.source.selected.graph.procs.filter applies

def certify (files : Vive.Source.Files) (root : String) : Except String (Certificate files root) := do
  let src ← Surface.certify files root
  let h ← check src.input.records src.selected.graph
  return ⟨src,h.down⟩

end ViveProofs.Libraries.Resident.KeySort
