-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Reader
import ViveProofs.Surface.Frontend

namespace ViveProofs.Libraries.Resident.Family

structure Certificate (r : Family) (files : Vive.Source.Files) (root : String) where
  source : Surface.Translation files root
  verified : ∀ q ∈ source.selected.graph.procs, Verified r source.input.records source.selected.graph q

def Certificate.workers (g : Certificate r files root) := g.source.selected.graph.procs.filter r.applies

def certify (r : Family) (files : Vive.Source.Files) (root : String) : Except String (Certificate r files root) := do
  let src ← Surface.certify files root
  let h ← check r src.input.records src.selected.graph
  return ⟨src,h.down⟩

end ViveProofs.Libraries.Resident.Family
