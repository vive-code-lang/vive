-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Sites.Concrete

/-! A fault instruction of the actual host graph has a source row
    in the rechecked input to location/operand allocation. -/
namespace ViveProofs.Diagnostics.Sites
attribute [local irreducible] Vive.Core.Admission.CallScope.apply
open Vive.Core

structure FaultRow (program : Checked) (root : String) (target : CheckedProc) (pc : Nat) where
  instances : List ProcInstance
  selected : KeyLower.concreteInstances program root = .ok instances
  recheck : Recheck program root instances
  worker : CheckedProc
  member : worker ∈ recheck.graph.procs
  retained : Identity worker target
  origin : Admission.Origin
  accepted : origin.Produces recheck.image.program true recheck.graph
  path : Path origin
  frame : origin.Frame worker path.candidate
  index : Nat
  line : Line
  original : path.resolver.decl.body[index]? = some line
  cause : path.code[index]? = some .fault
  words : line.words = ["fault"]
  current : target.decl.body[pc]? = some (path.placedLine .fault line)
  position : At (Fields.entry path.prepared.places path.resolver.decl)
    (Fields.steps path.prepared.places origin.scope path.resolver.decl path.code) index pc (pair .fault (path.placedLine .fault line))

/-- Each explicit fault has a row and the exact resolver position
    that supplied it, even on inputs constructed programmatically. -/
theorem faultRow {pc : Nat} (lower : lowerKeys input root = .ok g)
    (hit : q ∈ g.declineAssembly.procs) (site : q.code[pc]? = some .fault) :
    Nonempty (FaultRow input root q pc) := by
  obtain ⟨all,picked,spec,kept⟩ := keys lower
  obtain ⟨w,original,id_⟩ := kept q (declined hit site)
  have here : w.code[pc]? = some .fault := by rwa [id_.code] at site
  obtain ⟨o,accepted⟩ := spec.image.recheck_bodies spec.accepted
  obtain ⟨path_,frame,idx,line,src,ins,words,row,at_⟩ := finished accepted original here rfl
  rw [←id_.body] at row
  exact ⟨⟨all,picked,spec,w,original,id_,o,accepted,path_,frame,idx,line,src,ins,words,row,at_⟩⟩

end ViveProofs.Diagnostics.Sites
