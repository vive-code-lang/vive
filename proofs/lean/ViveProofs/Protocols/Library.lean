-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Reference.Source
import Vive.Core.Reference.Library.Protocols

/-! Capture a concrete protocol instance after source checking and
    monomorphization. The selected body can be an entry or a library
    method reached from that entry. -/
namespace ViveProofs.Protocols.Library

open Vive.Core

structure Body (files : Vive.Source.Files) (root name : String) where
  program : Checked
  compiled : ViveProofs.Protocols.Reference.graph files root = .ok program
  proc : CheckedProc
  found : program.findProc? name = some proc
  protocol : Vive.Core.Reference.Library.Protocols.Instance program proc

def select (files : Vive.Source.Files) (root name : String) : Result (Body files root name) :=
  match loaded : ViveProofs.Protocols.Reference.graph files root with
  | .error reason => .error reason
  | .ok p => match found : p.findProc? name with
    | none => .error s!"'{name}' is outside the selected graph"
    | some q => do
      let some result := Vive.Core.Reference.Library.Protocols.assess p q
        | throw s!"no library protocol for '{q.decl.sourceName}'"
      return ⟨p,loaded,q,found,← result⟩

theorem Body.behavior (b : Body files root name) :
    Vive.Core.Reference.Library.Dialogue.Implements b.program b.proc b.protocol.inputs b.protocol.script :=
  b.protocol.behavior

end ViveProofs.Protocols.Library
