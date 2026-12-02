-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Inspect
import Vive.Core.Reference.Interleaving.Hosted
import Vive.Core.Typing

namespace Vive.Compiler.ProofReport
open Core JsonOutput

private def claim (status : String) (theorems claims assumptions : List String) :=
  object [("status",encode status),("theorems",encode theorems),("claims",encode claims),
          ("assumptions",encode assumptions),("firstUnsupported",.null)]

def proved := claim "proved"
def conditional := claim "conditional"

def counted (result : Value) (counts : List (String × Value)) : Value :=
  match result with
  | .object fields => object (("counts",object counts) :: fields)
  | _ => result

def unsupportedAt (name : String) (d : Option Proc) (pc : Option Nat) (reason : String) : Value :=
  let line := pc.bind fun i => d.bind fun p => p.body[i]?
  let failure := object [("procedure",encode name),("sourceName",encode (d.map (·.sourceName))),
    ("location",encode (line.map (·.location) <|> d.map (·.location))),("pc",encode pc),
    ("instruction",encode (line.map (·.words))),("reason",encode reason)]
  object [("status",encode "unsupported"),("theorems",.array []),("claims",.array []),
    ("firstUnsupported",failure)]

def unsupported (graph : Checked) (name : String) (pc : Option Nat) (reason : String) :=
  unsupportedAt name ((graph.findProc? name).map (·.decl)) pc reason

abbrev TypeProof (graph : Checked) (root : String) :=
  Except Typing.Failure { notes // Typing.WellTyped graph root notes }

abbrev FrameProof (graph : Checked) (root : String) (hosted := false) :=
  Except Reference.FrameOccupancy.Composition.Failure
    (Reference.FrameOccupancy.Composition.Certificate (Inspect.declarations graph) graph root hosted)

abbrev TreeProof (graph : Checked) (root : String) :=
  Except Reference.FrameOccupancy.Composition.Failure
    (Reference.Interleaving.Hosted.Certificate (Inspect.declarations graph) graph root)

private def allowProviders
    (c : Reference.FrameOccupancy.Composition.Certificate source graph root) :
    Reference.FrameOccupancy.Composition.Certificate source graph root true :=
  ⟨c.names,c.root,by
    intro name member
    rcases c.bodies name member with ready | ⟨bad,_⟩
    · exact .inl ready
    · cases bad⟩

/-- The source and execution reports consume the same checked witnesses. -/
structure EntryChecks (graph : Checked) (root : String) where
  types : TypeProof graph root := Typing.certify graph root
  frame : FrameProof graph root := Reference.FrameOccupancy.Composition.certify (Inspect.declarations graph) graph root
  hosted : Option (FrameProof graph root true) :=
    if frame.isOk || !graph.procs.any (·.decl.nativeLeaf.isSome) then none
    else some (Reference.FrameOccupancy.Composition.certifySupplied (Inspect.declarations graph) graph root)

  tree : Option (TreeProof graph root) :=
    if let some given := hosted then some (given >>= Reference.Interleaving.Hosted.check)
    else if frame.isOk || graph.procs.any Parallel.hasGate then
      some (frame >>= (Reference.Interleaving.Hosted.check ∘ allowProviders))
    else none

end Vive.Compiler.ProofReport
