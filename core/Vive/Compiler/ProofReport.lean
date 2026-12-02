-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Inspect
import Vive.Core.Reference.FrameOccupancy.Composition
import Vive.Core.Typing

namespace Vive.Compiler.ProofReport
open Core JsonOutput

private def claim (status : String) (theorems claims assumptions : List String) :=
  object [("status",encode status),("theorems",encode theorems),("claims",encode claims),
          ("assumptions",encode assumptions),("firstUnsupported",.null)]

def proved := claim "proved"
def conditional := claim "conditional"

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

/-- The source and execution reports consume the same checked witnesses. -/
structure EntryChecks (graph : Checked) (root : String) where
  types : TypeProof graph root := Typing.certify graph root
  frame : FrameProof graph root := Reference.FrameOccupancy.Composition.certify (Inspect.declarations graph) graph root
  hosted : Option (FrameProof graph root true) :=
    if frame.isOk || !graph.procs.any (·.decl.nativeLeaf.isSome) then none
    else some (Reference.FrameOccupancy.Composition.certifySupplied (Inspect.declarations graph) graph root)

end Vive.Compiler.ProofReport
