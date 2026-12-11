-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.JsonOutput.Value

/-! The shape of a coverage verdict is independent of the certificate
    used to justify it. Keep graph execution and proof readers out of
    the shared JSON constructors. -/
namespace Vive.Compiler.ProofReport
open Core JsonOutput

abbrev Report := List String → List String → List String → Value

private def claim (status : String) (detail : Value) : Report := fun theorems claims assumptions =>
  object [("status",encode status),("theorems",encode theorems),("claims",encode claims),
          ("assumptions",encode assumptions),("firstUnsupported",detail)]

def proved := claim "proved" .null
def conditional := claim "conditional" .null
def refuted := claim "refuted" .null
def refutedAt := claim "refuted"

def withField (result : Value) (name : String) (extra : Value) : Value :=
  match result with
  | .object fields => object ((name,extra) :: fields)
  | _ => result

def counted (result : Value) (counts : List (String × Value)) :=
  withField result "counts" (object counts)

def failureAt (name : String) (d : Option Proc) (pc : Option Nat) (reason : String) : Value :=
  let line := pc.bind fun i => d.bind fun p => p.body[i]?
  object [("procedure",encode name),("sourceName",encode (d.map (·.sourceName))),
    ("location",encode (line.map (·.location) <|> d.map (·.location))),("pc",encode pc),
    ("instruction",encode (line.map (·.words))),("reason",encode reason)]

def unsupportedAt (name : String) (d : Option Proc) (pc : Option Nat) (reason : String) : Value :=
  let failure := failureAt name d pc reason
  object [("status",encode "unsupported"),("theorems",.array []),("claims",.array []),
    ("firstUnsupported",failure)]

def unsupported (graph : Checked) (name : String) (pc : Option Nat) (reason : String) :=
  unsupportedAt name ((graph.findProc? name).map (·.decl)) pc reason

end Vive.Compiler.ProofReport
