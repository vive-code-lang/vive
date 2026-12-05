-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Graph
import Vive.Core.CallFrame

namespace Vive.Core.Admission

/-- The source callable frame and the independently admitted implementation.
    A refusal-free ordinary call can change which occupancy joins are legal. -/
structure Member where
  signature : Proc
  checked : CheckedProc
  withoutRefusal : Bool

structure Imports where
  members : List Member := []
  methods : MethodTable := []
  slices : List SliceInterface := []
  residents : List (String × ResidentCall) := []
  requirements : List Requirements.Fact := []

/-- Inputs actually used by body admission, after name and operand resolution.
    Source locations remain part of a cached body so diagnostics retain their origin. -/
structure Inputs where
  decl : Proc
  code : Array Instr
  body : Proc
  calls : List (Proc × Bool)
  records : List Record
  preserved : List CallFrame.Claim

def header (d : Proc) : Proc :=
  {d with
    body := #[], labels := [], locals := [], location := d.origin
    args := d.args.map fun s => {s with location := none}}

/-- Whole records reached from a frame may affect derived uses, typed places and cleanup. -/
private partial def nominal (records : List Record) (seen : List String) : Ty → List String
  | .named n ts => Id.run do
    let seen := ts.foldl (nominal records) seen
    if seen.contains n then return seen
    let some r := records.find? (·.name == n) | return seen
    return (r.fields.map (·.ty) ++ r.anchor.toList).foldl (nominal records) (n :: seen)
  | .host (.record n) | .host (.slice (.record n)) => nominal records seen (.named n [])
  | .view _ t | .array _ t | .destinations t | .destination t | .cell t | .buf t | .compact t | .ref t | .slice t | .slots t => nominal records seen t
  | _ => seen

def inputs (p : Program) (callees : Std.HashMap String Proc) (without : Std.HashSet String)
    (d body : Proc) (code : Array Instr) (preserved : List CallFrame.Claim := []) : Inputs := Id.run do
  let mut calls := []
  let mut types := (d.slots ++ body.slots).map (·.ty)
  for ins in code, pc in [:code.size] do
    if let .step (.call n ts ..) .. := ins then
      unless calls.any (fun (c : Proc × Bool) => c.1.name == n) do
        let target := header callees[n]!
        calls := (target, without.contains n) :: calls
        types := target.args.map (·.ty) ++ types
      types := ts ++ types
    else if ins matches .step (.set _ (.lit _)) .. then
      -- A layout query can depend on a record that occupies no frame slot.
      if let some args := (d.body[pc]?).bind (·.resolvedCall) then types := args ++ types
  let names := types.foldl (nominal p.records) []
  return ⟨d, code, body, calls, p.records.filter (names.contains ·.name), preserved⟩

/-- A cache receives compiler inputs and returns a previous result for equal inputs. -/
structure Memo where
  package : String := ""
  restore : Inputs → SSA.Signatures → Option CheckedProc := fun _ _ => none
  refine : CheckedProc → Std.HashSet String → Result CheckedProc := fun body _ => pure body
  /-- Scheduling hint. A cold admission expects no hits from `restore`. -/
  cold : Bool := false

structure Row where
  member : Member
  inputs : Inputs
  reused : Bool

end Vive.Core.Admission
