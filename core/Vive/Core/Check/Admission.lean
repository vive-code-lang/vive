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

private structure Reached where
  names : Std.HashSet String := {}
  records : List Record := []

/-- Collect whole declarations in traversal order, independent of catalog order.
    Distinct applications can reach different types even through phantom arguments. -/
private partial def nominal (records : Std.HashMap String Record) (seen : Reached) : Ty → Reached
  | .named n ts => Id.run do
    let seen := ts.foldl (nominal records) seen
    if seen.names.contains n then return seen
    let some r := records[n]? | return seen
    let seen := { names := seen.names.insert n, records := r :: seen.records : Reached }
    let seen := r.fields.foldl (fun acc f => nominal records acc f.ty) seen
    return r.anchor.elim seen (nominal records seen)
  | .host (.record n) | .host (.slice (.record n)) => nominal records seen (.named n [])
  | .view _ t | .array _ t | .destinations t | .destination t | .cell t | .buf t | .compact t | .ref t | .slice t | .slots t => nominal records seen t
  | _ => seen

def inputs (records : Std.HashMap String Record) (callees : Std.HashMap String Proc) (without : Std.HashSet String)
    (d body : Proc) (code : Array Instr) (preserved : List CallFrame.Claim := []) : Inputs := Id.run do
  let mut calls := []
  let mut called : Std.HashSet String := {}
  let mut types := (d.slots ++ body.slots).map (·.ty)
  for ins in code, pc in [:code.size] do
    if let .step (.call n ts ..) .. := ins then
      unless called.contains n do
        called := called.insert n
        let target := header callees[n]!
        calls := (target, without.contains n) :: calls
        types := target.args.map (·.ty) ++ types
      types := ts ++ types
    else if ins matches .step (.set _ (.lit _)) .. then
      -- A layout query can depend on a record that occupies no frame slot.
      if let some args := (d.body[pc]?).bind (·.resolvedCall) then types := args ++ types
  let reached := types.foldl (nominal records) {}
  return ⟨d, code, body, calls, reached.records, preserved⟩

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
