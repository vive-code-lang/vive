-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices

/-! Recover the authored request from the retained declarations.
    Its resolved handler and owner representation identify the exact
    generated worker selected by the lowering table. -/
namespace Vive.Compiler.Correspondence.Slices
open Core
open ExclusiveSlices (Authored EditOwner editOwner)

structure Request (a : Authored) (worker : String) where
  records : List Record
  proc : Proc
  member : proc ∈ a.scope.procs
  line : Line
  at_ : line ∈ proc.body.toList
  written : String
  owner : String
  rest : List String
  instruction : line.words = "edit.call" :: written :: owner :: rest
  target : String
  params : List String
  parsed : nameArg written = .ok (target,params)
  handler : Proc
  resolved : a.scope.resolveAt proc.layoutSite line.issuedIn target = .ok handler
  selected : a.edits[(handler.name,editOwner records proc owner)]? = some worker

def Request.kind (r : Request a worker) := editOwner r.records r.proc r.owner

private def request (records : List Record) (a : Authored) (d : Proc) (mem : d ∈ a.scope.procs)
    (l : Line) (at_ : l ∈ d.body.toList) : Option (Σ w, Request a w) :=
  match op : l.words with
  | "edit.call" :: written :: owner :: rest =>
    match parsed : nameArg written with
    | .ok (target,params) =>
      match resolved : a.scope.resolveAt d.layoutSite l.issuedIn target with
      | .ok handler =>
        match found : a.edits[(handler.name,editOwner records d owner)]? with
        | some name => some ⟨name,records,d,mem,l,at_,written,owner,rest,op,target,params,parsed,handler,resolved,found⟩
        | none => none
      | _ => none
    | _ => none
  | _ => none

def requests (records : List Record) (a : Authored) : Std.DHashMap String (Request a) := Id.run do
  if a.edits.isEmpty then return {}
  let mut byName : Std.DHashMap String (Request a) := {}
  for ⟨d,h⟩ in a.scope.procs.attach do
    for ⟨l,at_⟩ in d.body.toList.attach do
      if let some ⟨w,r⟩ := request records a d h l at_ then
        unless byName.contains w do byName := byName.insert w r
  return byName

end Vive.Compiler.Correspondence.Slices
