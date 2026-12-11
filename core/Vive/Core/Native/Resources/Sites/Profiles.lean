-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification
import Vive.Certification.Traversal
import Vive.Core.Native.Resources.Sites.Packet

/-! Check every active code profile of a selected C definition.
A shared prologue and label table serves all its drop sites,
and a function without preprocessing is checked once. -/
namespace Vive.Core.Native.Resources.Sites

open C.Resources (Types)
open C.Service (Profile)
open C.WorkerSource (Function)

def Complete (e : Emitter) (types : Types) (sites : List Site) (raw : String) (profile : Profile) :=
  ∃ fn, C.WorkerSource.parse profile raw (signature e) = some fn ∧
    ∀ s ∈ sites, Required e.graph e.proc s.pc → Nonempty (Found e s types fn)

private def block (e : Emitter) (exclude : Exclude e.graph e.proc) (p : Profile)
    (method : (s : Site) → Result (Found e s types fn)) (s : Site) :
    Certification.Result (PLift (Required e.graph e.proc s.pc → Nonempty (Found e s types fn))) :=
  match method s with
  | .ok f => .ok ⟨fun _ => ⟨f⟩⟩
  | .error reason =>
    match exclude s.pc with
    | some h => .ok ⟨fun ran => (h.down ran).elim⟩
    | none => .error ⟨e.proc.decl.name,some s.pc,s!"{p.name}: {reason}"⟩

private def complete (e : Emitter) (types : Types) (sites : List Site) (raw : String)
    (exclude : Exclude e.graph e.proc) (profile : Profile) : Certification.Result (PLift (Complete e types sites raw profile)) :=
  match h : C.WorkerSource.parse profile raw (signature e) with
  | none => .error ⟨e.proc.decl.name,none,s!"{profile.name}: missing active C worker"⟩
  | some fn => do
    let proof ← Certification.all (block e exclude profile (query types e fn)) sites
    return ⟨⟨fn,h,proof.down⟩⟩

private def profiles (e : Emitter) (types : Types) (sites : List Site) (raw : String)
    (exclude : Exclude e.graph e.proc) : Certification.Result (PLift (∀ profile, Complete e types sites raw profile)) := do
  let test := complete e types sites raw exclude
  if same : raw.contains '#' = false then
    let proof ← test {}
    return ⟨fun p => by
      obtain ⟨fn,hit,found⟩ := proof.down
      exact ⟨fn,(C.WorkerSource.parse_plain same _ _).trans hit,found⟩⟩
  let proof ← Certification.all test Profile.all
  return ⟨fun p => proof.down _ (Profile.listed p)⟩

def Packets (e : Emitter) (types : Types) (sites : List Site) (defs : List String) :=
  ∀ s ∈ sites, Required e.graph e.proc s.pc → ∀ profile, Nonempty (Located e s types profile defs)

def capture (e : Emitter) (types : Types) (sites : List Site) (defs : List String)
    (exclude : Exclude e.graph e.proc) : Certification.Result (PLift (Packets e types sites defs)) := do
  if h : sites = [] then return ⟨by simp [Packets,h]⟩
  match definition : C.WorkerSource.definition defs (signature e) with
  | none => throw ⟨e.proc.decl.name,none,"missing destructor worker signature"⟩
  | some raw =>
    let proof ← profiles e types sites raw exclude
    return ⟨fun s member ran p => by
      obtain ⟨fn,hit,found⟩ := proof.down p
      obtain ⟨packet⟩ := found _ member ran
      exact ⟨⟨fn,by simp [C.WorkerSource.locate,definition,hit],packet⟩⟩⟩

end Vive.Core.Native.Resources.Sites
