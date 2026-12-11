-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification
import Vive.Certification.Traversal
import Vive.Core.Native.Resources.Sites.Packet

/-! Check every active code profile of a selected C definition.
When profiles select identical source, all drop sites share the
same worker and certificate. -/
namespace Vive.Core.Native.Resources.Sites

open C.Resources (Types)
open C.Service (Profile)
open C.WorkerSource (Function)

private def Complete (e : Emitter) (types : Types) (sites : List Site) (parsed : Option Function) :=
  ∃ fn, parsed = some fn ∧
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

private def complete (e : Emitter) (types : Types) (sites : List Site)
    (exclude : Exclude e.graph e.proc) (profile : Profile) (parsed : Option Function) :
    Certification.Result (PLift (Complete e types sites parsed)) :=
  match parsed with
  | none => .error ⟨e.proc.decl.name,none,s!"{profile.name}: missing active C worker"⟩
  | some fn => do
    let proof ← Certification.all (block e exclude profile (query types e fn)) sites
    return ⟨⟨fn,rfl,proof.down⟩⟩

def Packets (e : Emitter) (types : Types) (sites : List Site) (defs : List String) :=
  ∀ s ∈ sites, Required e.graph e.proc s.pc → ∀ profile, Nonempty (Located e s types profile defs)

def capture (e : Emitter) (types : Types) (sites : List Site) (defs : List String)
    (exclude : Exclude e.graph e.proc) : Certification.Result (PLift (Packets e types sites defs)) := do
  if h : sites = [] then return ⟨by simp [Packets,h]⟩
  match definition : C.WorkerSource.definition defs (signature e) with
  | none => throw ⟨e.proc.decl.name,none,"missing destructor worker signature"⟩
  | some raw =>
    let proof ← C.WorkerSource.checkProfiles raw (signature e) (complete e types sites exclude)
    return ⟨fun s member ran p => by
      obtain ⟨fn,hit,found⟩ := proof.down p
      obtain ⟨packet⟩ := found _ member ran
      exact ⟨⟨fn,by simp [C.WorkerSource.locate,definition,hit],packet⟩⟩⟩

end Vive.Core.Native.Resources.Sites
