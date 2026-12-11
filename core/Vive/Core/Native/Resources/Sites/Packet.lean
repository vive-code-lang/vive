-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Resources.Sites.Source
import Vive.C.Resources.Sites.Location
import Vive.Core.Native.ObjectC.Unit
import Vive.Core.Reference.Provider.History

/-! Bind an eligible source drop to a complete packet from the
active worker. Its typed receiver, callee and sole control
successor are checked against the planned emitter. -/
namespace Vive.Core.Native.Resources.Sites

open C.Resources.Sites (type? variables parse)
open C.Resources (Types)
open C.Service (Profile)
open C.WorkerSource (Function)
open Reference (Slots)
open Native.ObjectC (Check visit)
abbrev Call := C.Resources.Sites.Call

def Required (graph : Vive.Core.Checked) (q : CheckedProc) (pc : Nat) :=
  ∃ (start last : Slots) (policy : RunPolicy), ∃ supply, q.decl.slots.length ≤ start.size ∧
    Reference.Provider.History graph policy supply q start pc last

abbrev Exclude (graph : Vive.Core.Checked) (q : CheckedProc) :=
  (pc : Nat) → Option (PLift (¬Required graph q pc))

def parsed (fn : Function) (s : Site) :=
  C.WorkerSource.fromLabels parse fn.labels (C.label s.pc)

structure Found (e : Emitter) (s : Site) (types : Types) (fn : Function) where
  call : Call
  actual : parsed fn s = some call
  verifier : bound e s call
  type_ : type? types (variables (signature e) fn) call.place = some (e.layout.ctype s.ty)

structure Located (e : Emitter) (s : Site) (types : Types) (profile : Profile) (defs : List String) where
  fn : Function
  active : C.WorkerSource.locate defs profile (signature e) = some fn
  found : Found e s types fn

theorem Located.read (ok : Located e s types profile defs) : read e defs profile s = some ok.found.call := by
  obtain ⟨raw,get,seen⟩ := Option.bind_eq_some.mp ok.active
  unfold Sites.read C.WorkerSource.readAt C.WorkerSource.labelsAt
  rw [get]
  change (C.WorkerSource.functionAt profile raw (signature e)).bind _ = _
  unfold C.WorkerSource.functionAt
  rw [seen]
  exact ok.found.actual

theorem Located.origin (ok : Located e s types profile defs) :
    ∃ raw ∈ defs, ∃ tokens, C.WorkerSource.parse profile raw (signature e) = some ok.fn ∧
      ok.fn.labels.lookup (C.label s.pc) = some tokens ∧ parse tokens = some ok.found.call := by
  obtain ⟨raw,member,active⟩ := C.WorkerSource.located ok.active
  obtain ⟨tokens,lookup,parsed⟩ := Option.bind_eq_some.mp ok.found.actual
  exact ⟨raw,member,tokens,active,lookup,parsed⟩

def query (types : Types) (e : Emitter) (fn : Function) : (s : Site) → Result (Found e s types fn) :=
  let vars := variables (signature e) fn
  fun s =>
    match hit : parsed fn s with
    | none => .error "missing a complete C destructor call and jump"
    | some call =>
      if ok : bound e s call then
        if decl : type? types vars call.place = some (e.layout.ctype s.ty) then
          .ok ⟨call,hit,ok,decl⟩
        else .error "receiver C declaration differs from the slot type"
      else .error "receiver, destructor symbol or jump differs from the source drop"

end Vive.Core.Native.Resources.Sites
