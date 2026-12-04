-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Frames
import Vive.Core.Reference.Provider.Prefix

namespace Vive.Core.Reference.OctetLifetime
open Machine Counts
open Interleaving.Hosted (SameSlots)
variable {p : Checked} {q : CheckedProc} {f : Frame} {args : Slots} {post : Slots → Prop}

def Session (p : Checked) (post : Slots → Prop) (base : Counts) (f : Frame) (stack : List Continuation) (m : Memory) :=
  ∃ held, State p post f stack held ∧ Inventory base m held

theorem Session.initial (shape : Body p q) (arity : args.size = q.decl.args.length) (packed : (store m).Packed) :
    Session p (SameSlots q args) (stock m) (frame q args) [] m :=
  ⟨_,.start shape arity,.initial packed⟩

def Outcome (post : Slots → Prop) (base : Counts) (m : Memory) : Stop → Prop
  | .returned _ slots => post slots ∧ Inventory base m empty
  | .fault _ => ∃ remaining, Inventory base m remaining

def After (p : Checked) (post : Slots → Prop) (base : Counts) : Next → Prop
  | .next f stack m => Session p post base f stack m
  | .stop outcome m => Outcome post base m outcome

theorem Session.machine (here : Session p post base f ks m) (plan : Covers p)
    (did : advance p policy f ks m = .ok next) : After p post base next := by
  obtain ⟨held,state,inv⟩ := here
  cases InstructionStep.observed did with
  | fault site =>
    obtain ⟨_,records⟩ := Destruction.stack_accounts (f :: ks.map Continuation.caller)
    obtain ⟨_,done⟩ := Destruction.fault_inventory p policy f ks m site records
    cases Except.ok.inj (did.symm.trans done)
    exact ⟨held,inv.preserve (.ofRegions rfl rfl)⟩
  | jump site =>
    exact ⟨_,state.keep rfl (state.1.body.jump site) (fun _ _ => rfl),inv⟩
  | ret site =>
    have finished := state.leave site
    cases ks with
    | nil => exact ⟨finished.2,finished.1 ▸ inv⟩
    | cons => exact ⟨held,finished,inv⟩
  | op site ran => exact state.primitive inv site ran
  | refused site _ =>
    have edge := (steady (op := .call ..) rfl (state.1.body.edge site false)).1
    exact ⟨_,state.keep rfl edge (fun _ _ => rfl),inv⟩
  | @call name _ _ _ _ _ _ _ child site prepared found _ =>
    have selected : p.findProc? name = some child := Checked.findProc?_eq p name ▸ found
    have proc : Machine.findProc p name = .ok child := by rw [Machine.findProc,selected]
    exact ⟨held,state.enter plan site proc prepared,inv⟩

/-- A returning leaf keeps the forwarded descriptors and the physical
    extents. Arbitrary writes to the backing can be represented. -/
structure Response (callee : CheckedProc) (args : Slots) (m : Memory) (out : Effect) : Prop where
  inputs : SameSlots callee args out.slots
  storage : (store m).Packed → Restored m out.mem

theorem Response.ofContract (body : Body p q) (leaf : q.decl.nativeLeaf = some provider)
    (arity : args.size = q.decl.args.length) (answer : Provider.Contract shape q.decl args m out) : Response q args m out := by
  obtain ⟨_,_,published⟩ := answer.frame
  exact ⟨body.native leaf arity published,fun h =>
    ((Inventory.initial h).preserve (.ofWrites answer.edits.confined)).finished h⟩

theorem Session.response (here : Session p post base f ks m) (site : f.proc.code[f.pc]? = some (.step (.call name ts ids ws) y n))
    (found : Machine.findProc p name = .ok child) (preflight : prepareCall f.slots ids ws = .ok (some (actual,parents)))
    (returned : Response child actual m out) :
    Session p post base (Provider.resume f ids parents y n out) ks out.mem := by
  obtain ⟨held,state,inv⟩ := here
  exact ⟨held,state.rejoin site found preflight returned.inputs out.ok,inv.restored (returned.storage inv.packed)⟩

/-- A return in the currently executing frame consumes the live lease
    of that slot. This fact is available at arbitrary observed prefixes. -/
theorem Session.retiring (here : Session p post base f ks m) (site : f.proc.code[f.pc]? = some (.step (.returnOctets i src edit) y n))
    (ran : runOp policy f.slots m (.returnOctets i src edit) = .ok out) : Recovered f.proc f.slots m i edit out := by
  obtain ⟨_,state,inv⟩ := here
  have law := (Bool.and_eq_true_iff.mp (state.1.body.edge site out.ok)).1
  obtain ⟨kind,source,_,member,_⟩ := of_decide_eq_true law
  obtain ⟨_,local_⟩ := state.local inv
  exact recovered kind source state.1.bindings (active_nodup ..) member local_ ran

theorem Session.retiringElements (here : Session p post base f ks m)
    (site : f.proc.code[f.pc]? = some (.step (.object (.restore src i count elem edit)) y n))
    (ran : runOp policy f.slots m (.object (.restore src i count elem edit)) = .ok out) :
    elements? f.proc i = some (count,elem) ∧ RecoveredElements f.proc f.slots m i count elem edit out := by
  obtain ⟨_,state,inv⟩ := here
  have law := (Bool.and_eq_true_iff.mp (state.1.body.edge site out.ok)).1
  obtain ⟨kind,source,_,member,_⟩ := of_decide_eq_true law
  obtain ⟨_,local_⟩ := state.local inv
  exact ⟨kind,recoveredElements source state.1.bindings (active_nodup ..) member local_ ran⟩

theorem Session.live (here : Session p post base f ks m) (member : i ∈ active f.proc f.pc) :
    ∃ view parent original, Lent f.proc f.slots i view parent original ∧ Backed m (physical f.proc i view) := by
  obtain ⟨_,state,inv⟩ := here
  obtain ⟨v,parent,data,binding⟩ := state.1.bindings i member
  obtain ⟨_,local_⟩ := state.local inv
  exact ⟨v,parent,data,binding,binding.backed local_ (active_nodup ..) member⟩

end Vive.Core.Reference.OctetLifetime
