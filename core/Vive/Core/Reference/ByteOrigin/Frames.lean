-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Position

namespace Vive.Core.Reference.ByteOrigin
open OctetLifetime (Counts Inventory resident resume active)
open OctetLifetime.Counts (add empty empty_add assoc)
open Machine (Frame Continuation)
open Interleaving.Hosted (SameSlots)
variable [Measure] {p : Checked} {q : CheckedProc} {f : Frame} {held outside : Counts} {args out : Slots} {post : Slots → Prop}

def Summary (p : Checked) (q : CheckedProc) (args out : Slots) := SameSlots q args out ∧ Returned p q args out

/-- Carry the sources of the callee's result back to the caller along
    with its suspended claims to temporary regions. -/
def stack (p : Checked) (outside : Counts) (post : Slots → Prop) : List Continuation → Counts → Bool → Slots → Prop
  | [],held,_,out => held = empty ∧ post out
  | k :: ks,held,tag,out =>
    let f := resume k tag out
    ∃ args hidden, Position p args (add hidden outside) f ∧ held = add (resident f) hidden ∧
      ∀ tag out, SameSlots f.proc f.slots out → Returned p f.proc args out → stack p outside post ks hidden tag out

def Context (p : Checked) (outside : Counts) (post : Slots → Prop) (args : Slots) (f : Frame) (ks : List Continuation) (held : Counts) :=
  ∃ hidden, Position p args (add hidden outside) f ∧ held = add (resident f) hidden ∧
    ∀ tag out, SameSlots f.proc f.slots out → Returned p f.proc args out → stack p outside post ks hidden tag out

def State (p : Checked) (outside : Counts) (post : Slots → Prop) (f : Frame) (ks : List Continuation) (held : Counts) :=
  ∃ args, Context p outside post args f ks held

theorem Context.position (h : Context p outside post args f ks held) :
    ∃ hidden, Position p args (add hidden outside) f ∧ held = add (resident f) hidden := by
  obtain ⟨hidden,pos,funds,_⟩ := h
  exact ⟨hidden,pos,funds⟩

theorem Context.prepare (h : Context p outside post args f ks held) (typed : Typed p f)
    (checked : validInputs (labels p f.proc f.pc) ids) (agree : aligned p f.proc child ids) (call : prepareCall f.slots ids ws = .ok (some (values,parents))) :
    Input p values (add held outside) (stride p child) := by
  obtain ⟨hidden,pos,rfl⟩ := h.position
  rw [assoc]
  exact pos.offers typed checked agree call

theorem Context.keep (h : Context p outside post args f ks held) (size : out.size = f.slots.size)
    (edge : active f.proc f.pc = active f.proc pc)
    (same : OctetLifetime.Same f.proc (active f.proc f.pc) f.slots out) (next : Continued p args f pc out) :
    State p outside post {f with pc,slots := out} ks held := by
  obtain ⟨hidden,pos,total,rest⟩ := h
  refine ⟨args,hidden,pos.keep size edge same next,?_,fun tag _ returned done => rest tag _ (same.input.trans returned) done⟩
  simpa [resident,←edge,same.locals] using total

theorem State.begin (plan : Plan p) (found : p.findProc? name = some q) (size : args.size = q.decl.args.length)
    (argsOk : Input p args (add held outside) (stride p q))
    (finish : ∀ tag out, Summary p q args out → stack p outside post ks held tag out) :
    State p outside post (Machine.frame q args) ks held := by
  have entry : active q 0 = [] := (plan.octets.body found).1
  refine ⟨args,held,.begin plan found size argsOk,?_,fun tag values h complete => finish tag values ⟨(SameSlots.entry size).trans h,complete⟩⟩
  simp [resident,Machine.frame,entry,OctetLifetime.locals,empty_add]

theorem State.start (plan : Plan p) (found : p.findProc? name = some q) (arity : args.size = q.decl.args.length)
    (init : Input p args outside (stride p q)) : State p outside (Summary p q args) (Machine.frame q args) [] empty :=
  .begin plan found arity (by rwa [empty_add]) (fun _ _ h => ⟨rfl,h⟩)

theorem State.leave (h : State p outside post f ks held) (typed : Typed p f) (site : f.proc.code[f.pc]? = some (.ret tag)) :
    stack p outside post ks held tag f.slots := by
  obtain ⟨_,hidden,here,rfl,rest⟩ := h
  simp only [resident,here.loans.body.done site,OctetLifetime.locals,empty_add]
  exact rest _ _ SameSlots.refl (here.origins.leave here.body site here.loans.body typed here.loans.width)

theorem Context.rejoin (h : Context p outside post args f ks held) (typed : Typed p f)
    (site : f.proc.code[f.pc]? = some (.step (.call name ts ids ws) y n)) (found : Machine.findProc p name = .ok child)
    (prep : prepareCall f.slots ids ws = .ok (some (actual,parents))) (returned : Summary p child actual out) (tag : Bool) :
    State p outside post (resume ⟨{f with slots := moveArgs f.slots ids},ids,parents,y,n⟩ tag out) ks held := by
  obtain ⟨_,pos,_⟩ := h.position
  obtain ⟨edge,keep⟩ := OctetLifetime.steady (op := .call name ts ids ws) rfl (pos.loans.body.edge site tag)
  exact h.keep (by simp [restoreArgs_size,moveArgs_size]) edge (OctetLifetime.receive keep found prep returned.1)
    (pos.returns typed site found prep returned.2 tag)

theorem Context.enter (h : Context p outside post args f ks held) (plan : Plan p) (typed : Typed p f)
    (site : f.proc.code[f.pc]? = some (.step (.call name ts ids ws) y n))
    (found : Machine.findProc p name = .ok child) (prep : prepareCall f.slots ids ws = .ok (some (actual,parents))) :
    State p outside post (Machine.frame child actual) (⟨{f with slots := moveArgs f.slots ids},ids,parents,y,n⟩ :: ks) held := by
  obtain ⟨_,pos,_⟩ := h.position
  have childInput := h.prepare typed (pos.body.arguments site) (pos.body.align site found) prep
  exact .begin plan (Interleaving.Hosted.found found) ((prepare_size prep).trans (pos.loans.body.arity site found)) childInput
    (fun tag _ done => h.rejoin typed site found prep done tag)

theorem Context.primitive (h : Context p outside post args f ks held) (typed : Typed p f)
    (inv : Inventory base m held) (site : f.proc.code[f.pc]? = some (.step op y n))
    (ran : runOp policy f.slots m op = .ok effect) :
    ∃ new, State p outside post {f with pc := if effect.ok then y else n,slots := effect.slots} ks new ∧
      Inventory base effect.mem new := by
  obtain ⟨hidden,pos,rfl,rest⟩ := h
  obtain ⟨update,kept,after⟩ := pos.primitive typed inv.focus site ran
  exact ⟨_,⟨args,hidden,update,rfl,fun tag _ same done => rest tag _ (kept.trans same) done⟩,after.join⟩

end Vive.Core.Reference.ByteOrigin
