-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Frames

namespace Vive.Core.Reference.ByteOrigin
open Machine
open OctetLifetime (Inventory Counts Outcome stock)
open OctetLifetime.Counts (add)
variable [Measure] {p : Checked} {q : CheckedProc} {i j : Nat} {f : Frame} {args : Slots} {post : Slots → Prop} {outside base : Counts}

def Session (p : Checked) (outside : Counts) (post : Slots → Prop) (base : Counts)
    (f : Frame) (ks : List Continuation) (m : Memory) :=
  ∃ held, State p outside post f ks held ∧ Inventory base m held

theorem Session.initial (plan : Plan p) (found : p.findProc? name = some q) (arity : args.size = q.decl.args.length)
    (backing : Backing p args m (stride p q)) (packed : (OctetLifetime.store m).Packed) :
    Session p (stock m) (Summary p q args) (stock m) (frame q args) [] m :=
  ⟨_,.start plan found arity backing.input,.initial packed⟩

def After (p : Checked) (outside : Counts) (post : Slots → Prop) (base : Counts) : Next → Prop
  | .next f stack m => Session p outside post base f stack m
  | .stop outcome m => Outcome post base m outcome

private theorem Position.refused (pos : Position p args outside f)
    (site : f.proc.code[f.pc]? = some (.step (.call name ts ids ws) y n)) :
    Continued p args f n f.slots := by
  have known := pos.loans.body.route site
  cases found : p.findProc? name with
  | none => simp only [OctetLifetime.dispatch,found,Option.any_none] at known; contradiction
  | some q =>
    have proc : Machine.findProc p name = .ok q := by rw [Machine.findProc,found]
    apply Knows.widen _ (pos.body.step site false).2.2
    intro i member v got
    exact (pos.origins i member v got).move (call_arg proc)

theorem Session.machine (here : Session p outside post base f ks m) (plan : Plan p) (typed : Typed p f)
    (ran : advance p policy f ks m = .ok next) : After p outside post base next := by
  obtain ⟨held,⟨args,state⟩,inv⟩ := here
  obtain ⟨_,pos,_⟩ := state.position
  cases InstructionStep.observed ran with
  | fault site =>
    obtain ⟨_,records⟩ := Destruction.stack_accounts (f.unwinding :: ks.map Continuation.unwinding)
    obtain ⟨_,done⟩ := Destruction.fault_inventory p policy f ks m site records
    cases Except.ok.inj (ran.symm.trans done)
    exact ⟨held,inv.preserve (.ofRegions rfl rfl)⟩
  | jump site =>
    have old := pos.origins.widen (pos.body.jump site)
    exact ⟨_,state.keep rfl (pos.loans.body.jump site) (fun _ _ => rfl) old,inv⟩
  | ret site =>
    have finished := State.leave ⟨args,state⟩ typed site
    cases ks with
    | nil => exact ⟨finished.2,finished.1 ▸ inv⟩
    | cons => exact ⟨held,finished,inv⟩
  | op site raw => exact state.primitive typed inv site raw
  | refused site _ =>
    have edge := (OctetLifetime.steady (op := .call ..) rfl (pos.loans.body.edge site false)).1
    exact ⟨_,state.keep rfl edge (fun _ _ => rfl) (pos.refused site),inv⟩
  | @call name _ _ _ _ _ _ _ child site prepared found _ =>
    have selected : p.findProc? name = some child := Checked.findProc?_eq p name ▸ found
    have proc : Machine.findProc p name = .ok child := by rw [Machine.findProc,selected]
    exact ⟨held,state.enter plan typed site proc prepared,inv⟩

theorem Session.response (here : Session p outside post base f ks m) (typed : Typed p f)
    (site : f.proc.code[f.pc]? = some (.step (.call name ts ids ws) y n))
    (found : Machine.findProc p name = .ok child) (prep : prepareCall f.slots ids ws = .ok (some (actual,parents)))
    (returned : Answer p child actual m out) :
    Session p outside post base (Provider.resume f ids parents y n out) ks out.mem := by
  obtain ⟨held,⟨_,ctx⟩,inv⟩ := here
  exact ⟨held,ctx.rejoin typed site found prep ⟨returned.1.inputs,returned.2⟩ out.ok,inv.restored (returned.1.storage inv.packed)⟩

/-- Actual read, address, transfer and update operands are backed, even
    when the descriptor is a field of a nominal value or alternative. -/
def Reads (f : Frame) (m : Memory) :=
  ∀ {op y n}, f.proc.code[f.pc]? = some (.step op y n) →
    ∀ i ∈ uses op, ∀ v, Present f.slots[i]! v → Interleaving.valid m v

theorem Session.valid (here : Session p outside post (add outside other) f ks m) (typed : Typed p f)
    (allowed : validInputs (labels p f.proc f.pc) group) (mem : i ∈ group) (proj : Derived f.slots[i]! v (stride p f.proc i)) :
    Interleaving.valid m v := by
  obtain ⟨_,⟨_,hidden,pos,rfl,_⟩,inv⟩ := here
  have part := pos.available typed allowed mem proj
  apply bound.mp
  apply part.more
  intro r k
  rw [inv.accounts]
  unfold add
  omega

structure Spans (p : Checked) (f : Frame) (m : Memory) : Prop where
  registered : f.proc ∈ p.procs
  width : f.slots.size = f.proc.decl.slots.length
  body : Body p f.proc
  typed : Typed p f
  valid : ∀ {op y n}, f.proc.code[f.pc]? = some (.step op y n) →
    ∀ i ∈ uses op, ∀ v, Present f.slots[i]! v → Interleaving.valid m (span p f.proc i v)

theorem Spans.reads (h : Spans p f m) : Reads f m :=
  fun site i inside v hit => (Within.unscaled v p f.proc i).backed (h.valid site i inside v hit)

theorem Session.spans (here : Session p outside post (add outside other) f ks m) (typed : Typed p f) : Spans p f m := by
  have ⟨_,⟨_,_,pos,_⟩,_⟩ := here
  exact ⟨pos.registered, pos.loans.width, pos.body, typed, fun ins i member _ present => here.valid typed (pos.body.step ins true).1 member (.sized present _)⟩

theorem Session.reads (here : Session p outside post (add outside other) f ks m) (typed : Typed p f) : Reads f m :=
  (here.spans typed).reads

theorem Session.call (here : Session p outside post (add outside other) f ks m) (typed : Typed p f)
    (site : f.proc.code[f.pc]? = some (.step (.call name ts ids ws) y n))
    (prep : prepareCall f.slots ids ws = .ok (some (args,parents))) (read : Present args[j]! v) :
    Interleaving.valid m v := by
  have ⟨_,⟨_,_,pos,_⟩,_⟩ := here
  obtain ⟨i,at_,src⟩ := prepared (pos.body.projections site) prep read
  exact here.valid typed (pos.body.arguments site) (List.mem_of_getElem? at_) (src.then (Within.unscaled v p f.proc i))

theorem Session.transferred (here : Session p outside post (add outside other) f ks m) (typed : Typed p f)
    (site : f.proc.code[f.pc]? = some (.step (.call name ts ids ws) y n))
    (child : Machine.findProc p name = .ok q) (prep : prepareCall f.slots ids ws = .ok (some (args,parents))) (read : Present args[j]! v) :
    Interleaving.valid m (span p q j v) := by
  have ⟨_,⟨_,_,pos,_⟩,_⟩ := here
  obtain ⟨i,at_,src⟩ := prepared (pos.body.projections site) prep read
  simpa only [span,aligned_slot (pos.body.align site child) at_] using
    here.valid typed (pos.body.arguments site) (List.mem_of_getElem? at_) src

end Vive.Core.Reference.ByteOrigin
