-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Provider
import Vive.Core.Reference.ByteOrigin.Grants

namespace Vive.Core.Reference.ByteOrigin
open Machine (Frame)
open OctetLifetime (Counts resident active)
open OctetLifetime.Counts (add)
open Interleaving.Hosted (Stored SameSlots)
variable [Measure] {p : Checked} {f : Frame} {q : CheckedProc} {args result slots : Slots} {i : Nat}

/-- The funds outside this frame consist of occupied input regions
    and the outstanding loans of its suspended ancestors. -/
structure Position (p : Checked) (args : Slots) (outside : Counts) (f : Frame) : Prop where
  registered : f.proc ∈ p.procs
  body : Body p f.proc
  loans : OctetLifetime.Ready p f
  input : Input p args outside (stride p f.proc)
  origins : StoredAt p f.proc args f.pc f.slots

abbrev Typed (p : Checked) (f : Frame) := Stored p f.proc f.slots

theorem Position.begin (plan : Plan p) (found : p.findProc? name = some q)
    (size : args.size = q.decl.args.length) (input : Input p args outside (stride p q)) :
    Position p args outside (Machine.frame q args) :=
  ⟨List.mem_of_find?_eq_some (Checked.findProc?_eq p name ▸ found), plan.borrow.body found,(OctetLifetime.State.start (plan.octets.body found) size).1,input,(plan.borrow.body found).enter size⟩

theorem Position.available (h : Position p args outside f) (typed : Typed p f)
    (permitted : validInputs (labels p f.proc f.pc) ids) (member : i ∈ ids) (item : Derived f.slots[i]! v (stride p f.proc i)) :
    Supports (add (resident f) outside) v := by
  have roots := (h.origins.all h.loans.width typed).derived item
  exact roots.supports (read permitted member) h.input h.loans.bindings (OctetLifetime.active_nodup ..)

theorem Position.offers (h : Position p args outside f) (typed : Typed p f)
    (permitted : validInputs (labels p f.proc f.pc) ids) (agree : aligned p f.proc child ids) (prep : prepareCall f.slots ids ws = .ok (some (slots,parents))) :
    Input p slots (add (resident f) outside) (stride p child) := by
  refine ⟨?_,fun v lit => (h.input.lit v lit).plus⟩
  intro j v here
  obtain ⟨i,at_,source⟩ := prepared prep here
  exact h.available typed permitted (List.mem_of_getElem? at_)
    (source.scale _ _ (positive p f.proc i) (Nat.le_of_eq (aligned_slot agree at_).symm))

/-- The current set of loans remains live, so their interpretation
    under the caller's frame is preserved across this step. -/
def Continued (p : Checked) (args : Slots) (f : Frame) (pc : Nat) (slots : Slots) :=
  Knows p f.proc (selected p f.proc) (scope p f.proc args (active f.proc f.pc) f.slots) (roots (labels p f.proc pc)) slots

theorem Position.keep (h : Position p args outside f) (width : slots.size = f.slots.size)
    (edge : active f.proc f.pc = active f.proc pc)
    (same : OctetLifetime.Same f.proc (active f.proc f.pc) f.slots slots)
    (next : Continued p args f pc slots) :
    Position p args outside {f with pc,slots} := by
  refine ⟨h.registered, h.body,⟨h.loans.body,width.trans h.loans.width,?_⟩,h.input,?_⟩
  · change OctetLifetime.Holds f.proc slots (active f.proc pc)
    rw [←edge]; exact h.loans.bindings.transfer same
  · intro i tracked v known
    exact (next i tracked v known).rebase (fun _ landed =>
      same_scope (fun _ member => edge ▸ member) same.slot landed)

theorem Position.returns (h : Position p args outside f) (typed : Typed p f)
    (site : f.proc.code[f.pc]? = some (.step (.call name ts ids ws) y n))
    (found : Machine.findProc p name = .ok child) (prep : prepareCall f.slots ids ws = .ok (some (vals,parents)))
    (res : Returned p child vals result) (tag : Bool) :
    Continued p args f (if tag then y else n) (restoreArgs (moveArgs f.slots ids) ids (restoreParents parents result)) := by
  have all := h.origins.all h.loans.width typed
  have ready := ByteOrigin.returns all prep found (h.body.align site found) res (h.loans.body.arity site found)
  exact Knows.widen (fun i _ => ready i) (h.body.step site tag).2.2

theorem Position.primitive (h : Position p args outside f) (typed : Typed p f)
    (live : OctetLifetime.Inventory base m (resident f)) (site : f.proc.code[f.pc]? = some (.step op y n))
    (ran : runOp policy f.slots m op = .ok out) :
    let pc := if out.ok then y else n
    let next := {f with pc,slots := out.slots}
    Position p args outside next ∧ SameSlots f.proc f.slots out.slots ∧ OctetLifetime.Inventory base out.mem (resident next) := by
  obtain ⟨keep,bound,after⟩ := OctetLifetime.primitive h.loans.width h.loans.bindings live
    (OctetLifetime.active_nodup ..) (OctetLifetime.active_nodup ..) (h.loans.body.edge site out.ok) ran
  exact ⟨⟨h.registered, h.body,⟨h.loans.body,(run_size ran).trans h.loans.width,bound⟩,h.input,
    h.origins.primitive h.body h.loans.body h.loans.bindings live h.loans.width typed site ran⟩,keep,after⟩

/-- At use, each descriptor borrows a literal, an immutable image,
    an argument or an outstanding octet loan. -/
def Origin (p : Checked) (args : Slots) (f : Frame) (v : ByteView) :=
  (Literal p v ∨ Held v) ∨ (∃ i : Nat, Derived args[i]! v (stride p f.proc i)) ∨
    ∃ i ∈ active f.proc f.pc, ∃ outer parent data, OctetLifetime.Lent f.proc f.slots i outer parent data ∧ Within (OctetLifetime.physical f.proc i outer) v

theorem Position.origin (h : Position p args outside f) (typed : Typed p f)
    (site : f.proc.code[f.pc]? = some (.step op y n)) (member : i ∈ uses op) (item : Present f.slots[i]! v) :
    Origin p args f (span p f.proc i v) := by
  obtain ⟨x,mem,from_⟩ := h.origins.all h.loans.width typed i v item
  cases x with
  | arg i => exact .inr (.inl ⟨i,from_⟩)
  | literal => exact .inl (.inl from_)
  | held => exact .inl (.inr from_)
  | unresolved => exact (read (h.body.step site true).1 member mem).elim
  | loan i =>
    obtain ⟨on,view,loc,range⟩ := from_
    obtain ⟨_,parent,data,lent⟩ := h.loans.bindings i on
    cases Option.some.inj (lent.descriptor.symm.trans loc)
    exact .inr (.inr ⟨i,on,view,parent,data,lent,range⟩)

end Vive.Core.Reference.ByteOrigin
