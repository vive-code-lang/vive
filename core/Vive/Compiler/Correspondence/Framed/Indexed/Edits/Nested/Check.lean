-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested.Normalize
import Vive.Compiler.Correspondence.Regions.Travel

/-! Verify a physical path from the prepared operands to their
    lexical continuation for every possible selection outcome. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
open Core
open Frame.Order (Reached)
open Region.Reference (Travel Test travel?)

structure Landed (p : Frame.Order.Program) (q : CheckedProc) (a : Plan) (t : Trial)
    (pc : Nat) (s : Workers.Frame) (m : Nat) : Prop where
  target : Reached p q (a.target t.ok) pc
  value : Reference.Library.Adapter.Structured.slot s a.root = some t.next
  displaced : Reference.Library.Adapter.Structured.slot s a.item = some t.old

private def test (sites : Sites p q) (a : Plan) (t : Trial) : Test (Landed p q a t) := fun pc s _ =>
  if h : pc ∈ sites.pcs.lookup (a.target t.ok) ∧ Reference.Library.Adapter.Structured.slot s a.root = some t.next ∧ Reference.Library.Adapter.Structured.slot s a.item = some t.old then
    some ⟨(sites.pcs.reached ..).mp h.1,h.2.1,h.2.2⟩
  else none

def Segment (p : Frame.Order.Program) (q : CheckedProc) (a : Plan) (pc : Nat) (t : Trial) :=
  Travel t.world p.graph q (Landed p q a t) pc (a.frame (Frame.Homes.known q pc) q.decl.slots.length) 0

private def verify (sites : Sites p q) (a : Plan) (pc : Nat) :
    (ts : List Trial) → Result (PLift (∀ t ∈ ts, Nonempty (Segment p q a pc t)))
  | [] => .ok ⟨by simp⟩
  | t::ts => do
    let some proof := travel? (t.reader p.graph) q (test sites a t) pc (a.frame (sites.homes pc) q.decl.slots.length)
      | throw s!"different nested replacement at {pc} on branch {t.failed}"
    let rest ← verify sites a pc ts
    return ⟨List.forall_mem_cons.mpr ⟨⟨by simpa only [Segment,sites.known] using proof⟩,rest.down⟩⟩

structure Start (p : Frame.Order.Program) (q : CheckedProc) (a : Plan) (pc : Nat) : Prop where
  inputs : Usable p.graph q (states p.graph q) pc a
  attempts : ∀ t ∈ Trial.choices (a.normal (Frame.Homes.known q pc)), Nonempty (Segment p q a pc t)

private def starting (sites : Sites p q) (a : Plan) (pc : Nat) : Result (PLift (Start p q a pc)) := do
  if ready : Usable p.graph q sites.states pc a then
    let covers ← verify sites a pc (Trial.choices (a.normal (sites.homes pc)))
    return ⟨sites.flow ▸ ready,sites.known pc ▸ covers.down⟩
  else throw s!"missing nested assignment operands at {pc}"

def CheckedPlan (w : Store) (p : Frame.Order.Program) (q : CheckedProc) (arg : Assignment) (a : Plan) :=
  Declared w p q arg a ∧ ∀ pc, Reached p q arg.rhs.ready pc → Approach p q arg.rhs.ready (Start p q a) pc

def Certified (w : Store) (p : Frame.Order.Program) (q : CheckedProc) (arg : Assignment) :=
  Composite w → ∃ a, CheckedPlan w p q arg a

def check (w : Store) (p : Frame.Order.Program) (q : CheckedProc) (arg : Assignment)
    (sites : Thunk (Result (Sites p q))) : Result (PLift (Certified w p q arg)) := do
  if h : ¬Composite w then return ⟨fun ok => (h ok).elim⟩
  let plan ← resolve w p q arg
  let positions ← sites.get
  let route ← positions.each arg.rhs.ready _ (approach p q positions arg.rhs.ready _ (starting positions plan.val) q.code.size)
  return ⟨fun _ => ⟨plan.val,plan.property,route.down⟩⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
