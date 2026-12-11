-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Captured

/-! A captured word can arrive by reference. Its storage and the
    reference must survive the same interval before invocation. -/
namespace Vive.Compiler.Correspondence.Framed.Invocation
open Core Reference
open Frame (Lifetime)

/-- A word slot or a projected word needs a reference only if the
    actual slot expects one. An explicitly issued loan already supplies it. -/
def byReference (s : Frame.Script) (slot : Nat) (place : String) (access : InputAccess) : Bool :=
  let ref := s.frame.slots[slot]?.any (fun f => f.ty matches .ref .word)
  match access with
  | some (.loan,_) => false
  | some (.field,_) => ref
  | none => ref && match Capture.operand s place with
    | .ok (.reg src) => s.frame.slots[src]?.any (fun f => f.ty matches .word)
    | _ => false

def delivered (ref : Bool) (v : Reference.Value) := if ref then Reference.Value.reference v else v

def deliver (ref : Bool) (read_ : Result Reference.Value) := if ref then Reference.Value.reference <$> read_ else read_

theorem deliver_ok (ref : Bool) (v : Reference.Value) :
    deliver ref read_ = .ok (delivered ref v) ↔ read_ = .ok v := by
  cases ref <;> cases read_ <;> simp [deliver,delivered,Functor.map,Except.map]

private def loan (s : Frame.Script) (pc slot src : Nat) : Lifetime :=
  let use_ := s.loans.find? (fun u => u.saved == slot && u.place == src && u.stop == pc)
  ⟨.reg src,.reg slot,(use_.map (·.start)).getD pc,pc⟩

abbrev Prepared (p : Frame.Order.Program) (q : CheckedProc) (pc slot src : Nat) (ref : Bool) :=
  if ref then
    let lent := loan p.script pc slot src
    lent.Available p q (.selected .loan {}) ∧ {lent with saved := .reg src}.Available p q
  else src = slot

private theorem held {l : Lifetime} (h : l.Available p q mode)
    (visit : Capture.Record p q policy initial out events l.stop seen) :
    Lifetime.content out l.saved = mode.load (seen l.start).slots l.source := by
  have eq := (visit.at_ (l.point mode) h.point ⟨h.le,Nat.le_refl _⟩).2.2
  change (l.point mode).value l.stop out = (l.point mode).value l.start (seen l.start).slots at eq
  rwa [h.atLast,l.loadFirst mode] at eq

theorem Prepared.received {pc : Nat} (prepared : Prepared p q pc slot src ref)
    (visit : Capture.Record p q policy initial out events pc seen) :
    liveAt out slot = deliver ref (liveAt out src) := by
  cases ref with
  | false => cases prepared; rfl
  | true =>
    let start := (loan p.script pc slot src).start
    have value := held prepared.2 visit
    have issued := held prepared.1 visit
    change liveAt out src = liveAt (seen start).slots src at value
    change liveAt out slot = Reference.Value.reference <$> readPlace (seen start).slots src {} at issued
    rw [issued,value]
    unfold readPlace readRoot
    cases liveAt (seen start).slots src <;> rfl

end Vive.Compiler.Correspondence.Framed.Invocation
