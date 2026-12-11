-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.ScalarArray.Bindings

/-! The target can forward a copy of an array element into later operations.
    Reuse ordinary copy proofs wherever both slots are visible. -/

namespace Vive.Compiler.Optimization.ScalarArray
open Core Reference Correspondence.Frame FrameOccupancy.Composition

def nextCopies (width : Nat) (held : Homes.Facts) : Instr → Homes.Facts
  | .step op .. => Homes.update width op held
  | _ => held

theorem copiedAt (held : Homes.Holds copies t) (right : perform i policy t mem = .ok out) :
    Homes.Holds (nextCopies t.size copies i) out.slots := by
  cases i with
  | ret _ | fault => cases right
  | jump _ => cases right; exact held
  | step op y n =>
    cases raw : runOp policy t mem op <;> simp only [perform,raw,Except.map] at right <;> cases right
    exact Homes.evolved held raw

def extend (facts : Point) (copies : Homes.Facts) (m : Hidden) : Point :=
  if copies.isEmpty then facts else {facts with copies := Thunk.mk fun _ => Homes.filter m.visible copies ++ facts.copies.get}

private theorem sameValue (a : Arg) (visible : Visibility.argument m.visible a) (agree : Agree m s t) :
    Homes.meaning s a = Homes.meaning t a := by cases a <;> first | rfl | exact agree.live visible

theorem extended (known : Optimization.Holds facts s) (agree : Agree m s t) (extra : Homes.Holds copies t) :
    Optimization.Holds (extend facts copies m) s := by
  unfold extend; split <;> try exact known
  refine ⟨known.typed,?_,known.places,known.cells,known.intervals,known.fieldWords⟩
  rintro ⟨d,a⟩ hit
  rcases List.mem_append.mp hit with here | prior
  · obtain ⟨mem,both⟩ := List.mem_filter.mp here
    obtain ⟨visible,readable⟩ := Bool.and_eq_true_iff.mp both
    have input : Visibility.argument m.visible a := by cases a <;> exact readable
    exact (agree.live visible).trans ((extra _ mem).trans (sameValue a input agree).symm)
  · exact known.words _ prior

inductive Copy where
  | scalar (src : Nat)
  | word (value : Arg)

def Copy.op (c : Copy) (d : Nat) : Op :=
  match c with
  | .scalar s => .scalar d (.copy s)
  | .word a => .set d a

def Copy.arg : Copy → Arg
  | .scalar s => .reg s
  | .word a => a

def Copy.needsWord : Copy → Bool
  | .scalar _ => false
  | .word _ => true

private theorem Copy.runs (c : Copy) (read : Homes.meaning t c.arg = .ok v)
    (typed : c.needsWord → ∃ w, v = .word w) :
    runOp policy t mem (c.op d) = .ok ⟨true,t.set! d (some v),mem⟩ := by
  cases c with
  | scalar src =>
    change liveAt t src = .ok v at read
    simp only [op,runOp,scalarResult,read,bind,Except.bind,pure,Except.pure]
  | word a =>
    obtain ⟨w,rfl⟩ := typed rfl
    cases a with
    | lit w' => cases read; rfl
    | reg i =>
      change liveAt t i = .ok _ at read
      simp only [op,runOp,readArg,read,bind,Except.bind,pure,Except.pure]

def Copy.fromSlot (c : Copy) (f : Point) (m : Hidden) (i : Nat) :=
  Visibility.argument m.visible c.arg && (c.arg == .reg i || Homes.sameWord f.copies.get c.arg (.reg i)) &&
  decide (c.needsWord → WordOperand f.shape.get (.reg i))

theorem Copy.slot (c : Copy) (checked : c.fromSlot facts m item) (known : Optimization.Holds facts s)
    (agree : Agree m s t) (at_ : liveAt s item = .ok v) :
    runOp policy t mem (c.op d) = .ok ⟨true,t.set! d (some v),mem⟩ := by
  simp only [fromSlot,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at checked
  obtain ⟨⟨visible,alias⟩,typed⟩ := checked
  apply c.runs
  · rw [←sameValue _ visible agree]
    rcases alias with eq|eq
    · rw [eq]; exact at_
    · exact (Homes.same_value eq known.words).trans at_
  · intro req
    obtain ⟨_,shapes⟩ := known.typed
    obtain ⟨_,live,tag⟩ := shapes.operand (typed req)
    cases tag
    exact ⟨_,Except.ok.inj (at_.symm.trans live)⟩

private def wordLoan (f : Point) (ref : Nat) :=
  match f.shape.get[ref]!.kind with
  | some (.reference ty) => decide (FrameOccupancy.Composition.layout f.records ty = Layout.word)
  | _ => false

def Copy.fromLoan (c : Copy) (f : Point) (aliases : Homes.Facts) (home ref : Nat) :=
  Homes.sameWord aliases c.arg (.reg home) && (!c.needsWord || wordLoan f ref)

theorem Copy.loan (c : Copy) (checked : c.fromLoan facts copies home ref) (known : Optimization.Holds facts s)
    (extra : Homes.Holds copies t) (ptr : liveAt s ref = .ok (.reference v)) (at_ : liveAt t home = .ok v) :
    runOp policy t mem (c.op d) = .ok ⟨true,t.set! d (some v),mem⟩ := by
  obtain ⟨alias,typed⟩ := Bool.and_eq_true_iff.mp checked
  apply c.runs ((Homes.same_value alias extra).trans at_)
  intro need
  simp only [need,Bool.not_true,Bool.false_or] at typed
  unfold wordLoan at typed
  split at typed <;> try contradiction
  rename_i ty tag
  obtain ⟨_,shape⟩ := known.typed
  obtain ⟨_,live,kind⟩ := shape.operand (.inr tag)
  rw [ptr] at live
  cases live
  cases kind with
  | reference item =>
    rw [of_decide_eq_true typed] at item
    cases item
    exact ⟨_,rfl⟩

end Vive.Compiler.Optimization.ScalarArray
