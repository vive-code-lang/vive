-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Literals.Windows
import ViveProofs.Codes.Lookup.Execution

/-! Read the length comparison and each load and equality at its
    actual PC. A miss transfers to the next spelling with the
    caller's descriptor and result vacancy intact. -/
namespace ViveProofs.Codes.Lookup.Literals
open Vive.Surface.Frame.CodeLookup.Literals
open Vive.Core Reference

def Steps (q : CheckedProc) (key : Array UInt8) (miss pc : Nat) : List Nat → Prop
  | [] => True
  | pos::ps =>
    q.code[pc]? = some (.step (.byteLoad 3 0 (.lit pos.toUInt64) (layout key.size)) (pc+1) miss) ∧
    q.code[pc+1]? = some (.step (.cmp .eq (.reg 3) (.lit (value key pos))) (pc+2) miss) ∧
    Steps q key miss (pc+2) ps

instance stepDecision [DecidableEq Instr] (q : CheckedProc) (key : Array UInt8) (miss pc : Nat) (ps : List Nat) :
    Decidable (Steps q key miss pc ps) :=
  match ps with
  | [] => inferInstanceAs (Decidable True)
  | _::tail => by
    unfold Steps
    letI := stepDecision q key miss (pc+2) tail
    infer_instance

def frame (a : Input) (v : Option Value) : Slots :=
  #[Library.Bytes.view a.view,none,Library.word a.n,v]

def Finishes (p : Checked) (q : CheckedProc) (a : Input) (pc : Nat) (v : Option Value) (out : Option UInt64) :=
  ∃ fuel, Library.Returns p a.policy fuel ⟨q,pc,frame a v⟩ a.mem out.isSome (answer a.view out) a.mem

theorem refuse (site : q.code[pc]? = some (.ret false)) : Finishes p q a pc v none :=
  ⟨1,frame a v,Library.ret site,rfl⟩

theorem commit (site : q.code[pc]? = some (.step (.set 1 (.lit tag)) (pc+1) (pc+1)))
    (ret_ : q.code[pc+1]? = some (.ret true)) : Finishes p q a pc v (some tag) := by
  let out := (frame a v).set! 1 (Library.word tag)
  have wrote : runOp a.policy (frame a v) a.mem (.set 1 (.lit tag)) = .ok ⟨true,out,a.mem⟩ := rfl
  exact ⟨2,out,(Library.step site wrote).trans (Library.ret ret_),rfl⟩

theorem branch (site : q.code[pc]? = some (.step op yes no)) (ok : Prop) [Decidable ok]
    (test : runOp a.policy (frame a v) a.mem op = .ok ⟨decide ok,frame a v,a.mem⟩)
    (matched : ok → Finishes p q a yes v out) (missed : ¬ok → Finishes p q a no v out) :
    Finishes p q a pc v out := by
  have run_ : Finishes p q a (if decide ok then yes else no) v out := by
    by_cases h : ok
    · simpa [h] using matched h
    · simpa [h] using missed h
  obtain ⟨n,next⟩ := run_
  exact ⟨n+1,next.before (Library.step site test)⟩

private theorem byteRead (a : Input) (v) (room : pos + width n ≤ a.len) :
    runOp a.policy (frame a v) a.mem (.byteLoad 3 0 (.lit pos.toUInt64) (layout n)) =
      .ok ⟨true,frame a (Library.word (a.view.wordAt a.mem pos (layout n))),a.mem⟩ := by
  have pos_ : pos.toUInt64.toNat = pos := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega : pos ≤ a.len) a.sized)
  have ok : ¬ pos + width n > a.view.length := Nat.not_lt_of_le room
  have seen : readByteView (frame a v) 0 = .ok a.view := rfl
  have idx : readArg (frame a v) (.lit pos.toUInt64) = .ok pos.toUInt64 := rfl
  simp only [runOp,seen,idx,pos_,size,ok,↓reduceIte,bind,pure,Except.bind,Except.pure]
  rfl

theorem Steps.run (steps : Steps q key miss pc ps) (len : a.len = key.size) (valid : ps ⊆ positions key.size)
    (matched : (∀ pos ∈ ps, Checks a.mem a.view key pos) → ∀ v, Finishes p q a (pc+2*ps.length) v out)
    (missed : ¬ (∀ pos ∈ ps, Checks a.mem a.view key pos) → ∀ v, Finishes p q a miss v out) :
    ∀ v, Finishes p q a pc v out := by
  induction ps generalizing pc with
  | nil => exact matched (by simp)
  | cons pos rest ih =>
    obtain ⟨site,equal,tail⟩ := steps
    have room : pos + width key.size ≤ a.len := len.symm ▸ fits (valid (List.mem_cons_self ..))
    have cont : Finishes p q a (pc+1) (Library.word (a.view.wordAt a.mem pos (layout key.size))) out := by
      unfold Checks at matched missed
      refine branch equal (a.view.wordAt a.mem pos (layout key.size) = value key pos) rfl ?_ ?_
      · intro head
        refine ih tail (fun x h => valid (List.mem_cons_of_mem _ h)) ?_ ?_ _
        · intro after
          rw [show pc+2+2*rest.length = pc+2*(pos::rest).length by simp; omega]
          exact matched (List.forall_mem_cons.mpr ⟨head,after⟩)
        · intro failed
          exact missed (fun h => failed (List.forall_mem_cons.mp h).2)
      · intro wrong
        exact missed (fun h => wrong (h pos (List.mem_cons_self ..))) _
    intro v
    obtain ⟨fuel,h⟩ := cont
    exact ⟨fuel+1,h.before (Library.step site (byteRead a v room))⟩

end ViveProofs.Codes.Lookup.Literals
