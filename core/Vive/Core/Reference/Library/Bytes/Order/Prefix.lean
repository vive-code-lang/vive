-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Order.Chunk
import Vive.Core.Reference.Library.Body

/-! The equal-length comparison worker. All six probe sites share
    the same three-instruction contract. Its input invariant records
    how far the program has examined without finding a mismatch. -/
namespace Vive.Core.Reference.Library.Bytes.Order.PrefixWorker
open Machine

private def reads (pc success : Nat) (i : Arg) (width : ByteLayout) : List Instr :=
  [.step (.byteLoad 6 0 i width) (pc+1) 43,
   .step (.byteLoad 7 1 i width) (pc+2) 43,
   .step (.cmp .eq (.reg 6) (.reg 7)) success 36]

private def increment (n : UInt64) (next : Nat) : Instr := .step (.bin .add 5 (.reg 5) (.lit n)) next next

private def less (proc : CheckedProc) (pc : Nat) (a b : Arg) (y n : Nat) : Instr :=
  match proc.code[pc]? with
  | some (.step (.cmp .le ..) ..) => .step (.cmp .le b a) n y
  | _ => .step (.cmp .lt a b) y n

private def code (proc : CheckedProc) : List Instr :=
  List.flatten [
    [.step (.len 3 0) 1 1, .step (.len 4 1) 2 2, .step (.cmp .eq (.reg 3) (.reg 4)) 3 43,
     .step (.set 5 (.lit 0)) 4 4, less proc 4 (.reg 3) (.lit 8) 30 5],
    reads 5 8 (.lit 0) .u64be,
    [.step (.set 5 (.lit 8)) 9 9,
     less proc 9 (.reg 3) (.lit 136) 10 30,
     .step (.bin .sub 8 (.reg 3) (.lit 8)) 11 11,
     less proc 11 (.reg 5) (.reg 8) 12 27,
     .step (.bin .sub 9 (.reg 8) (.lit 8)) 13 13,
     less proc 13 (.reg 5) (.reg 9) 14 23],
    reads 14 17 (.reg 5) .u64be, [increment 8 18],
    reads 18 21 (.reg 5) .u64be, [increment 8 22,.jump 13,less proc 23 (.reg 5) (.reg 8) 24 27],
    reads 24 27 (.reg 5) .u64be, reads 27 39 (.reg 8) .u64be,
    [less proc 30 (.reg 5) (.reg 3) 31 39], reads 31 34 (.reg 5) .u8,
    [increment 1 35,.jump 30,less proc 36 (.reg 6) (.reg 7) 37 41,
     .step (.set 2 (.lit 0)) 38 38,.ret true,
     .step (.set 2 (.lit 1)) 40 40,.ret true,
     .step (.set 2 (.lit 2)) 42 42,.ret true,.ret false]]

abbrev Certificate (proc : CheckedProc) := Body proc (code proc) 7

def certify? [DecidableEq Instr] (proc : CheckedProc) : Option (PLift (Certificate proc)) := body? proc (code proc) 7

def args (p : Pair) : Slots := #[view p.left,view p.right,none]

def outputs (p : Pair) (result : UInt64) : Slots := #[view p.left,view p.right,word result]

def budget (p : Pair) := 6*p.common+8

structure Ready (p : Pair) : Prop where
  left : p.left.length = p.common
  right : p.right.length = p.common
  size : p.common < UInt64.size

structure Selectors where
  last : Option Value := none
  pair : Option Value := none

structure Probe where
  left : Option Value := none
  right : Option Value := none

def work (p : Pair) (i : Nat) (sel : Selectors) (t : Probe) : Slots :=
  #[view p.left,view p.right,none,word p.common.toUInt64,word p.common.toUInt64,word i.toUInt64,
    t.left,t.right,sel.last,sel.pair]

abbrev Done (k : Checked) (policy : RunPolicy) (proc : CheckedProc) (p : Pair)
    (fuel pc i : Nat) (sel : Selectors) (t : Probe) :=
  Returns k policy fuel ⟨proc,pc,work p i sel t⟩ p.memory true (outputs p p.prefixOrder) p.memory

private theorem literal (at_ : proc.code[pc]? = some (.step (.set 2 (.lit v)) j j))
    (stop : proc.code[j]? = some (.ret true)) (p : Pair) (eq : v = p.prefixOrder) :
    Done k policy proc p 2 pc i sel t := by
  let s := work p i sel t
  refine ⟨s.set! 2 (word v),?_,?_⟩
  · exact (step (ok := true) at_ rfl).trans (ret stop)
  · rw [←eq]; rfl

theorem equal (cert : Certificate proc) (p : Pair) (h : p.first = p.common) : Done k policy proc p 2 39 i sel t :=
  literal (cert.site 39) (cert.site 40) p ((p.prefix_eq.mpr h).symm)

theorem test (op : proc.code[pc]? = some (less proc pc a b y n))
    (one : readArg (work p i sel t) a = .ok x) (two : readArg (work p i sel t) b = .ok z)
    (expected : IR.Cmp.lt.eval x z = ok)
    (done : Done k policy proc p fuel (if ok then y else n) i sel t) :
    Done k policy proc p (fuel+1) pc i sel t := by
  unfold less at op
  split at op
  · have inverse : IR.Cmp.le.eval z x = !ok := by
      simp [←expected,IR.Cmp.eval,UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt,←decide_not,Nat.not_lt]
    have next : Done k policy proc p fuel (if !ok then n else y) i sel t := by cases ok <;> exact done
    exact next.before (step (ok := !ok) op
      (by simp [runOp,one,two,inverse,bind,Except.bind,pure,Except.pure]))
  · exact done.before (step op (by simp [runOp,one,two,expected,bind,Except.bind,pure,Except.pure]))

private theorem unequal (cert : Certificate proc) (p : Pair) (x y : UInt64) (h : choice x y = p.prefixOrder) :
    Done k policy proc p 3 36 i sel ⟨word x,word y⟩ := by
  have op : proc.code[36]? = some (less proc 36 (.reg 6) (.reg 7) 37 41) := cert.site 36
  by_cases lt : x < y
  · rw [choice,if_pos lt] at h
    exact test op rfl rfl (decide_eq_true lt) (literal (cert.site 37) (cert.site 38) p h)
  · rw [choice,if_neg lt] at h
    exact test op rfl rfl (decide_eq_false lt) (literal (cert.site 41) (cert.site 42) p h)

private theorem load (bound : j < UInt64.size) (room : j+w.bytes ≤ v.length)
    (src_ : readByteView s src = .ok v) (index : readArg s a = .ok j.toUInt64) :
    runOp policy s m (.byteLoad dst src a w) = .ok ⟨true,s.set! dst (word (v.wordAt m j w)),m⟩ := by
  have ok : ¬j+w.bytes > v.length := Nat.not_lt.mpr room
  simp [runOp,src_,index,UInt64.toNat_ofNat_of_lt' bound,ok,bind,Except.bind,pure,Except.pure]

structure Block (proc : CheckedProc) (pc : Nat) (a : Arg) (w : Width) (yes : Nat) : Prop where
  left : proc.code[pc]? = some (.step (.byteLoad 6 0 a w.layout) (pc+1) 43)
  right : proc.code[pc+1]? = some (.step (.byteLoad 7 1 a w.layout) (pc+2) 43)
  test : proc.code[pc+2]? = some (.step (.cmp .eq (.reg 6) (.reg 7)) yes 36)

/-- The continuation is needed only on equality, where the new known
    prefix extends up to the probe's whole width. -/
theorem probe (cert : Certificate proc) (block : Block proc pc a w yes) (ready : Ready p)
    (start : j ≤ p.first) (inside : j+w.size ≤ p.common) (fuel : 3 ≤ cost)
    (index : ∀ t, readArg (work p i sel t) a = .ok j.toUInt64)
    (next : j+w.size ≤ p.first → ∀ t, Done k policy proc p cost yes i sel t) :
    Done k policy proc p (cost+3) pc i sel t := by
  let x := p.left.wordAt p.memory j w.layout
  let y := p.right.wordAt p.memory j w.layout
  let s := work p i sel
  let u := Probe.mk (word x) t.right
  let v := Probe.mk (word x) (word y)
  have le : j < UInt64.size := by have := ready.size; omega
  have l : j+w.layout.bytes ≤ p.left.length := ready.left.symm ▸ inside
  have r : j+w.layout.bytes ≤ p.right.length := ready.right.symm ▸ inside
  have read : run k policy proc p.memory (cost+3) pc (s t) =
      run k policy proc p.memory cost (if x = y then yes else 36) (s v) := by
    calc
      _ = run k policy proc p.memory (cost+2) (pc+1) (s u) :=
        step (ok := true) block.left (load le l rfl (index t))
      _ = run k policy proc p.memory (cost+1) (pc+2) (s v) :=
        step (ok := true) block.right (load le r rfl (index u))
      _ = run k policy proc p.memory cost (if IR.Cmp.eq.eval x y then yes else 36) (s v) := step block.test rfl
      _ = _ := by simp [IR.Cmp.eval]
  rcases p.chunk w start inside with ⟨eq,known⟩ | ⟨diff,answer⟩
  · rw [if_pos (show x = y from eq)] at read
    exact (next known _).before read
  · rw [if_neg (show x ≠ y from diff)] at read
    exact ((unequal cert p x y answer).extend fuel).before read

theorem add (op : proc.code[pc]? = some (increment n.toUInt64 next))
    (done : Done k policy proc p fuel next (i+n) sel t) : Done k policy proc p (fuel+1) pc i sel t := by
  have sum : (i+n).toUInt64 = IR.Bin.add.eval i.toUInt64 n.toUInt64 := by simp [IR.Bin.eval]
  exact done.before (step (ok := true) op (by unfold work; rw [sum]; rfl))

end Vive.Core.Reference.Library.Bytes.Order.PrefixWorker
