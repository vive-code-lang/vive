-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Cursor.Open

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Cursor

open Traversal

def args (v : Arena) (r : UInt64) (k : Nat) (s : Tape) (pair : Option Value) :=
  #[ref v.object,some (image v r k s),pair]

def state (v : Arena) (r : UInt64) (k : Nat) (s : Tape) := (Bank.empty.set 0 (ref v.object)).set 1 (some (image v r k s))
abbrev output (v : Arena) (r : UInt64) (k : Nat) := binding v.toStore (visit v r k)

namespace Next

def code (get step : String) : List Instr :=
  [.step (.unpack 1 [4, 5, 6]) 1 1,
   .step (.cmp .eq (.reg 5) (.lit 0)) 7 2,
   .step (.call get [] [0, 5, 2] []) 3 7,
   .step (.borrow 3 0 ⟨true,[0]⟩) 4 4,
   .step (.call step [] [3, 4, 6, 5] []) 9 9,
   .step (.pack 1 [4, 5, 6]) 6 6,
   .ret true,
   .step (.pack 1 [4, 5, 6]) 8 8,
   .ret false,
   .step (.endLoans [3]) 10 10,
   .jump 5]

structure Layout (p : Checked) (q : CheckedProc) where
  get : Target p
  take : Target p
  body : Body q (code get.name take.name) 4
  reader : Body get.proc Handle.code 2
  advance : Side.Layout p take.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let a ← target p q 2
  let b ← target p q 4
  return ⟨a,b,(← body? q (code a.name b.name) 4).down,(← body? a.proc Handle.code 2).down,← Side.inspect p b.proc⟩

def open_ (v : Arena) (r : UInt64) (k : Nat) (s : Tape) :=
  (((Bank.empty.set 0 (ref v.object)).set 4 (some s.value)).set 5 (reg (handleAt v r k))).put 6 r

def Result (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (v : Arena) (r : UInt64) (k : Nat) (t : Tape) :=
  ∃ fuel out, Returns p pol fuel (Machine.frame q (args v r k t none)) m (visit v r k).isSome
    (args v r (after v r k) out (output v r k)) m ∧ Prepared v r out (after v r k) ∧ t.path.Same out.path ∧
      (visit v r k = none → out = t)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  (g : Layout p q) (v : Arena) (r : UInt64) (k : Nat) (s : Tape)
include g

private theorem empty (end_ : visit v r k = none) :
    ∃ cost, Returns p pol cost (Machine.frame q (args v r k s none)) m false (args v r k s none) m := by
  let a := state v r k s
  let b := open_ v r k s
  have flag : (handleAt v r k).toUInt64 = 0 := by simp [handleAt,end_]
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=7) (s:=a) ?_ rfl
  refine At.advance (g.body.site 0) (ok:=true) (t:=b) (after:=m) rfl ?_
  refine At.zero (g.body.site 1) _ rfl (fun _ => ?_) (fun no => (no flag).elim)
  refine At.advance (g.body.site 7) (ok:=true) (t:=a) (after:=m) rfl ?_
  exact At.finish (g.body.site 8) (args v r k s none) rfl ⟨rfl,rfl,rfl⟩

private theorem present (ready : Prepared v r s k) (hit : visit v r k = some i) :
    ∃ cost t, Returns p pol cost (Machine.frame q (args v r k s none)) m true
      (args v r (after v r k) t (ref (v.pair i))) m ∧ Prepared v r t (after v r k) ∧ s.path.Same t.path := by
  let val := ref (v.pair i)
  let h := handleAt v r k
  let j := after v r k
  have equal : handle v.toStore i = h := by simp [h,handleAt,hit]
  have fit := handle_ok (r:=r) ready.bound
  have ne : h ≠ 0 := by simp [←equal,handle]
  obtain ⟨_,got⟩ := Handle.worker (pol:=pol) (m:=m) (p:=p) g.reader (live ready.bound hit).1
  unfold Handle.args at got
  rw [equal] at got
  obtain ⟨_,t,step,ok,same⟩ := Side.worker (pol:=pol) (m:=m) g.advance v s r j h ready.ready
  have ran : ∃ fuel, Returns p pol fuel (Machine.frame q (args v r k s none)) m true (args v r j t val) m := by
    let b := open_ v r k s
    apply StructuralKeys.Owned.returns
    refine Produces.start g.body (n:=7) (s:=state v r k s) ?_ rfl
    refine At.advance (g.body.site 0) (ok:=true) (t:=b) (after:=m) rfl ?_
    refine testZero (g.body.site 1) fit rfl (fun inc => (ne inc).elim) (fun _ => ?_)
    refine At.call g.get (g.body.site 2) (·.set 2 val) got rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
    refine At.borrow (g.body.site 3) v.table rfl ?_
    refine At.call g.take (g.body.site 4) (fun b => (b.set 4 (some t.value)).set 5 (reg (handleAt v r j))) step rfl
      (by exact Nat.le_refl 4) (restore_pair (by simp) (by simp) rfl) ?_
    refine At.clear (g.body.site 9) 3 rfl (At.jump (g.body.site 10) ?_)
    refine At.advance (g.body.site 5) (ok:=true) (t:=(state v r j t).set 2 val) (after:=m) rfl ?_
    exact At.finish (g.body.site 6) (args v r j t val) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨cost,proof⟩ := ran
  exact ⟨cost,t,proof,ok,same⟩

theorem worker (ready : Prepared v r s k) : Result p pol q m v r k s := by
  unfold Result output
  cases sel : visit v r k with
  | none =>
    rw [show after v r k = k by simp [after,sel]]
    obtain ⟨fuel,ran⟩ := empty (pol:=pol) (m:=m) g v r k s sel
    exact ⟨fuel,s,ran,ready,.refl _,fun _ => rfl⟩
  | some i =>
    obtain ⟨fuel,out,ran,ok,same⟩ := present (pol:=pol) (m:=m) g v r k s ready sel
    exact ⟨fuel,out,ran,ok,same,by simp⟩

end Next

end Cursor

end ViveProofs.Libraries.BTree
