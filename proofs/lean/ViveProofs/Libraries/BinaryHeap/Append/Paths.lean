-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Append.Code

namespace ViveProofs.Libraries.BinaryHeap.Append

open Vive.Core Reference Library IndexedSort
variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {P : Post}

private theorem swapRuns (g : Body q swapCode 1) (a b : Value) :
    ∃ n, Returns p pol n (Machine.frame q #[some a,some b]) m true #[some b,some a] m := by
  apply Produces.returns
  let bank := fun i j => (Bank.empty.set i (some a)).set j (some b)
  refine Produces.start g (n:=3) (s:=bank 0 1) ?_ rfl
  refine At.advance (g.site 0) (ok:=true) (after:=m) (t:=bank 2 1) rfl ?_
  refine At.advance (g.site 1) (ok:=true) (after:=m) (t:=bank 2 0) rfl ?_
  refine At.advance (g.site 2) (ok:=true) (after:=m) (t:=bank 1 0) rfl ?_
  exact At.finish (g.site 3) #[some b,some a] rfl ⟨rfl,rfl,rfl⟩

theorem publish (one : q.code[i]?=some (.step (.pack 1 [5]) j j))
    (two : q.code[j]?=some (.step (.pack 0 [4]) t t)) (end_ : q.code[t]?=some (.ret ok))
    (x y : Value) (done : P ok (owners x y) m) : Runs p pol q m P i (stores x y) := by
  intro s
  refine Records.pack one [y] rfl ?_
  refine Records.pack two [x] rfl ?_
  exact At.finish end_ (owners x y) rfl done

theorem switch (g : Layout p q k) (x y : Value) (done : P true (owners y x) m) :
    Runs p pol q m P 27 (stores x y) := by
  obtain ⟨_,ran⟩ := swapRuns (p:=p) (m:=m) (pol:=pol) g.swap_ x y
  intro s
  refine At.call g.switch (g.body.site 27) (fun t => (t.set 4 (some y)).set 5 (some x)) ran rfl (restore_pair rfl) ?_
  exact At.rebase (publish (g.body.site 28) (g.body.site 29) (g.body.site 30) y x done) rfl

theorem refuse (g : Layout p q k) (x y : HeapAt k) (done : P false (pair x y) m) :
    Runs p pol q m P 31 (stores x.buf y.buf) :=
  publish (g.body.site 31) (g.body.site 32) (g.body.site 33) _ _ done

theorem forward (g : Layout p q k) (x y : HeapAt k) (fit : total x y<UInt64.size) :
    Runs p pol q m (joined x y (pair x y) pol m) 22 (inputs x y) := by
  obtain ⟨_,ok,fields,after,ran,answer,eq,out⟩ := Extend.worker (m:=m) (pol:=pol) g.extend x y fit
  intro s
  cases ok with
  | false =>
    change fields=Extend.args x y at out
    subst fields
    refine At.call g.merge (g.body.site 22) id ran rfl (restore_keep rfl) ?_
    exact At.rebase (refuse g x y ⟨answer,eq,rfl⟩) rfl
  | true =>
    obtain ⟨ys,i,rfl,h⟩ := out
    let a := Value.buffer (room x y) ys
    let b := Value.buffer y.cap #[]
    refine At.call g.merge (g.body.site 22) (fun t => ((t.set 4 (some a)).set 5 (some b)).set 3 (reg i))
      ran rfl (restore_three rfl) ?_
    exact At.rebase (publish (g.body.site 23) (g.body.site 24) (g.body.site 25) a b ⟨answer,eq,ys,rfl,h⟩) rfl

theorem backward (g : Layout p q k) (x y : HeapAt k) (fit : total x y<UInt64.size) :
    Runs p pol q m (joined y x (pair x y) pol m) 26 (inputs x y) := by
  have comm : total y x=total x y := Nat.add_comm ..
  obtain ⟨_,ok,fields,after,ran,answer,eq,out⟩ := Extend.worker (m:=m) (pol:=pol) g.extend y x (comm.symm ▸ fit)
  intro s
  cases ok with
  | false =>
    change fields=Extend.args y x at out
    subst fields
    simp only [Extend.args,Extend.slots,comm] at ran
    refine At.call g.merge (g.body.site 26) id ran rfl (restore_keep rfl) ?_
    exact At.rebase (refuse g x y ⟨answer,eq,rfl⟩) rfl
  | true =>
    obtain ⟨ys,i,rfl,h⟩ := out
    let a := Value.buffer x.cap #[]
    let b := Value.buffer (room y x) ys
    simp only [Extend.args,Extend.completed,Extend.slots,comm] at ran
    refine At.call g.merge (g.body.site 26) (fun t => ((t.set 5 (some b)).set 4 (some a)).set 2 (reg i))
      ran rfl (restore_three rfl) ?_
    exact At.rebase (switch g a b ⟨answer,eq,ys,rfl,h⟩) rfl

end ViveProofs.Libraries.BinaryHeap.Append
