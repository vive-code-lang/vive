-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Append.Collect

namespace ViveProofs.Libraries.BinaryHeap.Append.Extend

open Vive.Core Reference Library IndexedSort
variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

private def initial (a b : HeapAt k) := live a b a.cap a.xs b.xs a.xs.size Bank.empty
private def before (a b : HeapAt k) := (initial a b).put 8 0
private def after (a b : HeapAt k) := working a b a.xs b.xs a.xs.size Bank.empty

private theorem reserve (a b : HeapAt k) (fit : total a b<UInt64.size) :
    let charge := request a b pol m
    runOp pol (packed 9 (before a b)) m (.reserve 0 (.reg 4)) =
      .ok ⟨charge.1,packed 9 (if charge.1 then after a b else before a b),charge.2⟩ := by
  have data : liveAt (packed 9 (before a b)) 0=.ok (.buffer a.cap a.xs) := rfl
  have read : readArg (packed 9 (before a b)) (.reg 4)=.ok (total a b).toUInt64 := rfl
  simp only [runOp,data,read,Value.growth,bind,Except.bind,UInt64.toNat_ofNat_of_lt' fit,pure,Except.pure]
  by_cases enough : total a b≤a.cap
  · have same : request a b pol m=(true,m) := by simp [request,Reference.request,Nat.sub_eq_zero_of_le enough]
    simp only [if_pos enough,same,↓reduceIte,after,working,room,Nat.max_eq_left enough]
    rfl
  have grown : room a b=total a b := Nat.max_eq_right (by omega)
  cases pass : (request a b pol m).1 <;>
    simp [enough,←show request a b pol m=Reference.request pol m (total a b-a.cap) from rfl,
      pass,after,working,grown,-Array.set!_eq_setIfInBounds] <;> rfl

theorem worker (g : Layout p q k) (a b : HeapAt k) (fit : total a b<UInt64.size) :
    Produces p pol (Machine.frame q (args a b)) m (result a b pol m) := by
  refine Produces.start g.body (n:=9) (s:=initial a b) ?_ rfl
  refine At.write (g.body.site 0) 8 0 rfl ?_
  have ran := reserve (pol:=pol) (m:=m) a b fit
  cases accepted : (request a b pol m).1 with
  | false =>
    simp only [accepted,Bool.false_eq_true,↓reduceIte] at ran
    refine At.advance (g.body.site 1) ran ?_
    exact At.finish (g.body.site 15) (args a b) rfl ⟨accepted.symm,rfl,rfl⟩
  | true =>
    simp only [accepted,↓reduceIte] at ran
    refine At.advance (g.body.site 1) ran ?_
    exact transfer g a b fit (fun ys i done => ⟨accepted.symm,rfl,ys,i,rfl,done⟩) Bank.empty

end ViveProofs.Libraries.BinaryHeap.Append.Extend
