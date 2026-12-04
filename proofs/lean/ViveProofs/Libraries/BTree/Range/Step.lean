-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Shift

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

theorem restore_four (a : i ∈ args) (b : j ∈ args) (c : k ∈ args) (d : l ∈ args)
    (received : (args.map fun t => (packed n ((((Bank.set s i v).set j w).set k x).set l y))[t]!).toArray = out) :
    restoreArgs (moveArgs (packed n s) args) args out = packed n ((((Bank.set s i v).set j w).set k x).set l y) :=
  restore_bank received fun p miss => by
    have one : i ≠ p := fun e => miss (e ▸ a)
    have two : j ≠ p := fun e => miss (e ▸ b)
    have three : k ≠ p := fun e => miss (e ▸ c)
    have four : l ≠ p := fun e => miss (e ▸ d)
    simp [Bank.set,one,two,three,four]

abbrev pair (v : Arena) (x : Interval) (b : Bool) := binding v.toStore (x.pick b)
abbrev useful (x : Interval) := decide x.live

namespace Step

def code (get step : String) : List Instr :=
  [.step (.unpack 1 [4, 5, 6, 7]) 1 1,
   .step (.cmp .eq (.reg 6) (.lit 0)) 8 2,
   .step (.select .eq 8 (.reg 2) (.lit 0) (.reg 6) (.reg 7)) 3 3,
   .step (.call get [] [0, 8, 3] []) 4 8,
   .step (.call step [] [0, 4, 5, 6, 7, 2] []) 5 7,
   .step (.pack 1 [4, 5, 6, 7]) 6 6,
   .ret true,
   .step (.drop 3) 8 8,
   .step (.pack 1 [4, 5, 6, 7]) 9 9,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  get : Target p
  step : Target p
  body : Body q (code get.name step.name) 5
  reader : Body get.proc Handle.code 2
  shift : Shift.Layout p step.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let a ← target p q 3
  let b ← target p q 4
  return ⟨a,b,(← body? q (code a.name b.name) 5).down,(← body? a.proc Handle.code 2).down,← Shift.inspect p b.proc⟩

def args (v : Arena) (x : Interval) (s : Paths) (back : Bool) (val : Option Value) :=
  #[ref v.object,some (image v x s),word (dir back),val]

def bank (v : Arena) (d : Bool) := (Bank.empty.set 0 (ref v.object)).put 2 (dir d)
def slots (v : Arena) (x : Interval) (s : Paths) (u : Bank) :=
  (((u.set 4 (some s.front.value)).set 5 (some s.back.value)).set 6 (reg (ticket v x false))).set 7 (reg (ticket v x true))

theorem worker (g : Layout p q) (ok : Ready v x s) (b : Bool) :
    ∃ cost out, Returns p pol cost (Machine.frame q (args v x s b none)) m (useful x)
      (args v (x.next b) out b (pair v x b)) m ∧ Ready v (x.next b) out ∧ Shift.Update s out x b := by
  let init := bank v b
  let start := init.set 1 (some (image v x s))
  let open_ := slots v x s init
  by_cases h : x.live
  · let i := x.rank b
    let t := ticket v x b
    let y := x.next b
    let val := ref (v.pair i)
    have nz : ticket v x false ≠ 0 := by rw [ticket_eq h]; simp [handle]
    obtain ⟨_,got⟩ := Handle.worker (p:=p) (m:=m) (pol:=pol) g.reader (inside (back:=b) ok.upper h)
    unfold Handle.args at got
    rw [←ticket_eq h] at got
    obtain ⟨_,out,step,held,changed⟩ := Shift.worker (m:=m) (pol:=pol) g.shift ok h b
    have ran : ∃ cost, Returns p pol cost (Machine.frame q (args v x s b none)) m true (args v y out b val) m := by
      apply StructuralKeys.Owned.returns
      refine Produces.start g.body (n:=9) (s:=start) ?_ rfl
      refine At.advance (g.body.site 0) (ok:=true) (t:=open_) (after:=m) rfl ?_
      refine testZero (g.body.site 1) (ticket_fits ok.upper false) rfl (fun z => (nz z).elim) (fun _ => ?_)
      refine At.write (g.body.site 2) 8 t.toUInt64 (by cases b <;> rfl) ?_
      refine At.call g.get (g.body.site 3) (·.set 3 val) got rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
      refine At.call g.step (g.body.site 4) (slots v y out) step rfl (by exact Nat.le_refl 6)
        (restore_four (by simp) (by simp) (by simp) (by simp) rfl) ?_
      let final_ := ((init.set 1 (some (image v y out))).set 3 val).set 8 (reg t)
      refine At.advance (g.body.site 5) (ok:=true) (t:=final_) (after:=m) rfl ?_
      exact At.finish (g.body.site 6) (args v y out b val) rfl ⟨rfl,rfl,rfl⟩
    obtain ⟨cost,run_⟩ := ran
    refine ⟨cost,out,?_,held,changed⟩
    simpa [useful,h,pair,Interval.pick,binding,val,ref] using run_
  · have zero_ : (ticket v x false).toUInt64 = 0 := by simp [ticket,Interval.pick,h]
    have ran : ∃ cost, Returns p pol cost (Machine.frame q (args v x s b none)) m false (args v x s b none) m := by
      apply StructuralKeys.Owned.returns
      refine Produces.start g.body (n:=9) (s:=start) ?_ rfl
      refine At.advance (g.body.site 0) (ok:=true) (t:=open_) (after:=m) rfl ?_
      refine At.zero (g.body.site 1) _ rfl (fun _ => ?_) (fun no => (no zero_).elim)
      refine At.advance (g.body.site 8) (ok:=true) (t:=start) (after:=m) rfl ?_
      exact At.finish (g.body.site 9) (args v x s b none) rfl ⟨rfl,rfl,rfl⟩
    obtain ⟨cost,run_⟩ := ran
    rw [show x.next b = x by simp [Interval.next,h]]
    exact ⟨cost,s,by simpa [useful,h,pair,Interval.pick,binding] using run_,ok,.unchanged s⟩

end Step

end Range

end ViveProofs.Libraries.BTree
