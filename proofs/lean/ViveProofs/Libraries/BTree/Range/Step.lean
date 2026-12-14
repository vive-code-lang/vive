-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Shift

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

theorem restore_four {out : Slots} {args : List Nat} {i j k l n : Nat} {s : Bank} {v w x y : Option Value}
    (received : gatherArgs (packed n ((((Bank.set s i v).set j w).set k x).set l y)) args = out)
    (a : i ∈ args := by simp) (b : j ∈ args := by simp) (c : k ∈ args := by simp)
    (d : l ∈ args := by simp) :
    Restoration (packed n s) args out (packed n ((((Bank.set s i v).set j w).set k x).set l y)) :=
  restore_bank received fun p miss => by
    simp only [Bank.set_away a miss,Bank.set_away b miss,Bank.set_away c miss,
      Bank.set_away d miss]

abbrev pair (v : Arena) (x : Interval) (b : Bool) := binding v.toStore (x.pick b)
abbrev useful (x : Interval) := decide x.live

namespace Step

def code (get step : String) : List Instr :=
  [.step (.unpack 1 [5, 6, 7, 8]) 1 1,
   .step (.select .eq 4 (.reg 2) (.lit 0) (.reg 7) (.reg 8)) 2 2,
   .step (.call get [] [0, 4, 3] []) 3 7,
   .step (.call step [] [0, 5, 6, 7, 8, 2] []) 4 6,
   .step (.pack 1 [5, 6, 7, 8]) 5 5,
   .ret true,
   .step (.drop 3) 7 7,
   .step (.pack 1 [5, 6, 7, 8]) 8 8,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  get : Target p
  step : Target p
  body : Body q (code get.name step.name) 5
  reader : Body get.proc Handle.code 2
  shift : Shift.Layout p step.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let a ← target p q 2
  let b ← target p q 3
  return ⟨a,b,(← body? q (code a.name b.name) 5).down,(← body? a.proc Handle.code 2).down,← Shift.inspect p b.proc⟩

def args (v : Arena) (x : Interval) (s : Paths) (back : Bool) (val : Option Value) :=
  #[ref v.object,some (image v x s),word (dir back),val]

def bank (v : Arena) (d : Bool) := (Bank.empty.set 0 (ref v.object)).put 2 (dir d)
def slots (v : Arena) (x : Interval) (s : Paths) (u : Bank) :=
  (((u.set 5 (some s.front.value)).set 6 (some s.back.value)).set 7 (reg (ticket v x false))).set 8 (reg (ticket v x true))

theorem worker (g : Layout p q) (ok : Ready v x s) (b : Bool) :
    ∃ cost out, Returns p pol cost (Machine.frame q (args v x s b none)) m (useful x)
      (args v (x.next b) out b (pair v x b)) m ∧ Ready v (x.next b) out ∧ Shift.Update s out x b := by
  let init := bank v b
  let start := init.set 1 (some (image v x s))
  let t := ticket v x b
  let y := x.next b
  let post : Post := fun hit vals mem => ∃ out, hit = useful x ∧ vals = args v y out b (pair v x b) ∧
    mem = m ∧ Ready v y out ∧ Shift.Update s out x b
  have ran : Produces p pol (Machine.frame q (args v x s b none)) m post := by
    refine Produces.start g.body (n:=9) (s:=start) ?_ rfl
    refine At.advance (g.body.site 0) (ok:=true) (t:=slots v x s init) (after:=m) rfl ?_
    refine At.write (g.body.site 1) 4 t.toUInt64 (by cases b <;> rfl) ?_
    by_cases h : x.live
    · let val := ref (v.pair (x.rank b))
      obtain ⟨_,got⟩ := Handle.worker (p:=p) (m:=m) (pol:=pol) g.reader (inside (back:=b) ok.upper h)
      unfold Handle.args at got
      rw [←ticket_eq h] at got
      obtain ⟨_,out,step,held,changed⟩ := Shift.worker (m:=m) (pol:=pol) g.shift ok h b
      refine At.call g.get (g.body.site 2) (·.set 3 val) got rfl (restore_set rfl) ?_
      refine At.call g.step (g.body.site 3) (slots v y out) step rfl (restore_four rfl) ?_
      let final_ := ((init.set 1 (some (image v y out))).set 3 val).set 4 (reg t)
      refine At.advance (g.body.site 4) (ok:=true) (t:=final_) (after:=m) rfl ?_
      refine At.finish (g.body.site 5) (args v y out b val) rfl ⟨out,by simp [useful,h],?_,rfl,held,changed⟩
      simp [pair,Interval.pick,h,binding,val,ref]
    · have zero_ : t = 0 := by simp [t,ticket,Interval.pick,h]
      have same : y = x := by simp [y,Interval.next,h]
      obtain ⟨_,miss⟩ := Handle.empty (p:=p) (pol:=pol) (m:=m) v g.reader
      rw [zero_]
      refine At.call g.get (g.body.site 2) id miss rfl (restore_keep rfl) ?_
      refine At.advance (g.body.site 7) (ok:=true) (t:=start.put 4 0) (after:=m) rfl ?_
      refine At.finish (g.body.site 8) (args v x s b none) rfl ?_
      refine ⟨s,by simp [useful,h],?_,rfl,same.symm ▸ ok,.unchanged s⟩
      simp [same,pair,Interval.pick,h,binding]
  obtain ⟨cost,_,_,_,run_,out,rfl,rfl,rfl,rest⟩ := ran
  exact ⟨cost,out,run_,rest⟩

end Step

end Range

end ViveProofs.Libraries.BTree
