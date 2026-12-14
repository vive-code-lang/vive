-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Ring.Member.Model
import Vive.Core.Reference.Library.Collection.Ring.Member.Run
import Vive.Core.Reference.Library.WordDeque.Transfer.Restore

/-! Each failed comparison advances by one within a physical run. -/
namespace Vive.Core.Reference.Library.Collection.Ring.Member.Scan
open Machine

structure Graph (k : Keys α) (p : Checked) (q : CheckedProc) where
  equal : Library.Worker p (fun q => PLift (Evaluates k p q))
  body : Body q (code equal.name) 4

variable {k : Keys α} {p : Checked} {q : CheckedProc}
variable (g : Graph k p q) (r : Input k) (v : Run r.ring)

def args (out : Option Value) : Slots :=
  #[arg r.ring.storage,arg (k.value r.needle),word v.base.toUInt64,word v.size.toUInt64,out]
private def slots (j : Nat) (old answer loan : Option Value) : Slots :=
  #[arg r.ring.storage,arg (k.value r.needle),word v.base.toUInt64,word v.size.toUInt64,
    answer,loan,word (v.base+v.size).toUInt64,old,word (v.base+j).toUInt64]
private def state (j : Nat) (old : Option Value) := slots r v j old none none

private theorem test (h : j ≤ v.size) :
    runOp r.policy (state r v j o) r.mem (.cmp .lt (.reg 8) (.reg 6)) =
      .ok ⟨decide (j < v.size),state r v j o,r.mem⟩ := by
  have fits := r.valid.fits.1
  have room := v.physical
  have check : IR.Cmp.lt.eval (v.base+j).toUInt64 (v.base+v.size).toUInt64 = decide (j<v.size) := by
    change decide ((v.base+j).toUInt64 < (v.base+v.size).toUInt64) = _
    simp only [UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' (show v.base+j < 2^64 by omega),
      UInt64.toNat_ofNat_of_lt' (show v.base+v.size < 2^64 by omega),Nat.add_lt_add_iff_left]
  rw [←check]
  rfl

include g in
private theorem done (o : Option Value) :
    Returns p r.policy 3 ⟨q,2,state r v v.size o⟩ r.mem true (args r v (word 0)) r.mem := by
  have end_ := test r v (o:=o) (Nat.le_refl v.size)
  simp only [Nat.lt_irrefl,decide_false] at end_
  let s := state r v v.size o
  let out := s.set! 4 (word 0)
  have zero : runOp r.policy s r.mem (.set 4 (.lit 0)) = .ok ⟨true,out,r.mem⟩ := rfl
  exact ⟨out,(step (g.body.site 2) end_).trans ((step (g.body.site 13) zero).trans (ret (g.body.site 14))),rfl⟩

private def lane (j : Nat) := (v.base+j).toUInt64
private def selected (j : Nat) := r.item (v.offset+j)
private def held (j : Nat) := arg (k.value (selected r v j))
private def armed (j : Nat) (result_ : Bool) :=
  slots r v j (word (lane r v j)) (word (bit result_)) (held r v j)

private theorem borrow (inside : j < v.size) :
    let s := state r v j (word (lane r v j))
    runOp r.policy s r.mem (.borrowCell 5 0 (.reg 8)) = .ok ⟨true,s.set! 5 (held r v j),r.mem⟩ := by
  let s := state r v j (word (lane r v j))
  have lt : v.offset+j < r.ring.len := by have := v.logical; omega
  have table : liveAt s 0 = .ok (.reference r.ring.storage) := rfl
  have number : readArg s (.reg 8) = .ok (r.ring.bucket (v.offset+j)).toUInt64 := by
    rw [v.position j inside];rfl
  have fits := Nat.lt_trans (r.valid.inside lt) r.valid.fits.1
  change runOp r.policy s _ _ = _
  simp only [runOp,table,number,Data.storage,bind,Except.bind,pure,Except.pure,
    UInt64.toNat_ofNat_of_lt' fits,r.valid.cell lt,r.resident _ lt]
  rfl

private def checked (j : Nat) :=
  slots r v j (word (lane r v j)) (word (bit (r.hit (v.offset+j)))) none

open scoped WordDeque.Transfer.Loop
private theorem restore (j : Nat) (b : Bool) :
    restoreArgs (armed r v j true) [5,1,4] (k.args (selected r v j) r.needle b) = armed r v j b := by
  restoreDeque

include g in
private theorem advance (inside : j < v.size) (old : Option Value)
    (tail_ : Returns p r.policy fuel ⟨q,8,checked r v j⟩ r.mem true out r.mem) :
    Returns p r.policy (k.fuel r.needle+6+fuel) ⟨q,2,state r v j old⟩ r.mem true out r.mem := by
  let matched := r.hit (v.offset+j)
  let a := state r v j old
  let b := state r v j (word (lane r v j))
  let s := armed r v j true
  have go := test r v (o:=old) (Nat.le_of_lt inside)
  simp only [inside,decide_true] at go
  have copy : runOp r.policy a r.mem (.set 7 (.reg 8)) = .ok ⟨true,b,r.mem⟩ := rfl
  have take := borrow r v inside
  have seed : runOp r.policy (b.set! 5 (held r v j)) r.mem (.set 4 (.lit 1)) = .ok ⟨true,s,r.mem⟩ := rfl
  have finish : runOp r.policy (armed r v j matched) r.mem (.drop 5) = .ok ⟨true,checked r v j,r.mem⟩ := by
    change Except.ok (Effect.mk true (checked r v j) (Reference.release (.reference _) r.mem)) = _
    rw [Reference.release]
  have rest := tail_.before (step (g.body.site 7) finish)
  have eq_ := g.equal.cert.down r.policy r.mem (selected r v j) r.needle
  have next := g.equal.call (s:=s) (g.body.site 6) rfl eq_ (Nat.le_refl 3) (restore r v j matched) rest
  exact (next.before ((step (g.body.site 2) go).trans ((step (g.body.site 3) copy).trans
    ((step (g.body.site 4) take).trans (step (g.body.site 5) seed))))).extend (by omega)

include g in
private theorem accept (h : r.hit (v.offset+j) = true) :
    Returns p r.policy 2 ⟨q,8,checked r v j⟩ r.mem true (args r v (word 1)) r.mem := by
  unfold checked
  rw [h]
  let a := (state r v j (word (lane r v j))).set! 4 (word 1)
  have yes : runOp r.policy a r.mem (.cmp .eq (.reg 4) (.lit 1)) = .ok ⟨true,a,r.mem⟩ := rfl
  exact ⟨a,(step (g.body.site 8) yes).trans (ret (g.body.site 9)),rfl⟩

include g in
private theorem skip (h : r.hit (v.offset+j) = false)
    (rest : Returns p r.policy fuel ⟨q,2,state r v (j+1) (word (lane r v j))⟩ r.mem true out r.mem) :
    Returns p r.policy (fuel+4) ⟨q,8,checked r v j⟩ r.mem true out r.mem := by
  unfold checked
  rw [h]
  let b := state r v j (word (lane r v j))
  let a := b.set! 4 (word 0)
  have no : runOp r.policy a r.mem (.cmp .eq (.reg 4) (.lit 1)) = .ok ⟨false,a,r.mem⟩ := rfl
  have drop : runOp r.policy a r.mem (.drop 4) = .ok ⟨true,b,r.mem⟩ := by
    change Except.ok (Effect.mk true b (Reference.release (.word 0) r.mem)) = _
    rw [Reference.release]
  have inc : runOp r.policy b r.mem (.bin .add 8 (.reg 8) (.lit 1)) =
      .ok ⟨true,state r v (j+1) (word (lane r v j)),r.mem⟩ := by
    unfold state slots
    rw [←Nat.add_assoc, show (v.base+j+1).toUInt64 = (v.base+j).toUInt64+1 from UInt64.ofNat_add ..]
    rfl
  exact rest.before ((step (g.body.site 8) no).trans ((step (g.body.site 10) drop).trans
    ((step (g.body.site 11) inc).trans (jump (g.body.site 12)))))

include g in
private theorem walk (span : j+n=v.size) (old : Option Value) :
    Returns p r.policy ((k.fuel r.needle+10)*n+3) ⟨q,2,state r v j old⟩ r.mem true
      (args r v (word (bit (r.search (v.offset+j) n)))) r.mem := by
  induction n generalizing j old with
  | zero =>
    rw [Nat.add_zero] at span
    subst j
    exact done g r v old
  | succ n ih =>
    have inside : j<v.size := by omega
    rw [Input.search]
    cases h : r.hit (v.offset+j)
    · have rest := ih (j:=j+1) (by omega) (word (lane r v j))
      simp only [Bool.false_or,Nat.add_assoc]
      exact (advance g r v inside old (skip g r v h rest)).extend (by rw [Nat.mul_succ]; omega)
    · exact (advance g r v inside old (accept g r v h)).extend (by rw [Nat.mul_succ]; omega)

def spec : Adapter.Call :=
  let flag := bit (r.search v.offset v.size)
  ⟨args r v none,r.mem,r.policy,v.size*(1+k.size r.needle),true,args r v (word flag),r.mem⟩
def cost : Adapter.Cost := ⟨5,17⟩

include g in
theorem executes : (spec r v).runs p q (cost.bound (spec r v).units) := by
  let s := args r v none ++ Array.replicate 4 none
  let b := s.set! 6 (word (v.base+v.size).toUInt64)
  have total : runOp r.policy s r.mem (.bin .add 6 (.reg 2) (.reg 3)) = .ok ⟨true,b,r.mem⟩ := by
    unfold b;rw [show (v.base+v.size).toUInt64 = v.base.toUInt64+v.size.toUInt64 from UInt64.ofNat_add ..];rfl
  have begin_ : runOp r.policy b r.mem (.set 8 (.reg 2)) = .ok ⟨true,state r v 0 none,r.mem⟩ := rfl
  have path := walk g r v (j:=0) (n:=v.size) (Nat.zero_add _) none
  change Returns p r.policy (5+17*(v.size*(1+k.size r.needle)))
    (Machine.frame q (args r v none)) r.mem true (args r v (word (bit (r.search v.offset v.size)))) r.mem
  rw [Machine.frame,entry_vacant_locals g.body.vacant]
  exact (path.before ((step (g.body.site 0) total).trans (step (g.body.site 1) begin_))).extend (by
    have unit : k.fuel r.needle+10 ≤ 17*(1+k.size r.needle) := by unfold Keys.fuel;omega
    have bound := Nat.mul_le_mul_right v.size unit
    rw [Nat.mul_assoc,Nat.mul_comm (1+k.size r.needle)] at bound
    omega)

def inspect [DecidableEq Instr] (equal? : ∀ p q, Option (PLift (Evaluates k p q)))
    (p : Checked) (q : CheckedProc) : Option (Graph k p q) := do
  let equal ← Library.Worker.find? p q 6 (equal? p)
  return ⟨equal,(←body? q (code equal.name) 4).down⟩

end Vive.Core.Reference.Library.Collection.Ring.Member.Scan
