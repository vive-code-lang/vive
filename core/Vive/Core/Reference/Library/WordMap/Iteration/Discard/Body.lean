-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Iteration.Reader

/-! Both discard loops consume fresh key/value words and retry after
    disposing of each pair. Their final calls settle the empty owner. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Iteration

namespace Discard
open Machine Adapter
variable {k : Kind} {cur : Cursor}

private def locals (k : Kind) := if k = .drain then 3 else 2
private def endArgs (k : Kind) := if k = .drain then [0,3] else [0]
private def code (k : Kind) (pull finish : String) : List Instr :=
  [.step (.call pull [] [0,1,2] []) 1 4,
   .step (.drop 1) 2 2, .step (.drop 2) 3 3,.jump 0,
   .step (.call finish [] (endArgs k) []) 5 0] ++
   if k = .drain then [.step (.drop 3) 6 6,.ret true] else [.ret true]

structure Certificate (p : Checked) (q : CheckedProc) (k : Kind) where
  take : Worker p (fun proc => CheckedEffect p proc (.next k))
  last : Worker p (fun proc => CheckedEffect p proc (.finish k))
  body : Body q (code k take.name last.name) (locals k)

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) (k : Kind) : Option (Certificate p q k) := do
  let first ← Worker.find? p q 0 (fun f => Inspect.certify? p f (.next k))
  let finish ← Worker.find? p q 4 (fun f => Inspect.certify? p f (.finish k))
  let b ← body? q (code k first.name finish.name) (locals k)
  return ⟨first,finish,b.down⟩

def args (k : Kind) (c : Cursor) := #[some (c.value k)]
def out : Slots := #[none]

private def row (k : Kind) (a b c : Option Value) := if k = .drain then #[a,b,c,none] else #[a,b,c]

def start (k : Kind) (c : Cursor) := row k (some (c.value k)) none none
def ready (k : Kind) (c : Cursor) :=
  row k (some (c.rest.value k)) (c.head.map (fun x => Value.word x.key)) (c.head.map (fun x => Value.word x.value))

theorem setup (d : Certificate p q k) (c : Cursor) : frame q (args k c) = ⟨q,0,start k c⟩ := by
  rw [frame,entry_vacant_locals d.body.vacant]
  cases k <;> rfl

theorem pull (d : Certificate p q k) (v : cur.Ready)
    (rest : Returns p policy fuel ⟨q,if cur.head.isSome then 1 else 4,ready k cur⟩ m true out final) :
    Returns p policy (d.take.cert.cost.bound cur.skip+1+fuel) ⟨q,0,start k cur⟩ m true out final := by
  have c := d.take.cert.runs cur v policy m
  have starts : ([0,1,2].map fun i => (start k cur)[i]!).toArray = Iteration.args k cur := by cases k <;> rfl
  have called : restoreArgs (moveArgs (start k cur) [0,1,2]) [0,1,2] (output k cur) = ready k cur := by
    cases k <;> rfl
  exact d.take.call (d.body.site 0) starts c (Nat.le_refl _) called rest

theorem skip (d : Certificate p q k) (hit : cur.head = some x) :
    run p policy q m (fuel+3) 1 (ready k cur) = run p policy q m fuel 0 (start k cur.rest) := by
  let s := ready k cur
  let b := row k (some (cur.rest.value k)) none (word x.value)
  let e := start k cur.rest
  have key : liveAt s 1 = .ok (.word x.key) := by unfold s ready; rw [hit]; cases k <;> rfl
  have val : liveAt b 2 = .ok (.word x.value) := by cases k <;> rfl
  have one : runOp policy s m (.drop 1) = .ok ⟨true,b,m⟩ := by
    simp only [runOp,key,release,bind,Except.bind,pure,Except.pure]
    unfold s ready; rw [hit]; cases k <;> rfl
  have two : runOp policy b m (.drop 2) = .ok ⟨true,e,m⟩ := by
    simp only [runOp,val,release,bind,Except.bind,pure,Except.pure]; cases k <;> rfl
  exact (step (d.body.site 1) one).trans ((step (d.body.site 2) two).trans (jump (d.body.site 3)))

private theorem dropMap (d : Certificate p q .drain) (t : Table) :
    Returns p policy 2 ⟨q,5,#[none,none,none,some t.owner]⟩ m true out (t.disposed m) := by
  let s := #[none,none,none,some t.owner]
  let done : Slots := #[none,none,none,none]
  have op : runOp policy s m (.drop 3) = .ok ⟨true,done,t.disposed m⟩ := by
    change Except.ok (Reference.Effect.mk true done (release t.owner m)) = _
    rw [Table.release_owner]
  exact ⟨done,(step (d.body.site 5) op).trans (ret (d.body.site 6)),rfl⟩

theorem finish (d : Certificate p q k) (v : cur.Ready) (none_ : cur.head = none) :
    Returns p policy (d.last.cert.cost.fixed+3) ⟨q,4,ready k cur⟩ m true out (cur.table.disposed m) := by
  have zero := cur.empty.mp none_
  have raw := d.last.cert.runs cur v policy m
  rw [show ready k cur = start k cur by unfold ready; rw [cur.rest_none none_,none_]; rfl]
  cases k with
  | into =>
    simp only [Task.units,Task.args,Task.output,Task.final,Task.ok,none_,zero,↓reduceIte,Cost.bound,Nat.mul_zero,Nat.add_zero] at raw
    let final := cur.table.disposed m
    let s : Slots := #[none,none,none]
    have end_ : Returns p policy 2 ⟨q,5,s⟩ final true out final := ⟨s,ret (d.body.site 5),rfl⟩
    have go := d.last.call (s := start .into cur) (args := [0]) (n := d.last.cert.cost.fixed)
      (pc := 4) (yes := 5) (no := 0) (ok := true) (values := #[some (cur.value .into)])
      (out := #[none]) (d.body.site 4) rfl raw (Nat.le_refl _) rfl end_
    exact go
  | drain =>
    simp only [Task.units,Task.args,Task.output,Task.final,Task.ok,none_,zero,↓reduceIte,Cost.bound,Nat.mul_zero,Nat.add_zero] at raw
    have go := d.last.call (s := start .drain cur) (args := [0,3]) (n := d.last.cert.cost.fixed)
      (pc := 4) (yes := 5) (no := 0) (ok := true) (values := #[some (cur.value .drain),none])
      (out := #[none,some cur.table.owner]) (d.body.site 4) rfl raw (Nat.le_refl _) rfl (dropMap d cur.table)
    exact go

end Discard

end Iteration

end Vive.Core.Reference.Library.WordMap
