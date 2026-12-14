-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Batch.Model
import Vive.Core.Reference.Library.Collection.Dense.Insert.Indexed
import Vive.Core.Reference.Library.Collection.Cloning.Repeat.Reader

/-! Making an owned row and placing it in the outer vector are distinct
    requests. If the second one refuses, the fresh row must be released. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Batch
open Machine
namespace Request
variable (r : Request)
def offer : Insert.Request :=
  ⟨r.cap,r.items,r.fit,r.valid,0,r.row.vector,r.policy,r.row.after⟩
def placed := Insert.room r.offer
def insertRow : Adapter.Call :=
  if r.placed.ok then r.call true r.placed.cap (r.items.push r.row.vector) r.placed.mem
  else r.call false r.cap r.items (release r.row.vector r.placed.mem)
def pushSlice := if r.row.ok then r.insertRow else r.call false r.cap r.items r.row.after

theorem rowContents : r.row.vector = .buffer r.n r.copied := r.row.once rfl
theorem rowWork : r.row.work ≤ 1 := by
  have times : r.row.times = 1 := rfl
  unfold Cloning.Repeat.Request.work
  rw [times,BufferRepeat.rounds,dif_neg (show ¬ (0 < 1 ∧ 1 < 1) by decide)]
  repeat' split
  all_goals decide
end Request

private def code (copy push : String) : List Instr :=
  [.step (.set 3 (.lit 1)) 1 1,.step (.call copy [] [1,3,2] []) 2 5,
   .step (.call push [] [0,2] []) 3 4,.ret true,.step (.drop 2) 5 5,.ret false]
structure Pushes (p : Checked) (q : CheckedProc) where
  copy : Worker p (Adapter.Implementation Cloning.Repeat.Request.spec p)
  push : Worker p (Adapter.Implementation (Insert.ordinary false) p)
  body : Body q (code copy.name push.name) 2

private def ready (r : Request) (out : Option Value) : Slots :=
  ((r.args r.cap r.items).push out).push (word 1)

private theorem Pushes.insertRow (h : Pushes p q) (r : Request) :
    Returns p r.policy (h.push.cert.cost.fixed + 3) ⟨q,2,ready r (some r.row.vector)⟩ r.row.after
      r.insertRow.ok r.insertRow.out r.insertRow.final := by
  let s := ready r (some r.row.vector)
  let dest := r.items.push r.row.vector
  let start := Insert.slots r.cap r.items none (some r.row.vector)
  let last := Insert.slots r.placed.cap dest none none
  have site : q.code[2]? = some (.step (.call h.push.name [] [0,2] []) 3 4) := h.body.site 2
  have pass : ([0,2].map fun i => s[i]!).toArray = start := rfl
  have put : Returns p r.policy h.push.cert.cost.fixed (Machine.frame h.push.proc start) r.row.after r.placed.ok
      (if r.placed.ok then last else start) r.placed.mem := by
    have placed := h.push.cert.executes r.offer
    simp only [Adapter.Call.runs,Insert.ordinary,Bool.false_eq_true,↓reduceIte,Nat.le_refl,Insert.last,Nat.sub_self,ite_self,Adapter.Cost.bound,Nat.mul_zero,Nat.add_zero] at placed
    exact placed
  cases ok : r.placed.ok
  · simp only [ok,Bool.false_eq_true,↓reduceIte,Request.insertRow] at put ⊢
    have drop_ : runOp r.policy s r.placed.mem (.drop 2) =
        .ok ⟨true,ready r none,release r.row.vector r.placed.mem⟩ := rfl
    have tail : Returns p r.policy 2 ⟨q,4,s⟩ r.placed.mem false (r.args r.cap r.items)
        (release r.row.vector r.placed.mem) :=
      ⟨_,(step (h.body.site 4) drop_).trans (ret (h.body.site 5)),rfl⟩
    exact h.push.call site pass put (by change 2≤2;decide) rfl tail
  · simp only [ok,↓reduceIte,Request.insertRow] at put ⊢
    let done := ((r.args r.placed.cap dest).push none).push (word 1)
    have tail : Returns p r.policy 2 ⟨q,3,done⟩ r.placed.mem true (r.args r.placed.cap dest) r.placed.mem :=
      ⟨_,ret (h.body.site 3),rfl⟩
    exact h.push.call site pass put (by change 2≤2;decide) rfl tail

def Pushes.fixed (h : Pushes p q) := h.copy.cert.cost.bound 1 + h.push.cert.cost.fixed + 5

theorem Pushes.executes (h : Pushes p q) (r : Request) : r.pushSlice.runs p q h.fixed := by
  let f := ((r.args r.cap r.items).push none).push none
  let s := ready r none
  have seed : runOp r.policy f r.mem (.set 3 (.lit 1)) = .ok ⟨true,s,r.mem⟩ := rfl
  have site : q.code[1]? = some (.step (.call h.copy.name [] [1,3,2] []) 2 5) := h.body.site 1
  have pass : ([1,3,2].map fun i => s[i]!).toArray = r.row.args none := rfl
  have copy : Returns p r.policy (h.copy.cert.cost.bound 1) (Machine.frame h.copy.proc (r.row.args none))
      r.mem r.row.ok (r.row.args r.row.out) r.row.after :=
    (h.copy.cert.executes r.row).extend
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ r.rowWork) _)
  have rest : Returns p r.policy (h.push.cert.cost.fixed + 3) ⟨q,if r.row.ok then 2 else 5,ready r r.row.out⟩ r.row.after
      r.pushSlice.ok r.pushSlice.out r.pushSlice.final := by
    cases ok : r.row.ok
    · simp only [Cloning.Repeat.Request.out,Request.pushSlice,ok,Bool.false_eq_true,↓reduceIte]
      exact ⟨_,ret (h.body.site 5),rfl⟩
    · simp only [Cloning.Repeat.Request.out,Request.pushSlice,ok,↓reduceIte]
      exact h.insertRow r
  have result := h.copy.call site pass copy (by change 3≤3;decide) rfl rest
  have start : r.pushSlice.args = r.args r.cap r.items ∧ r.pushSlice.initial = r.mem ∧
      r.pushSlice.policy = r.policy := by
    unfold Request.pushSlice Request.insertRow
    repeat' split
    all_goals exact ⟨rfl,rfl,rfl⟩
  rw [Adapter.Call.runs,start.1,start.2.1,start.2.2,Machine.frame,entry_vacant_locals h.body.vacant]
  exact (result.before (step (h.body.site 0) seed)).extend (by unfold fixed;omega)

def pushSlice? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation Request.pushSlice p q) := do
  let copy ← Worker.find? p q 1 (Cloning.Repeat.read? p)
  let push ← Worker.find? p q 2 (Insert.offer? true false p)
  let b ← body? q (code copy.name push.name) 2
  let h : Pushes p q := ⟨copy,push,b.down⟩
  return ⟨⟨h.fixed,0⟩,fun r => by simpa [Adapter.Cost.bound] using h.executes r⟩
end Vive.Core.Reference.Library.Collection.Dense.Batch
