-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Views.Owned

/-! The selected owned-string constructor calls the validator,
    allocates on successful validation, and wraps the copied
    vector. Both refusal paths retain the source view. -/
namespace Vive.Core.Reference.Library.UTF8

namespace Views

namespace Owned
def code (validate_ copy_ : String) : List Instr := [
  .step (.call validate_ [] [0,2,3] []) 1 4,
  .step (.call copy_ [] [0,4] []) 2 5,
  .step (.pack 1 [4]) 3 3,
  .ret true,.step (.drop 3) 5 5,.ret false]
abbrev Copier (p : Checked) := Library.Worker p (Adapter.Implementation (ByteCopy.spec .vector) p)
structure Constructor (p : Checked) (q : CheckedProc) where
  validation : Borrow.Validator p
  copy : Copier p
  body : Body q (code validation.name copy.name) 3
def initial (r : Request) := #[Bytes.view r.view,none,none,none,none]
def stage (r : Request) (a : Verdict) (dst : Option Value) :=
  #[Bytes.view r.view,none,word a.used.toUInt64,err a,dst]
def built (r : Request) := #[Bytes.view r.view,some (text r),word r.answer.used.toUInt64,err r.answer,none]
def copied (r : Request) := if (allocate r).1 then some (vector r) else none
def held_ (r : Request) := stage r r.answer (copied r)
variable {r : Request} (c : Constructor p q)
include c
private theorem made (h : ready r) (yes : (allocate r).1) :
    Returns p r.policy 2 ⟨q,2,held_ r⟩ (allocate r).2 true (output r) (allocate r).2 := by
  have sent : runOp r.policy (held_ r) (allocate r).2 (.pack 1 [4])=.ok ⟨true,built r,(allocate r).2⟩ := by
    simp only [held_,copied,yes,↓reduceIte]; rfl
  have done : Returns p r.policy 1 ⟨q,3,built r⟩ (allocate r).2 true (output r) (allocate r).2 :=
    ⟨_,Library.ret (c.body.site 3),by simp only [output,reply,h,yes,↓reduceIte]; rfl⟩
  exact done.before (Library.step (c.body.site 2) sent)
private theorem transfer (h : ready r) :
    Returns p r.policy 2 ⟨q,if (allocate r).1 then 2 else 5,held_ r⟩ (allocate r).2
      (reply r).1 (output r) (reply r).2 := by
  rw [reply,if_pos h]
  cases yes : (allocate r).1
  · exact ⟨_,Library.ret (c.body.site 5),by simp only [output,reply,h,yes,Bool.false_eq_true,↓reduceIte]; rfl⟩
  · exact made c h yes
private theorem copied_ (h : ready r) :
    Returns p r.policy (c.copy.cert.cost.bound r.len+3) ⟨q,1,stage r r.answer none⟩ r.mem
      (reply r).1 (output r) (reply r).2 := by
  let call_ := ByteCopy.spec .vector (request r)
  let start := stage r r.answer none
  have pass : ([0,4].map fun i => start[i]!).toArray=call_.args := rfl
  have width : 2≤call_.out.size := Nat.le_refl 2
  have restore : restoreArgs (moveArgs start [0,4]) [0,4] call_.out=held_ r := rfl
  exact c.copy.call (c.body.site 1) pass (c.copy.cert.executes _) width restore (transfer c h)
private theorem bad (v : Verdict) (h : validated v=false) :
    Returns p r.policy 2 ⟨q,4,stage r v none⟩ r.mem false (slots r none) r.mem := by
  rcases v with ⟨n,_|e⟩
  · contradiction
  let built := stage r (UTF8.valid n) none
  have drop : runOp r.policy (stage r ⟨n,some e⟩ none) r.mem (.drop 3)=.ok ⟨true,built,r.mem⟩ := by
    have seen : liveAt (stage r ⟨n,some e⟩ none) 3=.ok (.word e.toUInt64) := rfl
    rw [runOp,seen]; simp only [bind,Except.bind,Reference.release,pure,Except.pure]; rfl
  have done : Returns p r.policy 1 ⟨q,5,built⟩ r.mem false (slots r none) r.mem := ⟨_,Library.ret (c.body.site 5),rfl⟩
  exact done.before (Library.step (c.body.site 4) drop)
private theorem returns :
    Returns p r.policy (c.copy.cert.cost.bound r.len+3) ⟨q,if ready r then 1 else 4,stage r r.answer none⟩ r.mem
      (reply r).1 (output r) (reply r).2 := by
  by_cases ok : ready r
  · rw [if_pos ok]; exact copied_ c ok
  · simp only [reply,output,ok,Bool.false_eq_true,↓reduceIte]
    exact (bad c _ (Bool.eq_false_iff.mpr ok)).extend (by omega)
omit c
def worker (c : Constructor p q) : Adapter.Implementation spec p q where
  cost := ⟨c.copy.cert.cost.fixed+c.validation.cert.cost.fixed+4,c.copy.cert.cost.rate+c.validation.cert.cost.rate⟩
  executes r := by
    have pass : ([0,2,3].map fun i => (initial r)[i]!).toArray=UTF8.args r := rfl
    have restore : restoreArgs (moveArgs (initial r) [0,2,3]) [0,2,3] (form r r.answer)=stage r r.answer none := rfl
    have result := c.validation.call (c.body.site 0) pass (c.validation.cert.executes r) (Nat.le_refl 3) restore (returns c)
    change Returns _ _ _ (Machine.frame q (slots r none)) _ _ _ _
    rw [Machine.frame,entry_vacant_locals c.body.vacant]
    apply result.extend
    change c.validation.cert.cost.bound r.len+1+(c.copy.cert.cost.bound r.len+3) ≤
      c.copy.cert.cost.fixed+c.validation.cert.cost.fixed+4+(c.copy.cert.cost.rate+c.validation.cert.cost.rate)*r.len
    simp only [Adapter.Cost.bound,Nat.add_mul]; omega
def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) := do
  let v ← Library.Worker.find? p q 0 (UTF8.Raw.raw? p)
  let copy ← Library.Worker.find? p q 1 (ByteCopy.Vector.read? p)
  let b ← body? q (code v.name copy.name) 3
  return worker ⟨v,copy,b.down⟩
end Owned
end Views

end Vive.Core.Reference.Library.UTF8
