-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Views.Ranges
import Vive.Core.Reference.Library.UTF8.Raw.Reader
import Vive.Core.Reference.Library.Call

/-! The public byte-to-view constructor delegates validation to
    the selected UTF-8 scanner. Malformed input returns its exact
    valid prefix and error width through the refusal frame. -/
namespace Vive.Core.Reference.Library.UTF8

namespace Views

namespace Borrow
def output (v : ByteView) (result : Verdict) : Slots :=
  if validated result then #[Bytes.view v,some (token 0 result.used),none,none]
  else #[Bytes.view v,none,word result.used.toUInt64,err result]
def args (v : ByteView) := #[Bytes.view v,none,none,none]
def spec (r : Request) : Adapter.Call :=
  ⟨args r.view,r.mem,r.policy,r.len,validated r.answer,output r.view r.answer,r.mem⟩
theorem accepts (r : Request) : (spec r).ok ↔ Clean r.data r.len := by
  simpa [spec,validated] using r.valid
theorem ok (r : Request) (h : Clean r.data r.len) :
    (spec r).out=#[Bytes.view r.view,some (token 0 r.len),none,none] := by
  simp [spec,output,Request.answer,h.valid,UTF8.valid,validated]
theorem error (r : Request) (h : ¬Clean r.data r.len) :
    ∃ n k, (spec r).out=#[Bytes.view r.view,none,word n.toUInt64,word k.toUInt64] ∧
      Clean r.data n ∧ n<r.len ∧ bad (next r.data n) (r.len-n) k ∧ k≤3 := by
  cases t : r.answer.error
  · exact (h (r.valid.mp t)).elim
  · rename_i k
    exact ⟨r.answer.used,k,by simp [spec,output,t,err,validated,word],r.exact.1,cause r.exact t⟩

def code (name : String) : List Instr :=
  [.step (.call name [] [0,2,3] []) 1 4,
   .step (.set 4 (.lit 0)) 2 2,
   .step (.pack 1 [4,2]) 3 3,
   .ret true,.ret false]
abbrev Validator (p : Checked) := Library.Worker p (Raw.Worker p)
def entered (v : ByteView) := #[Bytes.view v,none,none,none,none]
def resume (v : ByteView) (a : Verdict) := #[Bytes.view v,none,word a.used.toUInt64,err a,none]
private theorem success (body : Body q (code name) 1) (v : ByteView) (n : Nat) :
    Returns p pol 3 ⟨q,1,resume v (UTF8.valid n)⟩ mem true (output v (UTF8.valid n)) mem := by
  let built := #[Bytes.view v,some (token 0 n),none,none,none]
  let temp := #[Bytes.view v,none,word n.toUInt64,none,word 0]
  have a : runOp pol (resume v (UTF8.valid n)) mem (.set 4 (.lit 0))=.ok ⟨true,temp,mem⟩ := rfl
  have b : runOp pol temp mem (.pack 1 [4,2])=.ok ⟨true,built,mem⟩ := rfl
  have done : Returns p pol 1 ⟨q,3,built⟩ mem true _ mem := ⟨built,Library.ret (body.site 3),show Prefix (output v (UTF8.valid n)) built from rfl⟩
  exact done.before ((Library.step (body.site 1) a).trans (Library.step (body.site 2) b))
private theorem rest (body : Body q (code name) 1) (v : ByteView) (a : Verdict) :
    Returns p pol 3 ⟨q,if validated a then 1 else 4,resume v a⟩ mem (validated a) (output v a) mem := by
  rcases a with ⟨n,_|k⟩
  · exact success body v n
  · exact ⟨_,Library.ret (body.site 4),rfl⟩
def implementation (t : Validator p) (b : Body q (code t.name) 1) : Adapter.Implementation spec p q where
  cost := ⟨t.cert.cost.fixed+4,t.cert.cost.rate⟩
  executes r := by
    have run_ := t.cert.executes r
    have pass : ([0,2,3].map fun i => (entered r.view)[i]!).toArray=UTF8.args r := rfl
    have restore : restoreArgs (moveArgs (entered r.view) [0,2,3]) [0,2,3] (form r r.answer) = resume r.view r.answer := rfl
    have call_ := t.call (b.site 0) pass run_ (Nat.le_refl 3) restore (rest b r.view r.answer)
    change Returns _ _ (t.cert.cost.fixed+4+t.cert.cost.rate*r.len) (Machine.frame q (args r.view)) _ _ _ _
    rw [show t.cert.cost.fixed+4+t.cert.cost.rate*r.len=t.cert.cost.bound r.len+1+3 by unfold Adapter.Cost.bound; omega,
      Machine.frame,entry_vacant_locals b.vacant]
    exact call_
def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) := do
  let t ← Library.Worker.find? p q 0 (Raw.raw? p)
  let body ← body? q (code t.name) 1
  return implementation t body.down
end Borrow
end Views

end Vive.Core.Reference.Library.UTF8
