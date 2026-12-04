-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Cloning.Repeat.Loop
import Vive.Core.Reference.Library.Call

/-! Checked multiplication and allocation determine the complete
    refusal frame. The successful case joins the two loop
    invariants, including when one of the extents is zero. -/
namespace Vive.Core.Reference.Library.Collection

namespace Cloning
namespace Repeat

open Request
variable {r : Request} {p : Checked} {q : CheckedProc} (b : Shape q)
def blank (r : Request) := r.before none none none none
def measured (r : Request) := r.before (word_ r.width) none none none
def product (r : Request) := r.before (word_ r.width) (word r.high) none none
local notation "op" => runOp r.policy
local notation "go" => run p r.policy q
private theorem size : op (blank r) r.mem (.len 5 0)=.ok ⟨true,measured r,r.mem⟩ := rfl
private theorem mulHi : op (measured r) r.mem (.bin .mulHi 6 (.reg 5) (.reg 1))=.ok ⟨true,product r,r.mem⟩ := rfl
private theorem ok_ : op (product r) r.mem (.cmp .eq (.reg 6) (.lit 0))=.ok ⟨decide r.fits_,product r,r.mem⟩ := by
  rw [←r.high_zero];rfl
private theorem mul : op (product r) r.mem (.bin .mul 7 (.reg 5) (.reg 1))=.ok ⟨true,r.beforeInit,r.mem⟩ := by
  unfold beforeInit word_
  rw [←r.multiply];rfl
private theorem alloc (h : r.fits_) : op r.beforeInit r.mem (.init 2 (.reg 7))=
    .ok ⟨r.ok,if r.ok then r.start else r.beforeInit,r.after⟩ := by
  have val : readArg r.beforeInit (.reg 7)=.ok r.total.toUInt64 := rfl
  have n : r.total.toUInt64.toNat=r.total := UInt64.toNat_ofNat_of_lt' h
  have req : Reference.request r.policy r.mem r.total=(r.ok,r.after) := by
    change _=r.result; simp [result,h]
  simp only [runOp,val,n,req,bind,Except.bind,pure,Except.pure]
  cases r.ok <;> rfl
private theorem stop (h : r.fits_) : op r.start r.after (.cmp .eq (.reg 7) (.lit 0))=.ok ⟨decide (r.total=0),r.start,r.after⟩ := by
  have eq : (r.total.toUInt64==0)=decide (r.total=0) := by
    apply Bool.eq_iff_iff.mpr
    simp [←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' h]
  rw [←eq];rfl
include b
private theorem before :
    Machine.exec p r.policy (n+3) (Machine.frame q (r.args none)) [] r.mem=
      go r.mem n (if r.fits_ then 3 else 18) (product r) := by
  rw [Machine.frame,entry_vacant_locals b.vacant]
  change go r.mem (n+3) 0 (blank r)=_
  rw [step (b.site 0) size,if_pos rfl,step (b.site 1) mulHi,if_pos rfl,step (b.site 2) ok_]
  simp
private theorem acquire (h : r.fits_) :
    Machine.exec p r.policy (n+5) (Machine.frame q (r.args none)) [] r.mem=
      go r.after n (if r.ok then 5 else 18) (if r.ok then r.start else r.beforeInit) := by
  rw [before b,if_pos h,step (b.site 3) mul,if_pos rfl,step (b.site 4) (alloc h)]
private theorem success (h : r.fits_) :
    Returns p r.policy (3+9*r.total) ⟨q,5,r.start⟩ r.after true (r.args r.vector) r.after := by
  have test := stop h
  by_cases empty : r.total=0
  · rw [decide_eq_true empty] at test
    have done : Returns p r.policy 1 ⟨q,16,r.start⟩ r.after true (r.args r.vector) r.after := by
      refine ⟨_,ret (b.site 16),?_⟩; rw [r.empty empty];rfl
    exact (done.before (step (b.site 5) test)).extend (by omega)
  · rw [decide_eq_false empty] at test
    exact ((execute b empty).before (step (b.site 5) test)).extend (by omega)
def make : Adapter.Implementation Request.spec p q where
  cost := ⟨8,9⟩
  executes r := by
    change Returns p r.policy (8+9*r.total) (Machine.frame q (r.args none)) r.mem r.ok (r.args r.out) r.after
    by_cases h : r.fits_
    · cases receipt : r.ok
      · have trip := acquire (n:=1) (p:=p) b h
        simp only [receipt,Bool.false_eq_true,↓reduceIte] at trip
        have done : Returns p r.policy 1 ⟨q,18,r.beforeInit⟩ r.after false (r.args r.out) r.after := by
          refine ⟨_,ret (b.site 18),?_⟩; rw [out,receipt];rfl
        exact (done.before trip).extend (by omega)
      · have trip := acquire (n:=3+9*r.total) (p:=p) b h
        simp only [receipt,↓reduceIte] at trip
        rw [out,if_pos receipt]
        exact ((success b h).before trip).extend (by omega)
    · have eq : r.result=(false,r.mem) := if_neg h
      simp only [Request.ok,after,out,eq,Bool.false_eq_true,↓reduceIte]
      have done : Returns p r.policy 1 ⟨q,18,product r⟩ r.mem false (r.args none) r.mem := ⟨_,ret (b.site 18),rfl⟩
      have trip := before (n:=1) (r:=r) (p:=p) b
      rw [if_neg h] at trip
      exact (done.before trip).extend (by omega)
omit b
def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) := (body? q code 7).map fun s=>make (p:=p) s.down
namespace Once
def req (s : Repeat.Source) := Request.mk s 1
def args (s : Repeat.Source) (x : Option Value) := #[(req s).arg,x]
def spec (s : Repeat.Source) := {(req s).spec with args:=args s none,out:=args s (req s).out}
def call (name : String) : List Instr := [.step (.set 2 (.lit 1)) 1 1,.step (.call name [] [0,2,1] []) 2 3,.ret true,.ret false]
abbrev Worker (p : Checked) := Library.Worker p (Adapter.Implementation Request.spec p)
def slots (r : Request) (dst : Option Value) := #[r.arg,dst,word r.copies]
def build (t : Worker p) (body_ : Body q (call t.name) 1) : Adapter.Implementation spec p q where
  cost := ⟨t.cert.cost.fixed+3,t.cert.cost.rate⟩
  executes s := by
    let r := req s
    have pass : ([0,2,1].map fun i => (slots r none)[i]!).toArray=r.spec.args := rfl
    have restore : restoreArgs (moveArgs (slots r none) [0,2,1]) [0,2,1] r.spec.out=slots r r.out := rfl
    have terminal : Returns p r.policy 1 ⟨q,if r.ok then 2 else 3,slots r r.out⟩ r.after r.ok (args s r.out) r.after := by
      cases r.ok
      · exact ⟨_,ret (body_.site 3),rfl⟩
      · exact ⟨_,ret (body_.site 2),rfl⟩
    have copy := t.call (body_.site 1) pass (t.cert.executes r) (Nat.le_refl 3) restore terminal
    have first : runOp r.policy #[r.arg,none,none] r.mem (.set 2 (.lit 1))=.ok ⟨true,slots r none,r.mem⟩ := rfl
    have done := copy.before (step (body_.site 0) first)
    change Returns _ _ (t.cert.cost.fixed+3+t.cert.cost.rate*r.total) (Machine.frame q (args s none)) _ _ _ _
    rw [Machine.frame,entry_vacant_locals body_.vacant]
    exact done.extend (by change (t.cert.cost.fixed+t.cert.cost.rate*r.total)+1+1+1≤_;omega)
def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) := do
  let t ← Library.Worker.find? p q 1 (Repeat.read? p)
  let b ← body? q (call t.name) 1
  return build t b.down
theorem copied (s : Repeat.Source) : (req s).vector=Value.buffer s.data.size (req s).row.toArray := by
  simp [req,vector,rows,total,times,Request.width]
end Once
end Repeat
end Cloning

end Vive.Core.Reference.Library.Collection
