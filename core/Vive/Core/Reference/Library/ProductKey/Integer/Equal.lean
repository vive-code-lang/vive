-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ProductKey.Integer.Fold

/-! The built-in octet comparison uses two value slots. The generated
    integer comparison reuses one after extracting the first operand. -/
namespace Vive.Core.Reference.Library.ProductKey.Integer
open ContentKey Machine
variable {d : IntDomain} (x y : Integer d)

private def dst (two : Bool) := if two then 5 else 3
private def out (two : Bool) := if two then 6 else 5
private def chooseOp (two : Bool) : Op := .select .eq 2 (.reg 4) (.reg (out two)) (.lit 1) (.lit 0)
private def comparing (d : IntDomain) (two : Bool) : List Instr :=
  [.step (.scalar 3 (.project 0 ⟨true,[]⟩)) 1 1,.step (.scalar 4 (convert d 3)) 2 2,
   .step (.scalar (dst two) (.project 1 ⟨true,[]⟩)) 3 3,
   .step (.scalar (out two) (convert d (dst two))) 4 4,.step (chooseOp two) 5 5,.ret true]

private def answer := if ContentKey.same x y then (1:UInt64) else 0
private def row (two : Bool) (v : UInt64) (a b c e : Option Value := none) :=
  pair x y v ++ (if two then #[a,b,c,e] else #[c.orElse (fun _ => a),b,e])

private theorem choose (two : Bool) (s : Slots)
    (a : readArg s (.reg 4)=.ok x.bits) (b : readArg s (.reg (out two))=.ok y.bits) :
    runOp pol s m (chooseOp two) = .ok ⟨true,s.set! 2 (word (answer x y)),m⟩ := by
  have lit (v) : readArg s (.lit v)=.ok v := rfl
  have h : answer x y = if x.bits=y.bits then 1 else 0 := by
    change (if decide ([x.bits]=[y.bits]) then _ else _) = _
    simp
  by_cases eq : x.bits=y.bits <;>
    simp [h,chooseOp,runOp,a,b,lit,eq,IR.Cmp.eval,bind,Except.bind,pure,Except.pure,word]

private theorem compares (two : Bool) (h : Body q (comparing d two) (if two then 4 else 3)) :
    Returns p pol 6 (frame q (pair x y 1)) m true (pair x y (answer x y)) m := by
  let t := row x y two 1 (some x.stored)
  let u := row x y two 1 (some x.stored) (word x.bits)
  let v := row x y two 1 (some x.stored) (word x.bits) (some y.stored)
  let w z := row x y two z (some x.stored) (word x.bits) (some y.stored) (word y.bits)
  let s := pair x y 1 ++ Array.replicate (if two then 4 else 3) none
  have load : runOp pol s m (.scalar 3 (.project 0 ⟨true,[]⟩))=.ok ⟨true,t,m⟩ := by cases two <;> rfl
  have first : runOp pol t m (.scalar 4 (convert d 3))=.ok ⟨true,u,m⟩ := by
    rw [encode x (t:=t) (i:=3) (by cases two <;> rfl)]
    cases two <;> rfl
  have read : runOp pol u m (.scalar (dst two) (.project 1 ⟨true,[]⟩))=.ok ⟨true,v,m⟩ := by cases two <;> rfl
  have second : runOp pol v m (.scalar (out two) (convert d (dst two)))=.ok ⟨true,w 1,m⟩ := by
    rw [encode y (t:=v) (i:=dst two) (by cases two <;> rfl)]
    cases two <;> rfl
  have end_ : runOp pol (w 1) m (chooseOp two)=.ok ⟨true,w (answer x y),m⟩ := by
    rw [choose x y two (w 1) (by cases two <;> rfl) (by cases two <;> rfl)]
    cases two <;> rfl
  rw [frame,entry_vacant_locals h.vacant]
  refine ⟨w (answer x y),?_,by cases two <;> rfl⟩
  exact (step (h.site 0) load).trans ((step (h.site 1) first).trans ((step (h.site 2) read).trans
    ((step (h.site 3) second).trans ((step (h.site 4) end_).trans (ret (h.site 5))))))

def equal? [DecidableEq Instr] (d : IntDomain) (p : Checked) (q : CheckedProc) :
    Option (Comparing (Integer d) p q) := do
  let two := q.decl.locals.length == 4
  let c ← body? q (comparing d two) (if two then 4 else 3)
  return ⟨⟨6,0⟩,fun x y => compares x y two c.down⟩

instance : Operations (Integer d) where
  fold? := Integer.fold? d
  equal? := Integer.equal? d

end Vive.Core.Reference.Library.ProductKey.Integer
