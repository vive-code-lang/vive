-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ProductKey.Equal.Frame

/-! An unequal field jumps to the final return. Each comparison reads
    exactly the corresponding field from the two original records. -/
namespace Vive.Core.Reference.Library.ProductKey.Equal
open Machine ContentKey Adapter
variable [ContentKey X] (fmt : Layout X) (p : Checked) (q : CheckedProc)

def start (i : Nat) := 4*i+1
def reply (fs : List (Field X)) (x y : X) : UInt64 := if matchAll fs x y then 1 else 0

structure Path (i : Nat) (rest : List (Field X)) where
  cost : Cost
  run : ∀ {pol m}, fmt.fields.drop i = rest → ∀ x y,
    Returns p pol (cost.bound (words rest y)+1)
      ⟨q,start i,pair x y 1++blank (2*fmt.fields.length)⟩ m true (pair x y (reply rest x y)) m

def stop (last : q.code[start i]?=some (.ret true)) : Path fmt p q i [] :=
  ⟨⟨0,0⟩,fun _ x y => ⟨_,ret last,visible (pair x y 1) _⟩⟩

private theorem test (x y : X) (v : UInt64) (t : Slots) :
    runOp pol (pair x y v++t) m (.cmp .eq (.reg 2) (.lit 1))=.ok ⟨v==1,pair x y v++t,m⟩ := by
  have got := number (pair x y v) t (j:=2) (v:=v) rfl
  have lit : readArg (pair x y v++t) (.lit 1)=.ok 1 := rfl
  simp only [runOp,got,lit,bind,Except.bind,pure,Except.pure,IR.Cmp.eval]

def compares (i n : Nat) (name : String) (j : Nat) : Prop :=
  q.code[start i]?=some (.step (.borrow (3+2*i) 0 ⟨true,[i]⟩) (start i+1) (start i+1)) ∧
  q.code[start i+1]?=some (.step (.borrow (3+(2*i+1)) 1 ⟨true,[i]⟩) (start i+2) (start i+2)) ∧
  q.code[start i+2]?=some (.step (.call name [] [3+2*i,3+(2*i+1),2] []) j j) ∧
  q.code[j]?=some (.step (.endLoans [3+2*i,3+(2*i+1)]) (start i+3) (start i+3)) ∧
  q.code[start i+3]?=some (.step (.cmp .eq (.reg 2) (.lit 1)) (start (i+1)) (start n))

def push (a : Field X) (next : Path fmt p q (i+1) fs) (sub : Worker p (Comparing a.Key p))
    (h : compares q i fmt.fields.length sub.name j)
    (last : q.code[start fmt.fields.length]?=some (.ret true)) : Path fmt p q i (a::fs) where
  cost := charge 5 sub.cert.cost next.cost
  run {pol m} cursor x y := by
    obtain ⟨b,c,d,e,g⟩ := h
    have hit := current cursor
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
    let n := fmt.fields.length
    let v : UInt64 := if a.same x y then 1 else 0
    have rest : Returns p pol (next.cost.bound (words fs y)+1)
        ⟨q,if v==1 then start (i+1) else start n,pair x y v++blank (2*n)⟩ m true (pair x y (reply (a::fs) x y)) m := by
      by_cases ok : a.same x y
      · simpa [v,ok,reply,matchAll] using next.run (pol:=pol) (m:=m) (following cursor) x y
      · have done : Returns p pol 1 ⟨q,start n,pair x y 0++blank (2*n)⟩ m true (pair x y 0) m :=
          ⟨_,ret last,visible _ _⟩
        simp only [v,if_neg ok,reply,matchAll,List.all_cons,Bool.and_eq_true,ok,false_and,↓reduceIte]
        exact done.extend (by omega)
    have finish := rest.before ((step e (release a x y i n v)).trans (step g (test x y v (blank (2*n)))))
    have call := sub.call d (feed a x y i n lt) (sub.cert.run (a.project x) (a.project y))
      (Nat.le_refl _) (restore a x y i n lt v) finish
    have all := call.before ((step b (first a x y i n hit)).trans (step c (second a x y i n hit)))
    have money := charged sub.cert.cost next.cost 5 (a.units y) (words fs y)
    exact all.extend (by simp only [words,List.map_cons,List.sum_cons,Field.units] at money ⊢;omega)

def path? [DecidableEq Instr] (last : q.code[start fmt.fields.length]?=some (.ret true))
    (i : Nat) : (rest : List (Field X)) → Option (Path fmt p q i rest)
  | [] => if h : q.code[start i]?=some (.ret true) then some (stop fmt p q h) else none
  | a::fs => do
    let sub ← Worker.find? p q (start i+2) (Operations.equal? (K:=a.Key) p)
    let j := start fmt.fields.length+1+i
    let _ : Decidable (compares q i fmt.fields.length sub.name j) := by unfold compares;infer_instance
    if h : compares q i fmt.fields.length sub.name j then
      return push fmt p q a (← path? last (i+1) fs) sub h last
    none

private theorem ready (x y : X) (t : Slots) :
    runOp pol (pair x y 1++t) m (.set 2 (.lit 1))=.ok ⟨true,pair x y 1++t,m⟩ := by
  have h : (pair x y 1++t).set! 2 (word 1)=pair x y 1++t := by
    rw [writeFirst _ _ 2 (by simp [pair])]; rfl
  simp only [runOp,readArg,bind,Except.bind,pure,Except.pure]
  unfold word at h
  rw [h]

def read? [DecidableEq Instr] : Option (Comparing X p q) := do
  if h : VacantLocals q (2*fmt.fields.length) ∧
      q.code[0]?=some (.step (.set 2 (.lit 1)) 1 1) ∧
      q.code[start fmt.fields.length]?=some (.ret true) then
    let path ← path? fmt p q h.2.2 0 fmt.fields
    return ⟨path.cost.next.next,fun {pol m} x y => by
      have run := (path.run (pol:=pol) (m:=m) rfl x y).before (step h.2.1 (ready x y _))
      rw [fmt.units,fmt.same,frame,entry_vacant_locals h.1]
      exact run.extend (by simp only [Cost.bound,Cost.next];omega)⟩
  none

end Vive.Core.Reference.Library.ProductKey.Equal
