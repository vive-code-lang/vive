-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ProductKey.Fold.Frame

/-! Folding visits fields in declaration order. The selected child
    returns the updated state before its loan is ended. -/
namespace Vive.Core.Reference.Library.ProductKey.Fold
open ContentKey Machine Adapter
variable [ContentKey X] (fmt : Layout X) (p : Checked) (q : CheckedProc)

structure Path (i : Nat) (rest : List (Field X)) where
  cost : Cost
  run : ∀ {pol m}, fmt.fields.drop i = rest → ∀ x s,
    Returns p pol (cost.bound (words rest x))
      ⟨q,2*i,args x s++blank fmt.fields.length⟩ m true (args x (hash rest x s)) m

def stop (last : q.code[2*i]?=some (.ret true)) : Path fmt p q i [] :=
  ⟨⟨1,0⟩,fun _ x s => ⟨_,ret last,visible (args x s) _⟩⟩

def push (a : Field X) (next : Path fmt p q (i+1) fs) (sub : Worker p (Hashing a.Key true p))
    (b : q.code[2*i]?=some (.step (.borrow (2+i) 0 ⟨true,[i]⟩) (2*i+1) (2*i+1)))
    (c : q.code[2*i+1]?=some (.step (.call sub.name [] [2+i,1] []) j j))
    (e : q.code[j]?=some (.step (.endLoans [2+i]) (2*(i+1)) (2*(i+1)))) : Path fmt p q i (a::fs) where
  cost := charge 3 sub.cert.cost next.cost
  run {pol m} cursor x s := by
    have hit := current cursor
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
    let n := fmt.fields.length
    let u := a.fold x s
    have more := next.run (pol:=pol) (m:=m) (following cursor) x u
    have free := more.before (step e (release a x i n (s:=u)))
    have run_ := sub.call c (feed a x i n lt) (sub.cert.run (a.project x) s)
      (Nat.le_refl _) (restore a x i n lt) free
    have all := run_.before (step b (load a x i n hit))
    have money := charged sub.cert.cost next.cost 3 (a.units x) (words fs x)
    simp only [words,List.map_cons,List.sum_cons,Field.units] at money ⊢
    exact all.extend (by simp only [words,Field.units];omega)

def path? [DecidableEq Instr] (i : Nat) : (rest : List (Field X)) → Option (Path fmt p q i rest)
  | [] => if h : q.code[2*i]?=some (.ret true) then some (stop fmt p q h) else none
  | a::fs => do
    let sub ← Worker.find? p q (2*i+1) (Operations.digest? (K:=a.Key) true p)
    let j := 2*fmt.fields.length+1+i
    if h : q.code[2*i]?=some (.step (.borrow (2+i) 0 ⟨true,[i]⟩) (2*i+1) (2*i+1)) ∧
        q.code[2*i+1]?=some (.step (.call sub.name [] [2+i,1] []) j j) ∧
        q.code[j]?=some (.step (.endLoans [2+i]) (2*(i+1)) (2*(i+1))) then
      return push fmt p q a (← path? (i+1) fs) sub h.1 h.2.1 h.2.2
    none

def read? [DecidableEq Instr] : Option (Hashing X true p q) := do
  if h : VacantLocals q fmt.fields.length then
    let path ← path? fmt p q 0 fmt.fields
    return ⟨path.cost,fun x s => by
      rw [fmt.units,fmt.fold,frame,entry_vacant_locals h]
      exact path.run rfl x s⟩
  none

end Vive.Core.Reference.Library.ProductKey.Fold
