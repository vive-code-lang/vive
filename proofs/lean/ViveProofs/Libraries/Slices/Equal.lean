-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Ends

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

namespace Equal

def Same (key : StructuralKeys.Plan) (a b : View) :=
  a.n = b.n ∧ ∀ i, i < b.n → key.same (a.read i) (b.read i)

theorem same_iff : Same key a b ↔ a.n = b.n ∧ Edge.front.Matches key a b := by
  unfold Same Edge.Matches Edge.Matching Edge.start Edge.tag
  simp only [↓reduceIte,Nat.zero_add]
  constructor
  · rintro ⟨h,v⟩; exact ⟨h,by omega,v⟩
  · rintro ⟨h,_,v⟩; exact ⟨h,v⟩

def code (test : String) : List Instr :=
  [.step (.set 5 (.lit 0)) 1 1,
   .step (.len 3 0) 2 2,
   .step (.len 4 1) 3 3,
   .step (.cmp .eq (.reg 3) (.reg 4)) 6 4,
   .step (.set 2 (.lit 0)) 5 5,
   .ret true,
   .step (.call test [] [0,1,5,2] []) 7 8,
   .ret true,
   .ret false]

structure Worker (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) where
  test : Target p
  body : Body q (code test.name) 3
  edge : Edge.Worker rs p test.proc ty

def inspect (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) : Option (Worker rs p q ty) := do
  let target ← target p q 6
  let body ← body? q (code target.name) 3
  let edge ← Edge.inspect rs p target.proc ty
  return ⟨target,body.down,edge⟩

theorem run (g : Worker rs p q ty) (live : a.Valid g.edge.key) (ok : b.Valid g.edge.key) :
    Decides p pol q m (Ends.args a b) (Same g.edge.key a b) := by
  apply decideResult
  let s := (Bank.empty.set 0 a.slot).set 1 b.slot
  let t := g.body
  refine Produces.start t (s := s) (n := 6) ?_ rfl
  refine At.write (t.site 0) 5 0 rfl ?_
  refine length (t.site 1) (v := a) rfl ?_
  refine length (t.site 2) (v := b) rfl ?_
  refine Resident.testEq (t.site 3) rfl rfl a.sized b.sized ?_ ?_
  · intro size
    obtain ⟨_,answer,ran,matched⟩ := Edge.run (m := m) (pol := pol) g.edge live ok .front
    refine At.call g.test (t.site 6) (·.put 2 (StructuralKeys.bit answer)) ran rfl (by exact Nat.le_refl 4)
      (restore_set (by simp) rfl) ?_
    refine At.finish (t.site 7) (Ends.args a b (word (StructuralKeys.bit answer))) rfl ⟨answer,rfl,rfl,rfl,?_⟩
    simpa only [same_iff,size,true_and] using matched
  · intro size
    refine At.write (t.site 4) 2 0 rfl ?_
    refine At.finish (t.site 5) (Ends.args a b (word 0)) rfl ⟨false,rfl,rfl,rfl,?_⟩
    simp [Same,size]

end Equal

end ViveProofs.Libraries.Slices
