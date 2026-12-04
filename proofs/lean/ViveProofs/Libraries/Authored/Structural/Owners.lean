-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Structural.Model

/-! The owning helpers borrow their operands around the traversal and
    end those loans on return. Owner keys compare lexicographically
    by contents and fold a length followed by the resident words. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Structural
open Reference Reference.Library IndexedSort
open StructuralKeys (Plan Relation)

namespace Owners
open StructuralKeys

def compareCode (name : String) : List Instr :=
  [.step (.borrow 3 0 ⟨false,[]⟩) 1 1,
   .step (.borrow 4 1 ⟨false,[]⟩) 2 2,
   .step (.call name [] [3,4,2] []) 4 4,
   .ret true,.step (.endLoans [3,4]) 5 5,.jump 3]
def foldCode (name : String) : List Instr :=
  [.step (.borrow 2 0 ⟨false,[]⟩) 1 1,
   .step (.call name [] [2,1] []) 3 3,
   .ret true,.step (.endLoans [2]) 4 4,.jump 2]

def compare (t : Target p) (child : Body t.proc Owner.Compare.code 5) (body : Body q (compareCode t.name) 2) :
    Verified (relates false .order .owner) p q := ⟨by
  intro r
  let x := r.value
  let y := r.other
  obtain ⟨_,v,ran,ans⟩ := Owner.Compare.fromInitial (p:=p) child r.state r.policy r.mem x y r.live r.valid
  let b := ((Bank.empty.set 0 (some x)).set 1 (some y)).put 2 r.state
  refine Produces.start body (s:=b) (n:=5) ?_ rfl
  refine At.borrow (body.site 0) x rfl ?_
  refine At.borrow (body.site 1) y rfl ?_
  refine At.call t (body.site 2) (·.put 2 v) ran rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
  refine At.endLoans (body.site 4) rfl ?_
  refine At.jump (body.site 5) ?_
  exact At.finish (body.site 3) (pair false x y v) rfl ⟨v,rfl,rfl,rfl,ans⟩⟩

def merge (t : Target p) (child : Body t.proc Owner.Fold.code 3) (body : Body q (foldCode t.name) 1) :
    Verified (fold false .owner) p q := ⟨by
  intro r
  let x := r.value
  let v := Plan.owner.fold x r.state
  obtain ⟨_,ran⟩ := Owner.Fold.folding (p:=p) child r.policy r.mem x r.live r.state
  refine Produces.start body (s:=(Bank.empty.set 0 (some x)).put 1 r.state) (n:=3) ?_ rfl
  refine At.borrow (body.site 0) x rfl ?_
  refine At.call t (body.site 1) (·.put 1 v) ran rfl (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
  refine At.clear (body.site 3) 2 rfl ?_
  refine At.jump (body.site 4) ?_
  exact At.finish (body.site 2) (unary false x v) rfl ⟨rfl,rfl,rfl⟩⟩

def same (t : Target p) (child : Body t.proc Owner.Equal.code 5) (body : Body q (Owned.equalCodeFrom 0 t.name) 3) :
    Verified (relates false .equality .owner) p q := ⟨by
  intro r
  obtain ⟨n,ran⟩ := Owned.equalFrom t (Owner.Equal.fromInitial child 0) body r.policy r.mem _ _ r.live r.valid
  exact ⟨n,_,_,_,ran,rfl,rfl,rfl⟩⟩

variable [DecidableEq Instr] (p : Checked) (q : CheckedProc)
def fold? : (shared : Bool) → Option (Verified (fold shared .owner) p q)
  | false => do
    let t ← IndexedSort.target p q 1
    let child ← body? t.proc Owner.Fold.code 3
    let own ← body? q (foldCode t.name) 1
    return merge t child.down own.down
  | true => (body? q Owner.Fold.code 3).map fun body => viaFold (Owner.Fold.folding body.down)
def relate? : (shared : Bool) → (op : Relation) → Option (Verified (relates shared op .owner) p q)
  | false,.order => do
    let t ← IndexedSort.target p q 2
    let child ← body? t.proc Owner.Compare.code 5
    let own ← body? q (compareCode t.name) 2
    return compare t child.down own.down
  | false,.equality => do
    let t ← IndexedSort.target p q 3
    let child ← body? t.proc Owner.Equal.code 5
    let own ← body? q (Owned.equalCodeFrom 0 t.name) 3
    return same t child.down own.down
  | true,.order => (body? q Owner.Compare.code 5).map fun body => viaRef (Owner.Compare.fromInitial body.down)
  | true,.equality => (body? q Owner.Equal.code 5).map fun body => viaRef (Owner.Equal.fromInitial body.down)
end Owners
end Structural

end ViveProofs.Libraries.Authored
