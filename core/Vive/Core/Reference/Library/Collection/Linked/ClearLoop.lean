-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Clear
import Vive.Core.Reference.Library.Call

/-! Each iteration calls the actual selected front-pop worker and
    drops its returned item. The induction follows the remaining
    logical sequence through the physical back edge. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Clear
open Machine
abbrev Pop (p : Checked) := Adapter.Implementation (Removal.spec (.pop false false)) p
def code (name : String) (types : List Ty) : List Instr :=
  [.step (.call name types [0,1] []) 1 3,.step (.drop 1) 2 2,.jump 0,.ret true]
structure Kernel (p : Checked) (q : CheckedProc) where
  child : Worker p (Pop p)
  types : List Ty
  body : Body q (code child.name types) 1
def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Kernel p q) := do
  let some (.step (.call _ tys _ _) _ _) := (q.code[0]? : Option Instr) | none
  let c ← Worker.find? p q 0 (Removal.certify? (.pop false false) p)
  return ⟨c,tys,(←body? q (code c.name tys) 1).down⟩
private def pair (a : Arena) (v : Option Value := none) := #[some a.pack,v]
def Kernel.count (c : Kernel p q) := c.child.cert.cost.fixed
def Kernel.cost (c : Kernel p q) := Adapter.Cost.mk (c.count+2) (c.count+3)
namespace Kernel
variable (c : Kernel p q)
private theorem front (x : Full) :
    let item := x.items.head?
    Returns p x.policy c.count (Machine.frame c.child.proc (pair x.arena)) x.mem item.isSome
      (pair (item.elim x.arena x.arena.release) (item.map Node.item)) x.mem := by
  have h := c.child.cert.executes x
  change (Removal.spec (.pop false false) x).runs p c.child.proc c.count at h
  rw [Into.side_eq] at h
  simp only [Into.side,Full.pop_arena] at h
  exact h
private theorem enter (sub : Returns p policy c.count (Machine.frame c.child.proc (pair a)) m ok (pair out v) m)
    (cont : Returns p policy n ⟨q,if ok then 1 else 3,pair out v⟩ m true (one d) end_) :
    Returns p policy (c.count+1+n) ⟨q,0,pair a⟩ m true (one d) end_ :=
  c.child.call (types:=c.types) (args:=[0,1]) (c.body.site 0) rfl sub (by simp [pair]) rfl cont
private theorem stop (c : Kernel p q) (a : Arena) (m : Memory) :
    Returns p policy 1 ⟨q,3,pair a⟩ m true (one a) m :=
  ⟨pair a,ret (c.body.site 3),rfl⟩
private theorem consume (c : Kernel p q) (item : Value)
    (next : Returns p policy fuel ⟨q,0,pair a⟩ (Reference.release item m) true (one d) final_) :
    Returns p policy (fuel+2) ⟨q,1,pair a (some item)⟩ m true (one d) final_ := by
  have dropped : runOp policy (pair a (some item)) m (.drop 1)=.ok ⟨true,pair a,Reference.release item m⟩ := rfl
  exact next.before ((Library.step (n:=fuel+1) (c.body.site 1) dropped).trans (Library.jump (c.body.site 2)))
theorem loop (c : Kernel p q) (xs : List Node) (x : Full) (h : x.items=xs) :
    Returns p x.policy (c.cost.bound xs.length) ⟨q,0,pair x.arena⟩ x.mem true
      (one (list x.arena xs)) (memory x.mem xs) := by
  induction xs generalizing x with
  | nil =>
    have k := c.front x
    rw [h] at k
    have done := c.enter k (stop c x.arena x.mem)
    exact done
  | cons n ns ih =>
    have list_ : x.arena.Represents (n::ns) := h ▸ x.represents
    let next : Full := ⟨⟨x.arena.release n,x.policy,Reference.release n.item x.mem⟩,ns,Arena.remove (xs:=[]) list_⟩
    have tail := ih next rfl
    have cont := consume c n.item tail
    have k := c.front x
    rw [h] at k
    have start := c.enter k cont
    have sum : c.cost.bound (n::ns).length=c.count+1+(c.cost.bound ns.length+2) := by
      simp [cost,Adapter.Cost.bound,Nat.mul_add]; omega
    rw [sum]; exact start
end Kernel
def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) := do
  let c ← read? p q
  return ⟨c.cost,fun x => by
    unfold Adapter.Call.runs; rw [Machine.frame,entry_vacant_locals c.body.vacant]
    exact c.loop x.items x rfl⟩
end Clear
end Linked

end Vive.Core.Reference.Library.Collection
