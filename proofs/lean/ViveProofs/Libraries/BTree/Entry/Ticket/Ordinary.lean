-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Ticket.Recover
import ViveProofs.Libraries.BTree.Into.Drain

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace Ticket

namespace Ordinary

def code (lookup : String) : List Instr :=
  [.step (.call lookup [] [0, 1, 2, 3, 4] []) 1 3,
   .step (.drop 1) 2 2,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  lookup : Target p
  body : Body q (code lookup.name) 0
  lookupJob : Ticket.Layout p lookup.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let lookup ← target p q 0
  let body ← body? q (code lookup.name) 0
  return ⟨lookup,body.down,
    ← Ticket.inspect p lookup.proc key⟩

def after_ (x : Needle v) (s : Position) (m : Memory) := if s.hit then release x.needle m else m

theorem worker {v : Arena} (g : Layout p q v.projection) (x : Needle v) (ok : Valid v) :
    ∃ n pos, Returns p pol n (Machine.frame q (args x)) m pos.hit (result x false pos) (after_ x pos m) ∧ pos.valid x := by
  obtain ⟨_,pos,ran,valid⟩ := recover (pol:=pol) (m:=m) g.lookupJob x ok
  have proof : ∃ n, Returns p pol n (Machine.frame q (args x)) m pos.hit (result x false pos) (after_ x pos m) := by
    apply StructuralKeys.Owned.returns
    let u := (Bank.empty.set 0 (some v.object)).set 1 (some x.needle)
    refine Produces.start g.body (n:=5) (s:=u) ?_ rfl
    cases pos with
    | occupied i =>
      let dst := result x false (.occupied i)
      refine At.call g.lookup (g.body.site 0) (fun z => ((z.set 0 none).set 2 (some (occupied v i))).set 3 (some (v.value i))) ran rfl
        (by exact Nat.le_refl 5) (Resident.restore_three (by simp) (by simp) (by simp) rfl) ?_
      refine Into.dispose (g.body.site 1) x.needle rfl ?_
      exact At.finish (g.body.site 2) dst rfl ⟨rfl,rfl,rfl⟩
    | vacant a j =>
      let dst := result x false (.vacant a j)
      refine At.call g.lookup (g.body.site 0) (fun z => ((z.set 0 none).set 1 none).set 4 (some (vacant x a j))) ran rfl
        (by exact Nat.le_refl 5) (Resident.restore_three (by simp) (by simp) (by simp) rfl) ?_
      exact At.finish (g.body.site 3) dst rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨n,h⟩ := proof
  exact ⟨n,pos,h,valid⟩

end Ordinary

end Ticket

end Entry

end ViveProofs.Libraries.BTree
