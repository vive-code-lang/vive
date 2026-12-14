-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Probe.Start

namespace Vive.Core.Reference.Library.PackedKey.Probe
open Machine Adapter
variable (x : Input) {m : Mode} (c : Certificate m p q)

def start (x : Input) (m : Mode) := (before x m).set! (m.choose 8 7) none
def spec (m : Mode) (x : Input) : Call :=
  ⟨x.args m,x.r.mem,x.r.policy,x.work,x.answer.isSome,x.result m x.search.cursor x.answer,x.r.mem⟩

include c in
private theorem locates :
    x.finishes m p (c.walkCost x+5) ⟨q,m.choose 1 2,start x m⟩ := by
  let a := m.choose [1,2,8] [6,3,7]
  have site : q.code[m.choose 1 2]?=some (.step (.call c.home.name [] a []) (m.choose 2 3) (m.choose 2 3)) := by
    rw [c.body.site];cases m <;>rfl
  have sub := c.home.cert.runs (policy:=x.r.policy) (m:=x.r.mem) x.valid.layout.fits x.key
  let out := WordMap.Home.output x.table.width x.key
  have pass : (a.map ((start x m)[·]!)).toArray=WordMap.Home.args x.table.width x.key := by cases m <;>rfl
  have cover : a.length≤out.size := by cases m <;>exact Nat.le_refl _
  have receive : restoreArgs (start x m) a out=before x m := by
    cases m <;>apply Array.toList_inj.mp <;>
      simp only [a,Mode.choose,restoreArgs,List.zipIdx_cons,List.zipIdx_nil,List.foldl_cons,List.foldl_nil,
        Array.set!_eq_setIfInBounds,Array.toList_setIfInBounds] <;>rfl
  have run_ := c.home.call site pass sub cover receive (starts x c)
  exact run_.extend (by omega)

include c in
theorem probe : (spec m x).runs p q (c.walkCost x+7) := by
  let f := (x.args m) ++ Array.replicate m.locals none
  have rest := locates x c
  change x.finishes m p _ (frame q (x.args m))
  rw [frame,entry_vacant_locals c.body.vacant]
  cases m with
  | borrow =>
    have zero : runOp x.r.policy f x.r.mem (.set 6 (.lit 0))=.ok ⟨true,start x .borrow,x.r.mem⟩ := rfl
    exact (Returns.before rest (step (c.body.site 0) zero)).extend (by omega)
  | position =>
    let g := f.set! 5 x.cells
    have loan : runOp x.r.policy f x.r.mem (.borrow 5 0 ⟨false,[0]⟩)=.ok ⟨true,g,x.r.mem⟩ := rfl
    have mask : runOp x.r.policy g x.r.mem (.scalar 6 (.project 0 ⟨false,[1]⟩))=.ok ⟨true,start x .position,x.r.mem⟩ := rfl
    exact Returns.before rest ((step (c.body.site 0) loan).trans (step (c.body.site 1) mask))

def Certificate.cost (c : Certificate m p q) : Cost := OwnerMap.Path.budget ⟨0,0⟩ c.equal.cert.cost 17
theorem Certificate.executes (c : Certificate m p q) (x : Input) : (spec m x).runs p q (c.cost.bound x.work) := by
  have bound := OwnerMap.Path.bound ⟨0,0⟩ c.equal.cert.cost 17 (ContentKey.units x.key)
    x.search.depth (x.table.collisions x.key x.search.depth)
  change _ ≤ c.cost.bound x.work at bound
  apply Returns.extend (probe x c)
  unfold Certificate.walkCost OwnerMap.Path.spent Certificate.price;omega

end Vive.Core.Reference.Library.PackedKey.Probe
