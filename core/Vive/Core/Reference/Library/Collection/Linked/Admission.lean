-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Boundary

/-! A successful allocation plan is sufficient for insertion.
    Both links and the item are installed exactly once. Every
    refusal returns the incoming item with the prepared arena. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Placement
open Stages
variable {x : Site}
def prepared (x : Site) (s : Reserve.Stage) :=
  s.ok=x.ok ∧ Frame x.context s.image x.after.arena ∧ Bundle.state x.context.input s.trace=x.after.mem

theorem admission (h : boundary x (l,k)) (obtained : Select.approves x.context x.toOwned d) :
    Continues x.context.input (Code.prepare l k d) (prepared x) := by
  have ok : d.ok=x.ok := obtained.1
  have mem : Bundle.state x.context.input d.trace=x.after.mem := by rw [Site.memory]; exact obtained.2.2.1
  rw [Code.prepare,ok]
  by_cases allowed : x.ok
  · rw [if_pos allowed]
    have next := Install.fill obtained allowed x.shape h.1 h.2
    apply next.then_
    intro m eq
    have frame : Frame x.context m x.after.arena := by
      rw [Site.after,dif_pos allowed]; exact eq
    exact supplied ⟨ok,frame,mem⟩
  · rw [if_neg allowed]
    have frame : Frame x.context d.image x.after.arena := by
      rw [x.denied allowed]; exact obtained.2.1
    exact supplied ⟨ok,frame,mem⟩
theorem execute (m : Mode) (r : Request m) : Continues (input m r) (Code.run m) (prepared (site m r)) := by
  apply (pair m r).then_
  rintro ⟨l,k⟩ ok
  let x := site m r
  have plan := Select.selected (x:=x.context) (r:=x.toOwned) rfl
  exact plan.then_ (fun _ v => admission ok v)
theorem fields (x : Site) (r : Owned) (f : Frame x.context s r.arena) (c ok : Bool) :
    interpret x.context.input (Code.fields c s ok)=x.frame r c ok := by
  have here : value x.context.input (Linked.Code.cursor s.pack Linked.Code.current)=point r.arena x.focus.handle := by
    rw [Context.cursor,f.pack,handle]; rfl
  cases c <;> cases ok <;>
    simp only [Code.fields,Site.frame,Site.value,Bool.false_eq_true,↓reduceIte,interpret,List.map_cons,List.map_nil,
      Option.map,f.pack,here] <;> rfl
theorem exact (m : Mode) (r : Request m) : (Code.contract m).spec (input m r)=spec m r := by
  let x := site m r
  apply (execute m r).publish
  rintro s ⟨ok,frame,mem⟩
  have before := fields x x.toOwned (Frame.original x.context) (cursor_ m) false
  have after_ := fields x x.after frame (cursor_ m) s.ok
  change Adapter.Call.mk (interpret x.context.input _) _ _ _ s.ok (interpret x.context.input (Code.fields (cursor_ m) s.image s.ok))
    (Bundle.state x.context.input s.trace)=x.spec _
  rw [before,after_,ok,mem]; rfl
theorem complete (m : Mode) (x : Request m) : Reachable.full (spec m x) := by cases m <;> rfl
def certify? (m : Mode) := Reachable.certify? (Code.contract m) (input m) (spec m) (exact m) (complete m)
end Placement
end Linked

end Vive.Core.Reference.Library.Collection
