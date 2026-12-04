-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.PlacementCode

/-! The selected predecessor and successor are the two handles
    bordering the logical split chosen by the caller. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Placement
open Stages
variable (x : Site)
def boundary (x : Site) (d : Scalar × Scalar) :=
  evaluate x.context.input d.1=last x.left ∧ evaluate x.context.input d.2=first x.right
@[simp] theorem flag : evaluate x.context.input Code.flag=x.before_ := rfl
@[simp] theorem handle : evaluate x.context.input Linked.Code.current=x.focus.handle := rfl
private theorem front : evaluate x.context.input Linked.Code.head=first x.items := x.managed.active.front
private theorem tail : evaluate x.context.input Linked.Code.tail=last x.items := x.managed.active.back
theorem ends (b : Bool) (eq : x.before=b) (off : x.focus=.off xs) : boundary x (Code.end_ b) := by
  have whole : x.items=xs := by rw [←x.agrees,off]; rfl
  cases b <;>
    simp only [boundary,Code.end_,Site.left,Site.right,Focus.prefix_,Focus.suffix,off,eq,Bool.false_eq_true,↓reduceIte,front,tail,whole] <;>
    constructor <;> first | rfl | exact True.intro
theorem choose (t : Bool → Work α) (h : Continues x.context.input (t x.before) p) :
    Continues x.context.input (Code.choose t) p := by
  by_cases z : x.before_=0
  · apply true_ (by rw [Context.isZero,flag,z]; decide)
    simpa [Site.before,reverse,z] using h
  · apply false_ (by rw [Context.isZero,flag]; exact decide_eq_false z)
    simpa [Site.before,reverse,z] using h
private theorem present (focus_ : x.focus=.on l n k) : x.arena.At (first l) n (first k) := by
  have h := x.managed.active
  rw [←x.agrees,focus_] at h
  exact Focus.present h
theorem middle (b : Bool) (side : x.before=b) (focus_ : x.focus=.on l n k) :
    Continues x.context.input (Code.current b) (boundary x) := by
  have at_ := present x focus_
  have state : x.context.arena=x.arena := rfl
  have key : evaluate x.context.input Linked.Code.current=n.id := by rw [handle,focus_]; rfl
  have valid : Linked.valid (evaluate x.context.input Linked.Code.current) := by rw [key]; exact at_.valid
  have prev : evaluate x.context.input (Code.neighbor true)=first l := by
    rw [Code.neighbor,Context.near _ valid,state,key,at_.before]; rfl
  have next : evaluate x.context.input (Code.neighbor false)=first k := by
    rw [Code.neighbor,Context.near _ valid,state,key,at_.after]; rfl
  apply checked
  · rw [Code.offset,Context.bounded _ valid,state,key]
    cases b <;> simp [at_.before,at_.after]
  · cases b <;>
      simp only [boundary,Bool.false_eq_true,↓reduceIte,Site.left,Site.right,Focus.prefix_,Focus.suffix,side,focus_,key,prev,next] <;>
      simp [last,first]

theorem cursorPair : Continues x.context.input Code.fromCursor (boundary x) := by
  cases pos : x.focus
  · apply true_ (by rw [Context.isZero,handle,pos]; rfl)
    exact choose x _ (supplied (ends x x.before rfl pos))
  · apply false_ (by rw [Context.isZero,handle,pos]; exact decide_eq_false (present x pos).valid.1)
    exact choose x _ (middle x _ rfl pos)
theorem pair (m : Mode) (x : Request m) : Continues (input m x) (Code.pair m) (boundary (site m x)) := by
  cases m
  · rename_i b
    apply supplied
    apply ends
    · cases b <;> rfl
    · rfl
  · exact cursorPair x
end Placement
end Linked

end Vive.Core.Reference.Library.Collection
