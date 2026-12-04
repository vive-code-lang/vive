-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Place
import Vive.Core.Reference.Library.Collection.Linked.Visit

/-! A cursor insertion chooses a split of the logical list and
    retains the original focus. At exhaustion, inserting before
    appends and inserting after prepends. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Focus
def prefix_ : Focus → Bool → List Node
  | .off xs,true => xs | .off _,false => []
  | .on l _ _,true => l.reverse | .on l n _,false => l.reverse++[n]
def suffix : Focus → Bool → List Node
  | .off _,true => [] | .off xs,false => xs
  | .on _ n r,true => n::r | .on _ _ r,false => r
theorem divide (f : Focus) (b : Bool) : f.items=f.prefix_ b ++ f.suffix b := by
  cases f <;> cases b <;> simp [prefix_,suffix,items]
def add (f : Focus) (before : Bool) (n : Node) : Focus := match f,before with
  | .off xs,true => .off (xs++[n]) | .off xs,false => .off (n::xs)
  | .on l m k,true => .on (n::l) m k | .on l m k,false => .on l m (n::k)
theorem content (f : Focus) (b : Bool) (n) : (f.add b n).items=f.prefix_ b ++ n::f.suffix b := by
  cases f <;> cases b <;> simp [add,prefix_,suffix,items]
@[simp] theorem retained (f : Focus) (b : Bool) (n) : (f.add b n).handle=f.handle := by
  cases f <;> cases b <;> rfl
end Focus
namespace Placement
structure Add extends Owned where
  incoming : Value
structure Site extends Add where
  before_ : UInt64
  focus : Focus
  agrees : focus.items=items
def location (a : Add) (b : Bool) : Site := ⟨a,if b then 1 else 0,.off a.items,rfl⟩
namespace Site
variable (x : Site)
def before := reverse x.before_
def left := x.focus.prefix_ x.before
def right := x.focus.suffix x.before
theorem shape : x.items=x.left++x.right := x.agrees.symm.trans (Focus.divide ..)
def ready := x.toOwned.prepared
def ok := x.toOwned.available
def node := x.ready.node x.incoming
def after := if h : x.ok then x.ready.insert x.left x.right x.incoming x.shape (Owned.access _ h) else x.ready
def current := if x.ok then x.focus.add x.before x.node else x.focus
theorem allowed (h : x.ok) :
    x.after.items=x.left++x.node::x.right ∧ x.after.free=x.free.tail := by
  rw [after,dif_pos h]; exact ⟨rfl,rfl⟩
theorem denied (h : ¬x.ok) : x.after=x.ready := by rw [after,dif_neg h]
theorem assisted : x.current.items=x.after.items := by
  unfold current; split
  · rename_i h; rw [Focus.content,(allowed x h).1]; rfl
  · rename_i h; rw [denied x h]; exact x.agrees
@[simp] theorem same : x.current.handle=x.focus.handle := by unfold current; split <;> simp
@[simp] theorem memory : x.after.mem=x.ready.mem := by unfold after; split <;> rfl
def context := {x.toState.bind with node:=x.focus.handle,arg:=x.before_,incoming:=x.incoming}
def value (x : Site) (v : Owned) (cursor_ : Bool) := if cursor_ then point v.arena x.focus.handle else v.arena.pack
def frame (x : Site) (holder : Owned) (cursor_ ok_ : Bool) :=
  let item := if ok_ then none else some x.incoming
  let src := some (x.value holder cursor_)
  if cursor_ then #[src,item,word x.before_] else #[src,item]
def spec (x : Site) (cursor_ : Bool) : Adapter.Call :=
  ⟨x.frame x.toOwned cursor_ false,x.mem,x.policy,0,x.ok,x.frame x.after cursor_ x.ok,x.after.mem⟩
end Site

inductive Mode where | push (back : Bool) | cursor
def Request : Mode → Type | .push _ => Add | .cursor => Site
def site : (m : Mode) → Request m → Site | .push b,x => location x b | .cursor,x => x
def cursor_ : Mode → Bool | .push _ => false | .cursor => true
def spec (m : Mode) (r : Request m) := (site m r).spec (cursor_ m)
def input (m : Mode) (r : Request m) := (site m r).context.input
end Placement
end Linked

end Vive.Core.Reference.Library.Collection
