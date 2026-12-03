-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Visit
import Vive.Core.Reference.Library.Collection.Linked.Walk
import Vive.Core.Reference.Library.Collection.Linked.Replacements

/-! A mutable walk carries a complete logical list and its distinct
    unvisited segment. Returning a replacement restores the list
    invariant and leaves every future item at its original location. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
theorem uniqueTail (xs : List Node) (h : (xs.map Node.id).Nodup) (b : Bool) :
    ((rest b xs).map Node.id).Nodup := by
  have p := ((peel xs b).map Node.id).nodup_iff.mpr h
  cases e : pick b xs <;> simp [e] at p <;> first | exact p | exact p.2
theorem apart (xs : List Node) (h : (xs.map Node.id).Nodup) (picked : pick b xs=some n) :
    n.id ∉ (rest b xs).map Node.id := by
  have p := ((peel xs b).map Node.id).nodup_iff.mpr h
  rw [picked] at p
  exact (List.nodup_cons.mp p).1
theorem Window.resident {w : Window} (h : w.item b=some n) : Resident w.arena n := by
  obtain ⟨p,_⟩ := moves w.valid b
  change observations _ _ _ (w.item b) at p
  rw [h] at p
  exact p.2.2.2.1

structure Mutable extends Window where
  all : List Node
  represented : arena.Represents all
  unique : (items.map Node.id).Nodup
namespace Mutable
def begin (x : Full) := Mutable.mk (start x) x.items x.represents x.represents.distinct
def advance (m : Mutable) (b : Bool) : Mutable :=
  ⟨m.toWindow.next b,m.all,m.represented,uniqueTail m.items m.unique b⟩
def revise (m : Mutable) (h : Resident m.arena n) (away : n.id ∉ m.items.map Node.id) (v : Value) : Mutable :=
  {m with
    arena:=m.arena.fill n v
    valid:=unvisited h away m.valid v
    all:=patched m.all n.id v
    represented:=preserved h m.represented v}
def update (m : Mutable) (b : Bool) (n : Node) (h : m.item b=some n) (v : Value) :=
  (m.advance b).revise (Window.resident (w:=m.toWindow) h) (apart _ m.unique h) v
def step (m : Mutable) (b : Bool) (f : Replacement) :=
  match h : m.item b with
  | none => m.advance b
  | some x => m.update b x h (f x)
def walk (m : Mutable) (f : Replacement) : List Bool → Mutable
  | [] => m | b::bs => walk (m.step b f) f bs
def packet (m : Mutable) (b : Bool) (n : Node) (h : m.item b=some n) (v : Value) : Visit.Settling :=
  ⟨⟨m.toState,n,Window.resident h,v⟩,(m.advance b).token⟩
variable (m : Mutable) (f : Replacement)
@[simp] theorem suffix (m : Mutable) (b : Bool) (f : Replacement) : (m.step b f).items=rest b m.items := by
  unfold step; split <;> rfl
@[simp] theorem future (dirs : List Bool) : (m.walk f dirs).items=pending m.items dirs := by
  induction dirs generalizing m with
  | nil => rfl
  | cons b bs ih => rw [walk,ih,suffix]; rfl
theorem source (dirs : List Bool) : (m.walk f dirs).mem=m.mem ∧ (m.walk f dirs).policy=m.policy := by
  induction dirs generalizing m with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨h,j⟩ := ih (m.step b f)
    rw [walk,h,j]; unfold step; split <;> exact ⟨rfl,rfl⟩
theorem changes (dirs : List Bool) : (m.walk f dirs).all=modifiedItems f (taken m.items dirs) m.all := by
  induction dirs generalizing m with
  | nil => simp [walk,taken,visits]
  | cons b bs ih =>
    rw [walk,ih,suffix]
    unfold step; split <;> rename_i h
    · unfold Window.item at h; simp [h,taken,visits,advance]
    · rename_i x
      unfold Window.item at h
      simp only [update,revise,advance,taken,visits,h,List.filterMap_cons,id_eq]
      exact replacements_cons ..
def finish (x : Full) (f : Replacement) (dirs : List Bool) := (begin x).walk f dirs
theorem complete (x : Full) (f : Replacement) (dirs : List Bool) (enough : x.items.length≤dirs.length) :
    (finish x f dirs).arena.Represents (x.items.map (replaceOne f)) := by
  have h := (finish x f dirs).represented
  unfold finish at h
  rw [changes] at h
  change (finish x f dirs).arena.Represents (modifiedItems f (taken x.items dirs) x.items) at h
  rw [mapped f (exhausted enough) x.represents.distinct] at h
  exact h
end Mutable
end Linked

end Vive.Core.Reference.Library.Collection
