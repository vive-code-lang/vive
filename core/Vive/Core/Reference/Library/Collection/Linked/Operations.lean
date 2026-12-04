-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Placement
import Vive.Core.Reference.Library.Collection.Linked.Survivors

/-! List endpoints behave as sequence ends. A successful pop
    supplies an available slot immediately, even for a list
    that had reached its full capacity. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
def attachEnd (xs : List α) (back : Bool) (v : α) := if back then xs++[v] else v::xs
namespace Owned
def pop (r : Owned) (b : Bool) : Owned :=
  let first := r.full.pop b
  ⟨first.toState,first.items,retire (pick b r.items) r.free,r.full.freed b r.managed⟩
def add (r : Owned) (v : Value) := Placement.Add.mk r v
def push (r : Owned) (b : Bool) (v : Value) := (Placement.location (r.add v) b).after
def contents (x : Owned) := x.items.map Node.item
def length (x : Owned) := x.items.length
variable (x : Owned)
@[simp] theorem pop_items (b) : (x.pop b).items=rest b x.items := x.full.pop_items _
@[simp] theorem pop_arena (b) : (x.pop b).arena=(pick b x.items).elim x.arena x.arena.release := x.full.pop_arena _
@[simp] theorem pop_meta (b) : (x.pop b).mem=x.mem := rfl
@[simp] theorem pop_cap (b) : (x.pop b).arena.cap=x.arena.cap := by rw [pop_arena]; cases pick b x.items <;> simp
@[simp] theorem pop_high (b) : (x.pop b).arena.top=x.arena.top := by rw [pop_arena]; cases pick b x.items <;> simp
@[simp] theorem pop_count (b) : (x.pop b).length=x.length-1 := by simp [length]
theorem pop_free (h : pick b x.items=some n) : (x.pop b).free=n.id::x.free := by simp [pop,retire,h]
theorem allocate (h : x.available) (b) (v) :
    x.push b v = x.prepared.insert (if b then x.items else []) (if b then [] else x.items) v
      (by cases b <;> simp [prepared,grow]) (access x h) := by
  unfold push Placement.Site.after
  rw [dif_pos (show (Placement.location (x.add v) b).ok from h)]
  cases b <;> rfl
theorem hold (h : ¬x.available) (b) (v) : x.push b v=x.prepared :=
  (Placement.location (x.add v) b).denied h
@[simp] theorem push_mem (b) (v) : (x.push b v).mem=x.prepared.mem := Placement.Site.memory _
theorem stock (h : x.length<x.arena.cap) : x.enough := by
  by_cases g : x.free=[]
  · have cap := x.managed.count; right; rw [cap,g]; exact h
  · exact Or.inl g
theorem capacity_le : x.length ≤ x.arena.cap := by
  have total := x.managed.count
  have fit := x.managed.within
  unfold length; omega
theorem growth (h : x.available) (b) (v) :
    (x.push b v).items=attachEnd x.items b (x.prepared.node v) := by rw [x.allocate h]; cases b <;> rfl
theorem inserted (h : x.available) (b) (v) :
    (x.push b v).contents=attachEnd x.contents b v := by unfold contents; rw [growth _ h]; cases b <;> simp [attachEnd,node]
theorem count (h : x.available) (b) (v) : (x.push b v).length=x.length+1 := by
  unfold length; rw [growth _ h]; cases b <;> simp [attachEnd]
theorem fits_ (h : x.enough) (b) (v) : (x.push b v).arena.cap=x.arena.cap ∧ (x.push b v).mem=x.mem := by
  obtain ⟨s,ok⟩ := x.supplies h
  have size : (x.push b v).arena.cap=x.prepared.arena.cap := by
    rw [x.allocate ok]; exact Arena.capacity ..
  exact ⟨size.trans (by rw [s]),by rw [push_mem,s]⟩
theorem reuse (picked : pick b x.items=some n) (side) (v) :
    let rest_ := x.pop b
    let out := rest_.push side v
    rest_.available ∧ out.items=attachEnd rest_.items side ⟨n.id,v⟩ ∧ out.free=x.free ∧
      out.arena.cap=x.arena.cap ∧ out.arena.top=x.arena.top ∧ out.mem=x.mem := by
  let old := x.pop b
  have f : old.free=n.id::x.free := pop_free x picked
  have room : old.enough := Or.inl (by rw [f]; simp)
  obtain ⟨unchanged,ok⟩ := old.supplies room
  have post := old.growth ok side v
  rw [unchanged] at post
  have node : old.node v=⟨n.id,v⟩ := by simp [Owned.node,handle,f]
  rw [node] at post
  obtain ⟨size,mem⟩ := old.fits_ room side v
  have remains : (old.push side v).free=x.free := by
    simp only [old.allocate ok,insert,unchanged,remainder,f]; rfl
  have bound : (old.push side v).arena.top=x.arena.top := by
    simp only [old.allocate ok,insert,placed,Arena.directory,unchanged,high,f]
    exact pop_high _ _
  exact ⟨ok,post,remains,size.trans (pop_cap _ _),bound,mem⟩
end Owned
end Linked

end Vive.Core.Reference.Library.Collection
