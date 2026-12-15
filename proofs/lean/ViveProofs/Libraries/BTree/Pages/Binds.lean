-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.EraseStore
import ViveProofs.Libraries.BTree.Pages.Parent

namespace ViveProofs.Libraries.BTree.Pages

/-- The page traversal names exactly the sparse addresses at
    these consecutive logical ranks. -/
structure Binds (v : Store) (lo : Nat) (xs : List Nat) : Prop where
  bound : lo+xs.length ≤ v.n
  at_ : ∀ i, i < xs.length → xs[i]? = some (v.slot (lo+i))

namespace Binds

variable {v : Store} {r : Row}

theorem left (g : Binds v lo (xs++ys)) : Binds v lo xs := by
  have := g.bound
  rw [List.length_append] at this
  refine ⟨by omega,fun i low => ?_⟩
  rw [←List.getElem?_append_left (l₂:=ys) low]
  exact g.at_ i (by simp only [List.length_append];omega)

theorem right (g : Binds v lo (xs++ys)) : Binds v (lo+xs.length) ys := by
  have := g.bound
  rw [List.length_append] at this
  refine ⟨by omega,fun i low => ?_⟩
  have hit := g.at_ (xs.length+i) (by simp only [List.length_append];omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at hit
  rw [Nat.add_assoc];exact hit

theorem append (l : Binds v lo xs) (r : Binds v (lo+xs.length) ys) : Binds v lo (xs++ys) := by
  have hi := r.bound
  refine ⟨by rw [List.length_append];omega,fun i low => ?_⟩
  by_cases before : i<xs.length
  · rw [List.getElem?_append_left before];exact l.at_ _ before
  rw [List.getElem?_append_right (by omega)]
  have h := r.at_ (i-xs.length) (by rw [List.length_append] at low;omega)
  simpa only [show lo+xs.length+(i-xs.length)=lo+i by omega] using h

theorem cons (r : Binds v (lo+1) xs) : Binds v lo (v.slot lo::xs) := by
  have hi := r.bound
  refine ⟨by rw [List.length_cons];omega,fun i low => ?_⟩
  cases i with
  | zero => rfl
  | succ j =>
    have h := r.at_ j (by simpa using low)
    rw [List.getElem?_cons_succ]
    simpa only [show lo+1+j=lo+(j+1) by omega] using h

theorem front (g : Binds v lo (k::xs)) : k=v.slot lo := Option.some.inj (g.at_ 0 (by simp))

theorem tail (g : Binds v lo (k::xs)) : Binds v (lo+1) xs :=
  right (xs:=[k]) g

theorem child (g : Binds v lo r.slots) (low : i ≤ r.count) :
    Binds v (lo+r.start i) (r.child i).slots := by
  obtain ⟨c,eq,pos⟩ := Window.select r low
  let t := r.child i
  have shape : r=c.wrap (.one t) := eq
  have index : r.start i=c.left.prev.length := by rw [shape,←pos];exact (Prepare.single c t).2.1
  rw [shape,Window.slots] at g
  rw [index]
  exact g.left.right

theorem key (g : Binds v lo r.slots) (low : i < r.count) : r.key i=v.slot (lo+r.stop i) := by
  induction r generalizing lo i with
  | one _ => simp [Row.count] at low
  | more x k r ih =>
    change Binds v lo (x.slots++k::r.slots) at g
    cases i with
    | zero => simpa [Row.key,Row.stop,Row.child] using g.right.front
    | succ j =>
      have h := ih g.right.tail (show j<r.count by simpa [Row.count] using low)
      simpa [Row.key,Row.stop,Row.start,Row.child,Nat.add_assoc] using h

theorem remove (g : Binds v 0 xs) (done : Removed xs ys i slot) (live : i < v.n) :
    slot = v.slot i ∧ Binds (v.erase i live) 0 ys := by
  obtain ⟨l,r,rfl,rfl,rfl⟩ := done
  have n := g.bound
  simp only [List.length_append,List.length_cons] at n
  refine ⟨by simpa using g.right.front,by change 0+(l++r).length ≤ v.n-1;rw [List.length_append];omega,?_⟩
  intro j hi
  rw [Nat.zero_add]
  change (l++r)[j]?=some (v.slot (Store.skip l.length j))
  by_cases front : j<l.length
  · rw [List.getElem?_append_left front,Store.skip,if_pos front]
    simpa using g.left.at_ j front
  rw [List.getElem?_append_right (by omega),Store.skip,if_neg front]
  have hit := g.right.tail.at_ (j-l.length) (by rw [List.length_append] at hi;omega)
  simpa only [show 0+l.length+1+(j-l.length)=j+1 by omega] using hit

end Binds

end ViveProofs.Libraries.BTree.Pages
