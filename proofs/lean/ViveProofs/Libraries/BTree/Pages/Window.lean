-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Frame

namespace ViveProofs.Libraries.BTree.Pages

/-- A run of children and an adjoining separator. -/
inductive Side where
  | empty
  | row (r : Row) (k : Nat)

namespace Side

def count : Side → Nat
  | empty => 0
  | row r _ => r.count+1

def before : Side → Row → Row
  | empty,x => x
  | row r k,x => r.join k x

def after : Side → Row → Row
  | empty,x => x
  | row r k,x => x.join k r

def prev : Side → List Nat
  | empty => []
  | row r k => r.slots ++ [k]

def next : Side → List Nat
  | empty => []
  | row r k => k::r.slots

def pages : Side → List Nat
  | empty => []
  | row r _ => r.pages

@[simp] theorem count_before (s : Side) : (s.before x).count = s.count+x.count := by
  cases s <;> simp [before,count]
@[simp] theorem count_after (s : Side) : (s.after x).count = x.count+s.count := by
  cases s <;> simp [after,count];omega

theorem splitBefore (r : Row) (room : i ≤ r.count) :
    ∃ (s : Side) (x : Row), r=s.before x ∧ s.count=i := by
  cases i with
  | zero => exact ⟨empty,r,rfl,rfl⟩
  | succ i =>
    obtain ⟨a,k,b,eq,idx⟩ := r.cut (i:=i) (by omega)
    exact ⟨row a k,b,eq,congrArg Nat.succ idx⟩

theorem splitAfter (r : Row) (room : i ≤ r.count) :
    ∃ (s : Side) (x : Row), r=s.after x ∧ x.count=i := by
  by_cases last : i=r.count
  · exact ⟨empty,r,rfl,last.symm⟩
  obtain ⟨a,k,b,eq,idx⟩ := r.cut (i:=i) (by omega)
  exact ⟨row b k,a,eq,idx⟩

end Side

/-- Context around any contiguous slice of a parent. -/
structure Window where
  left : Side
  right : Side

namespace Window

def wrap (c : Window) (x : Row) := c.left.before (c.right.after x)

@[simp] theorem count (c : Window) : (c.wrap x).count = c.left.count+x.count+c.right.count := by
  simp [wrap,Nat.add_assoc]

@[simp] theorem slots (c : Window) : (c.wrap x).slots = c.left.prev ++ x.slots ++ c.right.next := by
  rcases c with ⟨l,r⟩
  cases l <;> cases r <;> simp [wrap,Side.before,Side.after,Side.prev,Side.next,List.append_assoc]

@[simp] theorem pages (c : Window) : (c.wrap x).pages = c.left.pages ++ x.pages ++ c.right.pages := by
  rcases c with ⟨l,r⟩
  cases l <;> cases r <;> simp [wrap,Side.before,Side.after,Side.pages,List.append_assoc]

theorem isolate (r : Row) (room : i+n ≤ r.count) :
    ∃ (c : Window) (x : Row), r=c.wrap x ∧ c.left.count=i ∧ x.count=n := by
  obtain ⟨l,y,rfl,pre⟩ := Side.splitBefore r (i:=i) (by omega)
  rw [Side.count_before,pre] at room
  obtain ⟨s,x,rfl,size⟩ := Side.splitAfter y (i:=n) (by omega)
  exact ⟨⟨l,s⟩,x,rfl,pre,size⟩

theorem edge (r : Row) (room : i ≤ r.count) :
    ∃ (c : Window) (t : Part), r=c.wrap (.one t) ∧ c.left.count=i := by
  obtain ⟨c,x,rfl,pre,z⟩ := isolate r (n:=0) room
  exact ⟨c,x.child 0,congrArg c.wrap (x.only z),pre⟩

theorem key (r : Row) (room : i < r.count) :
    ∃ (c : Window) (t : Part) (slot : Nat) (u : Part), r=c.wrap (.more t slot (.one u)) ∧ c.left.count=i := by
  obtain ⟨c,x,rfl,pre,z⟩ := isolate r (i:=i) (n:=1) room
  cases x with
  | one _ => simp [Row.count] at z
  | more t slot rest =>
    have zero : rest.count=0 := by simpa [Row.count] using z
    exact ⟨c,t,slot,rest.child 0,congrArg (fun s => c.wrap (.more t slot s)) (rest.only zero),pre⟩

end Window

end ViveProofs.Libraries.BTree.Pages
