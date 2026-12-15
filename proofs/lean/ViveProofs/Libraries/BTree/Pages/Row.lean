-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Move

namespace ViveProofs.Libraries.BTree.Pages

/-- In-order handles and the addresses of all reachable node pages.
    A missing child in a leaf has no handles or pages. -/
structure Part where
  addr : Nat
  slots : List Nat
  pages : List Nat

def Part.gap : Part := ⟨0,[],[]⟩

/-- Adjacent children separated by entry handles. A slice with
    no separator still has one child. -/
inductive Row where
  | one (x : Part)
  | more (x : Part) (slot : Nat) (rest : Row)

namespace Row

def count : Row → Nat
  | .one _ => 0
  | .more _ _ r => r.count+1

def key : Row → Nat → Nat
  | .one _,_ => 0
  | .more _ k _,0 => k
  | .more _ _ r,j+1 => r.key j

def child : Row → Nat → Part
  | .one x,_ => x
  | .more x _ _,0 => x
  | .more _ _ r,j+1 => r.child j

def slots : Row → List Nat
  | .one x => x.slots
  | .more x k r => x.slots ++ k::r.slots

def pages : Row → List Nat
  | .one x => x.pages
  | .more x _ r => x.pages ++ r.pages

def part (r : Row) (a : Nat) : Part := ⟨a,r.slots,a::r.pages⟩

def join : Row → Nat → Row → Row
  | .one x,k,s => .more x k s
  | .more x h r,k,s => .more x h (r.join k s)

@[simp] theorem count_join (r : Row) : (r.join k s).count = r.count+1+s.count := by
  induction r <;> simp_all [count,join] <;> omega

@[simp] theorem slots_join (r : Row) : (r.join k s).slots = r.slots ++ k::s.slots := by
  induction r <;> simp_all [slots,join,List.append_assoc]

@[simp] theorem pages_join (r : Row) : (r.join k s).pages = r.pages ++ s.pages := by
  induction r <;> simp_all [pages,join,List.append_assoc]

theorem assoc (r : Row) : (r.join k s).join l t = r.join k (s.join l t) := by
  induction r <;> simp_all [join]

theorem cut (r : Row) (room : i < r.count) : ∃ (a : Row) (k : Nat) (b : Row), r=a.join k b ∧ a.count=i := by
  induction r generalizing i with
  | one _ => simp [count] at room
  | more x h r ih =>
    cases i with
    | zero => exact ⟨one x,h,r,rfl,rfl⟩
    | succ i =>
      obtain ⟨a,k,b,rfl,eq⟩ := ih (i:=i) (by simpa [count] using room)
      exact ⟨more x h a,k,b,rfl,congrArg Nat.succ eq⟩

theorem key_left (r : Row) (low : i < r.count) : (r.join k s).key i = r.key i := by
  induction r generalizing i with
  | one _ => simp [count] at low
  | more _ _ r ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (by simpa [count] using low)

@[simp] theorem sep (r : Row) : (r.join k s).key r.count = k := by
  induction r <;> simp_all [count,key,join]

theorem child_left (r : Row) (low : i ≤ r.count) : (r.join k s).child i = r.child i := by
  induction r generalizing i with
  | one _ => have z : i=0 := by simpa [count] using low
             subst i; rfl
  | more _ _ r ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (by simpa [count] using low)

theorem key_right (r : Row) : (r.join k s).key (r.count+1+i) = s.key i := by
  induction r with
  | one x => rw [count,show 0+1+i=i+1 by omega];rfl
  | more x y r ih =>
    rw [count,show r.count+1+1+i=(r.count+1+i)+1 by omega]
    exact ih

theorem child_right (r : Row) : (r.join k s).child (r.count+1+i) = s.child i := by
  induction r with
  | one x => rw [count,show 0+1+i=i+1 by omega];rfl
  | more x y r ih =>
    rw [count,show r.count+1+1+i=(r.count+1+i)+1 by omega]
    exact ih

theorem only (r : Row) (zero : r.count=0) : r=one (r.child 0) := by
  cases r with
  | one _ => rfl
  | more _ _ _ => simp [count] at zero

theorem member (r : Row) (i : Nat) (h : a ∈ (r.child i).pages) : a ∈ r.pages := by
  induction r generalizing i with
  | one _ => exact h
  | more _ _ _ ih =>
    cases i with
    | zero => exact List.mem_append_left _ h
    | succ j => exact List.mem_append_right _ (ih j h)

end Row

end ViveProofs.Libraries.BTree.Pages
