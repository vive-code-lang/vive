-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow.Levels.Ordered

/-! A given strict ranking makes every lookup succeed and every
    prerequisite lower than the whole chain of suspended parents.
    The depth-first solver therefore succeeds whenever a ranking exists. -/
namespace Vive.ControlFlow.Levels

variable {α : Type} {deps : Nat → List α} {find : α → Option Nat}

theorem Active.request (todo : Active deps find s (c :: cs)) (m : name ∈ c.pending) : name ∈ deps c.pc := by
  cases todo with | cons _ _ r _ _ => exact r.pending m

theorem Active.inside (todo : Active deps find s cs) (m : i ∈ PCs cs) : i < s.size :=
  (Array.getElem?_eq_some_iff.mp (todo.marked m)).1

theorem Active.strict (todo : Active deps find s cs) (ok : Ranks deps find s.size r)
    (wait_ : Waiting find j cs) (m : i ∈ PCs cs) : r j < r i := by
  induction todo generalizing j with
  | nil => contradiction
  | cons active fresh prev edge more ih =>
    obtain ⟨name,rest,h,found⟩ := wait_ _ _ rfl
    obtain ⟨u,_,eq,lt⟩ := ok _ (Array.getElem?_eq_some_iff.mp active).1 name (prev.pending (h ▸ List.mem_cons_self))
    cases Option.some.inj (eq.symm.trans found)
    rcases List.mem_cons.mp m with rfl | m
    · exact lt
    exact Nat.lt_trans lt (ih edge m)

def Live (s : Table) (cs : List (Cursor α)) := ∀ i, s[i]? = some 1 → i ∈ PCs cs

def Normal (s : Table) := ∀ i : Nat, s[i]? ≠ some 1

theorem Normal.starts (ok : Normal s) : Live s ([] : List (Cursor α)) :=
  fun i mark => (ok i mark).elim

theorem Live.pushed (live : Live s cs) (c : Cursor α) (hi : c.pc < s.size) : Live (s.set c.pc 1 hi) (c::cs) := by
  intro i h
  rw [Array.getElem?_set] at h
  split at h
  · subst i; exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (live _ h)

theorem Live.popped (live : Live s (c::cs)) : Live (s.setIfInBounds c.pc (c.height+2)) (resume cs c.height) := by
  intro i h
  rw [resume_pcs,Array.getElem?_setIfInBounds] at *
  by_cases eq : c.pc = i
  · subst i; simp at h
  have member := live i (by simpa [eq] using h)
  exact (List.mem_cons.mp member).resolve_left (Ne.symm eq)

theorem waiting {c : Cursor α} (here : c.pending = name::xs) (found : find name = some j) :
    Waiting find j (c::rest) := by
  intro parent _ h
  cases (List.cons.inj h).1
  exact ⟨_,_,here,found⟩

theorem can_walk (ranked : Ranks deps find s.size r) (well : Sound deps find s)
    (active : Active deps find s stack) (live : Live s stack) :
    ∃ t, walk deps find stack s = some t ∧ Normal t := by
  fun_induction walk deps find stack s
  case case1 => exact ⟨_,by rw [walk],fun i bad => by have := live _ bad; contradiction⟩
  case case2 s c rest empty ih =>
    obtain ⟨_,sound,_,next⟩ := close active well empty
    rw [publish_eq empty]
    exact ih (by simpa using ranked) sound next live.popped
  case case3 s c rest n ns pending miss =>
    obtain ⟨_,_,hit,_⟩ := ranked c.pc (active.inside List.mem_cons_self) n (active.request (pending ▸ List.mem_cons_self))
    rw [miss] at hit
    contradiction
  case case4 s c rest n ns pending j found miss =>
    obtain ⟨u,h,hit,_⟩ := ranked c.pc (active.inside List.mem_cons_self) n (active.request (pending ▸ List.mem_cons_self))
    cases Option.some.inj (hit.symm.trans found)
    rw [Array.getElem?_eq_getElem h] at miss
    contradiction
  case case5 pending j found mark =>
    have := active.strict ranked (waiting pending found) (live _ mark)
    omega
  case case6 s c rest n ns pending j found mark ih =>
    rw [descend pending found mark]
    obtain ⟨_,sound,todo⟩ := open_ active well mark (waiting pending found)
    exact ih (by simpa using ranked) sound todo (live.pushed ⟨j,deps j,0⟩ (Array.getElem?_eq_some_iff.mp mark).1)
  case case7 s c rest n ns pending j found h mark ih =>
    rw [reuse pending found mark]
    exact ih ranked well (active.resume (waiting pending found) mark) live

theorem can_visit (ranked : Ranks deps find s.size r) (well : Sound deps find s) (normal : Normal s) (hi : i < s.size) :
    ∃ t, visit deps find i s = some t ∧ Normal t := by
  unfold visit
  split
  · rename_i h; rw [Array.getElem?_eq_getElem hi] at h; contradiction
  · rename_i h; exact (normal i h).elim
  · rename_i h
    obtain ⟨_,sound,next⟩ := open_ (cs := []) .nil well h (by simp [Waiting])
    exact can_walk (by simpa using ranked) sound next (normal.starts.pushed ⟨i,deps i,0⟩ hi)
  · exact ⟨_,rfl,normal⟩

theorem can_scan (ranked : Ranks deps find s.size r) (well : Sound deps find s) (normal : Normal s)
    (hi : a+n ≤ s.size) : ∃ t, scan deps find s a n = some t := by
  induction n generalizing a s with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    obtain ⟨u,hit,valid⟩ := can_visit (i := a) ranked well normal (by omega)
    obtain ⟨⟨size,sound,_⟩,_⟩ := from_visit hit well
    obtain ⟨t,run⟩ := ih (a := a+1) (by simpa [size] using ranked) sound valid (by omega)
    exact ⟨_,Option.bind_eq_some.mpr ⟨_,hit,run⟩⟩

theorem succeeds (ok : Ranks deps find n r) : ∃ out, solve deps find n = some out := by
  have normal : Normal (Array.replicate n 0) := by
    intro i
    simp [Array.getElem?_replicate]
  obtain ⟨t,ran⟩ := can_scan (n := n) (a := 0) (by simpa using ok) (initial deps find n) normal (by simp)
  exact ⟨_,Option.bind_eq_some.mpr ⟨_,ran,rfl⟩⟩

/-- The fast path recognizes orders in which every named prerequisite
    exists and precedes its users. On success the reported levels are least. -/
theorem success_iff : (∃ out, solve deps find n = some out) ↔ ∃ r, Ranks deps find n r :=
  ⟨fun ⟨_,run⟩ => ⟨_,ranks run⟩,fun ⟨_,r⟩ => succeeds r⟩

end Vive.ControlFlow.Levels
