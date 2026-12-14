-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Tags

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open Linear (Kind role registers)

private theorem emptyCells (i n : Nat) : reservations (some (Array.replicate n .vacant)) i = 0 := by
  by_cases inside : i < n <;> simp [reservations,Linear.reserved,inside]

theorem cells_erase (tagged : tags pool.id = pool.ty) (m : Memory) (p : Pool) :
    cells tags {m with arenas := m.arenas.erase pool.id} p =
      if p = pool then none else cells tags m p := by
  obtain ⟨j,t⟩ := pool
  obtain ⟨i,u⟩ := p
  change tags j = t at tagged
  by_cases eq : j = i
  · subst i
    by_cases same : t = u
    · simp [cells,tagged,same]
    · simp [cells,tagged,same,Ne.symm same]
  · simp [cells,Std.HashMap.getElem?_erase,eq,Ne.symm eq]

private theorem Ledger.changePool (h : Ledger tags m f)
    (stores : ∀ p, cells tags n p = if p = pool then target else cells tags m p)
    (same : ∀ k, k ≠ .owner pool → g k = f k) (precise : g (.owner pool) = presence target)
    (before : Quiet f pool) (after : ∀ i, reservations target i = 0) : Ledger tags n g := by
  refine ⟨(same _ (by simp)).trans h.valid,?_,?_,?_⟩
  · intro p
    rw [stores]
    by_cases eq : p = pool
    · subst p; simpa only [↓reduceIte]
    rw [if_neg eq, same _ (by simp [eq]), h.owners]
  · intro p hit
    rw [same _ (by simp)] at hit
    rw [stores]
    by_cases eq : p = pool
    · subst p; simp [before.view] at hit
    rw [if_neg eq]; exact h.views _ hit
  · intro p i
    rw [same _ (by simp),stores]
    by_cases eq : p = pool
    · subst p; simp [after,before.ticket]
    rw [if_neg eq,h.tickets]

def allocate (m : Memory) (size : Nat) : Memory :=
  {m with arenas := m.arenas.insert m.nextArena (Array.replicate size .vacant), nextArena := m.nextArena+1}

theorem Ledger.prepare (h : Ledger tags m f) (world : Valid rs tags m)
    (newOwner : Adds f g (.owner ⟨m.nextArena,ty⟩)) (size : Nat) :
    Ledger (issue tags ⟨m.nextArena,ty⟩) (allocate m size) g := by
  let pool := Pool.mk m.nextArena ty
  let tags' := issue tags pool
  have later : Extends m tags (allocate m size) tags' := .issue (Nat.le_succ _) _
  have kept := later.ledger world h
  have free : cells tags m pool = none := by
    cases val : cells tags m pool
    · rfl
    · have lt := (world _ _ (cells_iff.mp val).arena).1
      exact (Nat.lt_irrefl _ lt).elim
  have noOwner : f (.owner pool) = 0 := by simp [h.owners,free,presence]
  have label : tags' pool.id = pool.ty := by simp [tags',issue]
  apply kept.changePool (n := allocate m size) (target := some (Array.replicate size .vacant))
    (fun p => cells_insert label m _ p) (fun _ away => newOwner.other away) _ (h.backed _ noOwner) (fun i => emptyCells i size)
  rw [newOwner.more,noOwner]
  rfl

theorem Ledger.finish (h : Ledger tags m f) (open_ : cells tags m pool = some xs)
    (last : Quiet f pool) (retire : Adds g f (.owner pool)) :
    Ledger tags {m with arenas := m.arenas.erase pool.id} g := by
  apply h.changePool (cells_erase (cells_iff.mp open_).tag m) (fun _ away => (retire.other away).symm)
    _ last (fun _ => rfl)
  have eq := retire.more
  rw [h.owners,open_] at eq
  change 1 = _ at eq
  change _ = 0
  omega

theorem putPool {id : Nat} {s : Slots} (slot : Kind d i .pool) (room : i < s.size) (empty : s[i]! = none) :
    Adds (count d s) (count d (s.set! i (some (.opaque "destinations" id)))) (.owner ⟨id,itemType d i⟩) := by
  apply issueCredit slot.1 (Detached.ofRole (by simp [slot.2])) empty
  simp only [credit,slot.2,Slots.set_here room,classify,↓reduceIte]

theorem dropPool {id : Nat} (slot : Kind d i .pool) (held : liveAt s i = .ok (.opaque "destinations" id)) :
    Adds (count d (s.set! i none)) (count d s) (.owner ⟨id,itemType d i⟩) :=
  clearCredit slot.1 (Detached.ofRole (by simp [slot.2])) (owner_credit slot held)

/-- Only loans of the pool's element type could interfere with its transfer. -/
def NoBorrows (d : Proc) (s : Slots) (ty : Ty) :=
  ∀ i ∈ registers d, itemType d i = ty → role d i ≠ some .pool → s[i]! = none

private theorem borrow_type {k : Credit} (known : credit d s i = some k) (loan : k.borrow = some pool) :
    itemType d i = pool.ty ∧ role d i ≠ some .pool := by
  unfold credit classify at known
  split at known <;> try contradiction
  all_goals try split at known
  all_goals cases Option.some.inj known <;> cases loan <;> simp_all

theorem NoBorrows.quiet (spare : NoBorrows d s pool.ty) : Quiet (count d s) pool := by
  have zero (k : Credit) (loan : k.borrow = some pool) : count d s k = 0 := by
    apply weight.zero
    intro i hit
    unfold cost unit
    split <;> rename_i at_
    · obtain ⟨type_,role_⟩ := borrow_type at_ loan
      simp [credit,spare i hit type_ role_] at at_
    · rfl
  exact ⟨zero _ rfl,fun _ => zero _ rfl⟩

end Vive.Core.Reference.Ownership.Arena.Scoped
