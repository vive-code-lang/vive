-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Effects.Progress

/-! Binary paths name processes. At every instruction, only a waiting
    parent can own child paths. A completed child owns no active subtree. -/
namespace Vive.Core.Effects.Progress

abbrev Unique (xs : Actors C) := xs.Pairwise (fun a b => a.1 ≠ b.1)

structure WellNamed (xs : Actors C) : Prop where
  unique : Unique xs
  parent : ∀ a d c, (a ++ [d],c) ∈ xs → ∃ pc, (a,.join pc) ∈ xs

variable {C : Type} {xs : Actors C} {w : World C}

theorem Unique.lookup (h : Unique xs) (mem : (a,c) ∈ xs) : xs.lookup a = some c := by
  induction h with
  | nil => contradiction
  | @cons first rest apart _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · simp
    · have ne : (a == first.1) = false := by simpa using Ne.symm (apart _ later)
      cases first
      simpa [List.lookup,ne] using ih later

private theorem unchanged (ne : a ≠ who) (mem : (a,c) ∈ xs) :
    (a,c) ∈ setActor who next xs := by
  induction xs with
  | nil => contradiction
  | cons x tail ih =>
    obtain ⟨k,v⟩ := x
    by_cases same : who = k
    · subst k
      simpa [setActor,ne] using mem
    · simp only [setActor,beq_iff_eq,same,↓reduceIte,List.mem_cons] at *
      exact mem.imp_right ih

private theorem present (pick : xs.lookup who = some old) :
    (who,next) ∈ setActor who next xs := by
  induction xs with
  | nil => contradiction
  | cons x tail ih =>
    obtain ⟨k,v⟩ := x
    by_cases same : who = k
    · subst k; simp [setActor]
    · have ne : (who == k) = false := by simp [same]
      simp only [List.lookup,ne] at pick
      simp only [setActor,ne,Bool.false_eq_true,↓reduceIte,List.mem_cons]
      exact .inr (ih pick)

private theorem existed (mem : (a,c) ∈ setActor who next xs) : ∃ d, (a,d) ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x tail ih =>
    cases x
    simp only [setActor] at mem
    split at mem <;> rcases List.mem_cons.mp mem with here | later
    · cases here; exact ⟨_,List.mem_cons_self⟩
    · exact ⟨_,List.mem_cons_of_mem _ later⟩
    · cases here; exact ⟨_,List.mem_cons_self⟩
    · obtain ⟨_,h⟩ := ih later
      exact ⟨_,List.mem_cons_of_mem _ h⟩

private theorem Unique.edit (h : Unique xs) (who : Actor) (next : Cursor C) :
    Unique (setActor who next xs) := by
  induction h with
  | nil => exact .nil
  | @cons first _ apart rest ih =>
    cases first
    simp only [setActor]
    split
    · exact .cons apart rest
    · refine .cons ?_ ih
      rintro ⟨id,c⟩ mem
      obtain ⟨v,had⟩ := existed mem
      exact apart (id,v) had

private theorem WellNamed.noChild (h : WellNamed xs) (active : xs.lookup who = some (.run pc)) :
    ∀ child c, (who ++ [child],c) ∉ xs := by
  intro child c mem
  obtain ⟨_,parent⟩ := h.parent _ _ _ mem
  rw [h.unique.lookup parent] at active
  cases active

theorem WellNamed.edit (h : WellNamed xs) (active : xs.lookup who = some (.run pc)) (next : Cursor C) :
    WellNamed (setActor who next xs) := by
  refine ⟨h.unique.edit ..,?_⟩
  intro key bit c member
  obtain ⟨_,mem⟩ := existed member
  obtain ⟨b,here⟩ := h.parent key bit _ mem
  have ne : key ≠ who := by
    intro equal
    subst who
    exact h.noChild active _ _ mem
  exact ⟨b, unchanged ne here⟩


private theorem WellNamed.attach (h : WellNamed xs) (gate : (who,.join pc) ∈ xs)
    (fresh : ∀ c, (who ++ [side],c) ∉ xs) (next : C) :
    WellNamed ((who ++ [side],.run next) :: xs) := by
  constructor
  · refine .cons ?_ h.unique
    rintro ⟨k,c⟩ mem eq
    change who ++ [side] = k at eq
    subst k
    exact fresh c mem
  · intro a d c mem
    rcases List.mem_cons.mp mem with here | before
    · have eq := congrArg (fun p => p.1.dropLast) here
      simp at eq
      cases eq
      exact ⟨pc,List.mem_cons_of_mem _ gate⟩
    · obtain ⟨b,hb⟩ := h.parent a d c before
      exact ⟨b,List.mem_cons_of_mem _ hb⟩

theorem WellNamed.fork (h : WellNamed w.actors) (active : w.actors.lookup who = some (.run pc)) :
    WellNamed (spawn w who pc l r).actors := by
  let base := setActor who (.join pc) w.actors
  have gate : (who,.join pc) ∈ base := present active
  have fresh (bit) : ∀ c, (who ++ [bit],c) ∉ base := by
    intro c mem
    obtain ⟨old,in_⟩ := existed mem
    exact h.noChild active bit old in_
  have rhs := (h.edit active (.join pc)).attach gate (fresh false) r
  refine rhs.attach (List.mem_cons_of_mem _ gate) ?_ l
  intro v mem
  rcases List.mem_cons.mp mem with eq | old
  · simpa using congrArg Prod.fst eq
  · exact fresh true _ old

theorem WellNamed.rejoin (h : WellNamed w.actors)
    (left : w.actors.lookup (who ++ [true]) = some (.done okL l))
    (right : w.actors.lookup (who ++ [false]) = some (.done okR r)) :
    WellNamed (resume w who k).actors := by
  let keep := fun (p : Actor × Cursor C) => p.1 != who ++ [true] && p.1 != who ++ [false]
  have unique : Unique (w.actors.filter keep) := h.unique.filter _
  refine ⟨unique.edit ..,?_⟩
  intro key bit c member
  obtain ⟨old,mem,kept⟩ : ∃ old, (key ++ [bit],old) ∈ w.actors ∧ keep (key ++ [bit],old) := by
    obtain ⟨old,mem⟩ := existed member
    exact ⟨old,List.mem_filter.mp mem⟩
  obtain ⟨b,parent⟩ := h.parent key bit old mem
  have distinct : key ≠ who := by
    intro e; subst key; cases bit <;> simp [keep] at kept
  have retain : keep (key,.join b) := by
    have eq := h.unique.lookup parent
    simp only [keep,Bool.and_eq_true,bne_iff_ne]
    constructor
    · intro e; rw [e,left] at eq; cases eq
    · intro e; rw [e,right] at eq; cases eq
  exact ⟨b,unchanged distinct (List.mem_filter.mpr ⟨parent,retain⟩)⟩

section
variable {B : Type} {R : Cursor C → Cursor B → Prop}

/-- Two views of the same actors. Each slot carries its own relation. -/
inductive Related (R : Cursor C → Cursor B → Prop) : Actors C → Actors B → Prop
  | nil : Related R [] []
  | cons : R c d → Related R cs ds → Related R ((a,c)::cs) ((a,d)::ds)

theorem Related.flip (h : Related R xs ys) : Related (fun b a => R a b) ys xs := by
  induction h with
  | nil => exact .nil
  | cons head _ ih => exact .cons head ih

theorem Related.set (h : Related R xs ys) (edited : R c d) (who : Actor) :
    Related R (setActor who c xs) (setActor who d ys) := by
  induction h with
  | nil => exact .nil
  | cons head tail ih =>
    simp only [setActor]
    split
    · exact .cons edited tail
    · exact .cons head ih

theorem Related.filter (h : Related R xs ys) (keep : Actor → Bool) :
    Related R (xs.filter fun t => keep t.1) (ys.filter fun t => keep t.1) := by
  induction h with
  | nil => exact .nil
  | cons head _ ih =>
    simp only [List.filter_cons]
    split
    · exact .cons head ih
    · exact ih

theorem Related.at (h : Related R xs ys) (picked : ys.lookup who = some d) :
    ∃ c, xs.lookup who = some c ∧ (who,c) ∈ xs ∧ R c d ∧
      setActor who c xs = xs := by
  induction h with
  | nil => contradiction
  | @cons c d' cs ds a head _ ih =>
    by_cases e : who = a
    · subst who
      simp at picked
      cases picked
      exact ⟨c,by simp,by simp,head,by simp [setActor]⟩
    · have neq : (who == a) = false := by simp [e]
      have p : ds.lookup who = some d := by simpa [List.lookup,neq] using picked
      obtain ⟨q,hit,mem,rel,keep⟩ := ih p
      exact ⟨q,by simpa [List.lookup,neq] using hit,by simp [mem],rel,by simp [setActor,e,keep]⟩

end
end Vive.Core.Effects.Progress
