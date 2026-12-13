-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Export.Sharing

/-! A shared helper can be suppressed only when its first definition
    in the same scope has identical printed header and instruction words.
    Every primary declaration retains its original array position. -/

namespace ViveProofs.Surface.Emission

open Vive.Surface

open Vive.Source (Declaration)

abbrev Batch := GeneratedHelpers × Array Declaration

def Named (d : Declaration) (name : String) : Prop :=
  (∃ p, d.procedure = some p ∧ p.name = name) ∨
  (d.procedure = none ∧ ∃ op, d.header.words = ["private", "ambient", "fn", name, "=", op])

def Matches (seen : GeneratedHelpers) (scope : String) (d : Declaration) :=
  ∃ name first, Named d name ∧ seen[(scope,name)]? = some first ∧ first.headerWords = d.headerWords ∧
    first.body.map (·.words) = d.body.map (·.words)

def Preserved (m n : GeneratedHelpers) := ∀ (k : String × String) d, m[k]? = some d → n[k]? = some d

theorem Matches.later (m : Matches seen scope d) (h : Preserved seen more) : Matches more scope d :=
  let ⟨p,a,eq,known_,rest⟩ := m
  ⟨p,a,eq,h _ _ known_,rest⟩

private theorem fresh {seen : GeneratedHelpers} {k : String × String} (none_ : seen[k]? = none) (x) :
    Preserved seen (seen.insert k x) := by
  intro key d found
  have ne : k ≠ key := by rintro rfl; rw [none_] at found; cases found
  simp [Std.HashMap.getElem?_insert,ne,found]

private theorem one (scope : String) (s : Batch) (d : Declaration) :
    let z := GeneratedHelpers.add scope s d
    Preserved s.1 z.1 ∧ (z.2 = s.2.push d ∨ (z.2 = s.2 ∧ Matches s.1 scope d)) := by
  have same : Preserved s.1 s.1 := fun _ _ h => h
  unfold GeneratedHelpers.add
  dsimp only [Id.run,Bind.bind,Pure.pure]
  split
  · rename_i name hp
    have named : Named d name := by
      split at hp
      · rename_i p proc
        exact .inl ⟨p,proc,Option.some.inj hp⟩
      · rename_i missing
        split at hp
        · rename_i n op words
          exact .inr ⟨missing,op,(Option.some.inj hp) ▸ words⟩
        · cases hp
    split
    · rename_i first found
      split
      · rename_i agree
        simp only [Bool.and_eq_true,beq_iff_eq] at agree
        exact ⟨same,.inr ⟨rfl,name,first,named,found,agree⟩⟩
      · exact ⟨same,.inl rfl⟩
    · rename_i miss
      exact ⟨fresh (by cases h : s.1[(scope,name)]? <;> first | rfl | exact (miss _ h).elim) d,.inl rfl⟩
  · exact ⟨same,.inl rfl⟩

structure Trace (scope : String) (xs : List Declaration) (initial final_ : Batch) : Prop where
  keeps : Preserved initial.1 final_.1
  emitted : ∃ ys, ys.Sublist xs ∧ final_.2.toList = initial.2.toList ++ ys
  included : ∀ d ∈ xs, d ∈ final_.2 ∨ Matches final_.1 scope d

theorem Trace.retains (h : Trace scope ds s t) (mem : d ∈ s.2) : d ∈ t.2 := by
  obtain ⟨_,_,eq⟩ := h.emitted
  simp [←Array.mem_toList,eq,Array.mem_toList.mpr mem]

private theorem trace (scope : String) (xs : List Declaration) (init : Batch) :
    Trace scope xs init (xs.foldl (GeneratedHelpers.add scope) init) := by
  induction xs generalizing init with
  | nil => exact ⟨fun _ _ m => m,⟨[],.slnil,by simp⟩,by simp⟩
  | cons d ds ih =>
    let v := GeneratedHelpers.add scope init d
    let out := ds.foldl (GeneratedHelpers.add scope) v
    obtain ⟨keep,choice⟩ := one scope init d
    have rest := ih v
    change Trace scope (d::ds) init out
    obtain ⟨ys,subset,eq⟩ := rest.emitted
    have saved : Preserved init.1 out.1 := fun _ _ old => rest.keeps _ _ (keep _ _ old)
    rcases choice with added|⟨still,prior⟩
    · change v.2 = _ at added
      rw [added] at eq
      exact ⟨saved,⟨d::ys,subset.cons₂ _,by simpa using eq⟩,
        List.forall_mem_cons.mpr ⟨.inl (rest.retains (by simp [added])),rest.included⟩⟩
    · change v.2 = _ at still
      rw [still] at eq
      exact ⟨saved,⟨ys,subset.cons _,eq⟩,List.forall_mem_cons.mpr ⟨.inr (prior.later saved),rest.included⟩⟩

private theorem range_fold {α β} (xs : Array α) (f : β → α → β) (n : Nat) (a : β) :
    xs.foldl f a n = (xs.extract n xs.size).toList.foldl f a := by
  rw [Array.foldl_eq_foldlM,Array.foldlM_start_stop,←Array.foldl_eq_foldlM,←Array.foldl_toList]

theorem sharing (scope : String) (known_ : GeneratedHelpers) (ds : Array Declaration) (start : Nat) :
    Trace scope (ds.extract start ds.size).toList (known_,ds.extract 0 start) (known_.collect ds scope start) := by
  unfold GeneratedHelpers.collect
  dsimp only [Id.run,Bind.bind,Pure.pure]
  split
  · rename_i stop
    have left : ds.extract 0 start = ds := by simp [stop]
    have right : ds.extract start ds.size = #[] := by simp [stop]
    rw [left,right]
    exact trace scope [] (known_,ds)
  · rw [range_fold]
    exact trace ..

theorem primary_position {i : Nat} (known_ : GeneratedHelpers) (scope : String) (ds : Array Declaration) (start : Nat)
    (before : i < start) (hit : ds[i]? = some d) : (known_.collect ds scope start).2[i]? = some d := by
  obtain ⟨ys,_,eq⟩ := (sharing scope known_ ds start).emitted
  have bound := (Array.getElem?_eq_some_iff.mp hit).1
  have take : (ds.extract 0 start)[i]? = some d := by
    rw [Array.getElem?_extract,if_pos (by omega),Nat.zero_add]
    exact hit
  rw [←Array.getElem?_toList,eq,List.getElem?_append_left]
  · simpa only [Array.getElem?_toList] using take
  · simpa using (Array.getElem?_eq_some_iff.mp take).1

end ViveProofs.Surface.Emission
