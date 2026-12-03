-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SourceScope

/-! Internal procedure names through source binding and import attachment.
The indexing pass records repeated spellings so a private procedure can
be renamed without changing its lexical lookup key. -/
namespace Vive.Core.ProcedureScope

theorem scan_prefix (inv : List α → β → Prop) {step : α → β → Result (ForInStep β)}
    (keeps : ∀ prior a state out, inv prior state → step a state = .ok out →
      ∃ next, out = .yield next ∧ inv (prior ++ [a]) next)
    (init : inv prior state) (loop : forIn xs state step = .ok out) : inv (prior ++ xs) out := by
  induction xs generalizing prior state with
  | nil => cases loop; simpa using init
  | cons a xs ih =>
    rw [List.forIn_cons] at loop
    obtain ⟨v,h,next⟩ := Result.bind_ok loop
    obtain ⟨st,rfl,ok⟩ := keeps _ _ _ _ init h
    simpa using ih ok next

private theorem unique_push (old : xs.Nodup) (fresh : n ∉ (xs : List String)) :
    (xs ++ [n]).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨outside,rest⟩ := List.nodup_cons.mp old
    simp only [List.mem_cons, not_or] at fresh
    exact List.nodup_cons.mpr ⟨by simp [outside, Ne.symm fresh.1], ih rest fresh.2⟩

private structure IndexFacts (ids : List String) (names : Std.HashMap String String)
    (shared : Std.HashSet String) : Prop where
  covered : ∀ n ∈ ids, names.contains n
  unshared : shared.isEmpty → ids.Nodup

variable {names : Std.HashMap String String}

private theorem IndexFacts.repeated (inv : IndexFacts ids names shared) (hit : names.contains n) :
    IndexFacts (ids ++ [n]) names (shared.insert n) := by
  constructor
  · intro key mem
    rcases List.mem_append.mp mem with h | h
    · exact inv.covered _ h
    · simpa [List.mem_singleton.mp h] using hit
  · simp

private theorem IndexFacts.fresh (inv : IndexFacts ids names shared) (hit : ¬names.contains n) :
    IndexFacts (ids ++ [n]) (names.insert n loc) shared := by
  constructor
  · intro key mem
    rcases List.mem_append.mp mem with h | h
    · simp [Std.HashMap.contains_insert, inv.covered _ h]
    · simp [Std.HashMap.contains_insert, List.mem_singleton.mp h]
  · intro empty
    exact unique_push (inv.unshared empty) (fun h => hit (inv.covered _ h))

private abbrev Locals := Std.HashMap (String × String) Proc
private abbrev NameMap := Std.HashMap String String
private abbrev IndexState := MProd Locals (MProd NameMap (MProd (Std.HashMap String Proc) (Std.HashSet String)))
private def Indexed (ds : List Proc) (s : IndexState) :=
  IndexFacts (ds.map Proc.name) s.snd.fst s.snd.snd.snd

private theorem index_facts (indexed : index ds = .ok (scope,shared)) :
    scope.procs = ds ∧ IndexFacts (ds.map Proc.name) scope.names shared := by
  unfold index at indexed
  obtain ⟨state,loop,last⟩ := Result.bind_ok indexed
  have inv : Indexed ([] ++ ds) state := by
    refine scan_prefix Indexed ?_ ?_ loop
    · intro prior p s out ok step
      dsimp at step
      split at step
      · contradiction
      · split at step <;> split at step <;> cases step <;> refine ⟨_,rfl,?_⟩ <;>
          simp only [Indexed, List.map_append, List.map_cons, List.map_nil] <;>
          first | exact IndexFacts.repeated ok (by assumption) | exact IndexFacts.fresh ok (by assumption)
    · constructor <;> simp
  obtain ⟨locals,names,pubs,sh⟩ := state
  cases last
  exact ⟨rfl,inv⟩



/-- Every internal name has one worker and is reserved for later expansion. -/
structure WellNamed (s : ProcedureScope) : Prop where
  unique : (s.procs.map Proc.name).Nodup
  reserved : ∀ n ∈ s.procs.map Proc.name, s.names.contains n

private structure Bound (ids : List String) (seen : Std.HashSet String) (locs : NameMap) : Prop where
  unique : ids.Nodup
  seen : ∀ n ∈ ids, seen.contains n
  located : ∀ n ∈ ids, locs.contains n

private theorem Bound.push (h : Bound ids used names) (fresh : ¬used.contains n)
    {next : NameMap} (add : ∀ k, next.contains k = (n == k || names.contains k)) :
    Bound (ids ++ [n]) (used.insert n) next := by
  constructor
  · exact unique_push h.unique fun mem => fresh (h.seen _ mem)
  · intro k mem
    rcases List.mem_append.mp mem with mem | mem
    · simp [Std.HashSet.contains_insert, h.seen _ mem]
    · simp [List.mem_singleton.mp mem]
  · intro k mem
    rcases List.mem_append.mp mem with mem | mem
    · simp [add, h.located _ mem]
    · simp [add, List.mem_singleton.mp mem]

private abbrev Binding := MProd (Std.HashSet String) (MProd (Array Proc) (MProd Locals NameMap))

private def Linked (s : Binding) := Bound (s.snd.fst.toList.map Proc.name) s.fst s.snd.snd.snd

theorem bind_wellNamed (done : bind ds stable = .ok scope) : scope.WellNamed := by
  unfold bind at done
  obtain ⟨⟨initial,shared⟩,start,done⟩ := Result.bind_ok done
  dsimp only at done
  split at done
  · rename_i fast
    cases done
    obtain ⟨ps,found⟩ := index_facts start
    simp only [Bool.and_eq_true] at fast
    exact ⟨by rw [ps]; exact found.unshared fast.1, by rw [ps]; exact found.covered⟩
  · simp only [pure_bind] at done
    obtain ⟨s,loop,last⟩ := Result.bind_ok done
    have good : Linked s := by
      refine scan_prefix (prior := []) (fun _ s => Linked s) ?_ ?_ loop
      · intro prior pair state out ok step
        obtain ⟨p,i⟩ := pair
        dsimp at step
        split at step <;> split at step <;> try contradiction
        all_goals
          cases step
          refine ⟨_,rfl,?_⟩
          simp only [Linked, Array.push_toList, List.map_append, List.map_cons, List.map_nil]
          exact Bound.push ok (by assumption) (fun _ => Std.HashMap.contains_insertIfNew)
      · constructor <;> simp
    obtain ⟨seen,linked,locals,locs⟩ := s
    cases last
    exact ⟨good.unique, good.located⟩

private def Imported (base : ProcedureScope) (added : List Proc) (s : MProd (Std.HashSet String) ProcedureScope) :=
  Bound ((base.procs ++ added).map Proc.name) s.fst s.snd.names

theorem imports_wellNamed {base : ProcedureScope} (initial : base.WellNamed)
    (done : base.addImports ds = .ok scope) : scope.procs = base.procs ++ ds ∧ scope.WellNamed := by
  unfold addImports at done
  split at done
  · rename_i empty
    simp only [List.isEmpty_iff] at empty
    cases done
    simp [empty,initial]
  · simp only [pure_bind] at done
    obtain ⟨s,loop,last⟩ := Result.bind_ok done
    have good : Imported base ([] ++ ds) s := by
      refine scan_prefix (Imported base) ?_ ?_ loop
      · intro prior p state out ok step
        split at step
        · contradiction
        · cases step
          refine ⟨_,rfl,?_⟩
          simp only [Imported, ← List.append_assoc, List.map_append, List.map_cons, List.map_nil] at ok ⊢
          exact Bound.push ok (by assumption) (fun _ => Std.HashMap.contains_insert)
      · simp only [Imported, List.append_nil]
        exact ⟨initial.unique, fun n mem => by simpa [Std.HashSet.contains_ofList] using mem, initial.reserved⟩
    obtain ⟨used,latest⟩ := s
    cases last
    exact ⟨rfl,good.unique,good.located⟩

end Vive.Core.ProcedureScope

