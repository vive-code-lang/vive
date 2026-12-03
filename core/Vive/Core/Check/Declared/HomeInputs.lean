-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check
import Vive.Core.Check.ProviderOrigin

/-! In the lexical pass, physical projection annotations begin empty.
    Value and parallel workers copy ordinary declarations. -/
namespace Vive.Core.Check.Homes
open Result

def Free (xs : List Slot) := ∀ s ∈ xs, s.placeHome = none

def Clean (d : Proc) := Free d.args ∧ Free d.locals

@[simp] theorem free_nil : Free [] := by simp [Free]

@[simp] theorem free_cons (s : Slot) : Free (s :: xs) ↔ s.placeHome = none ∧ Free xs := List.forall_mem_cons

@[simp] theorem free_append : Free (xs ++ ys) ↔ Free xs ∧ Free ys := List.forall_mem_append

@[simp] theorem free_map {xs : List α} (f : α → Slot) : Free (xs.map f) ↔ ∀ x ∈ xs, (f x).placeHome = none :=
  List.forall_mem_map

theorem Free.drop (h : Free xs) (n : Nat) : Free (xs.drop n) :=
  fun x mem => h x (List.mem_of_mem_drop mem)

private theorem staged (done : StagedResults.expand d = .ok r) (clean : Clean d) : Clean r := by
  simp only [StagedResults.expand,pure_bind] at done
  repeat' first | split at done | contradiction | obtain ⟨_,_,done⟩ := bind_ok done
  all_goals cases done; try exact clean
  refine ⟨clean.1,free_append.mpr ⟨clean.2,?_⟩⟩
  simp only [free_map]
  exact fun x h => clean.1 x (List.mem_filter.mp h).1

theorem copy (done : ValueInputs.copyInputs d names = .ok r) (clean : Clean d) : Clean r := by
  obtain ⟨⟨_,_⟩,loop,done⟩ := bind_ok done
  cases done
  refine ⟨clean.1,free_append.mpr ⟨clean.2,?_⟩⟩
  apply forIn_inv loop (fun st => Free st.1.toList) free_nil
  intro n _ old _ prev run
  split at run <;> try contradiction
  rename_i arg found
  split at run <;> try contradiction
  cases run
  simp only [Array.push_toList,free_append,free_cons,free_nil,and_true]
  exact ⟨prev,clean.1 arg (List.mem_of_find?_eq_some found)⟩

private theorem value (done : ValueInputs.expand d = .ok r) (clean : Clean d) : Clean r := by
  obtain ⟨source,first,done⟩ := bind_ok done
  have ready := staged first clean
  simp only [pure_bind] at done
  split at done
  · cases done; exact ready
  split at done <;> try contradiction
  split at done <;> try contradiction
  exact copy done ready

private theorem mapped (s : MapSpec) (n o l : String) (v : Bool) : Clean (s.elaborate n o l v) := by
  cases h : s.inPlace <;> simp [Clean,MapSpec.elaborate,MapSpec.procedure,h,Id.run]

theorem expand (done : Admission.expandInput recheck d = .ok r) (ok : recheck → Clean d) : Clean r := by
  let q := if recheck then d else {d with
    childWindows := [], stagedResults := []
    args := d.args.map fun s => {s with placeHome := none}
    locals := d.locals.map fun s => {s with placeHome := none}}
  have clean : Clean q := by
    dsimp only [q]
    split <;> first | exact ok (by assumption) | simp [Clean]
  change (match q.byteMap with
    | some spec => if q.floatFamily then pure q else pure { (spec.elaborate q.name q.origin q.location q.isPrivate) with sourceName := q.sourceName }
    | none => atSource q.location (ValueInputs.expand q)) = Except.ok r at done
  split at done
  · split at done
    · rw [←Except.ok.inj done]; exact clean
    · rw [←Except.ok.inj done]; exact mapped _ q.name q.origin q.location q.isPrivate
  exact value (of_mapError done) clean

abbrev Clear (ds : List Proc) := ∀ d ∈ ds, Clean d

theorem parallel (input : Clear p.procs) (done : parallelProviders p [] = .ok q) : Clear q.procs := by
  intro v hit
  obtain ⟨d,mem,shape⟩ := parallel_origin done _ hit
  cases shape with
  | body eq => rw [eq]; exact input d mem
  | forward _ _ args locals => simp [Clean,args,locals,(input d mem).1]

theorem installed (input : Clear ds) (h : ProcedureScope.bind ds stable = .ok scope) : Clear scope.procs := by
  rw [(ProcedureScope.bind_lexical h).ordered]
  intro q hit
  obtain ⟨d,member,rfl⟩ := List.mem_map.mp hit
  rw [ProcedureScope.installed_shape h member]
  exact input d member

end Vive.Core.Check.Homes
