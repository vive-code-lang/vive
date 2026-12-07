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

structure Extended (d r : Proc) : Prop where
  args : r.args = d.args
  origin : r.layoutSite = d.layoutSite
  family : r.floatFamily = d.floatFamily
  locals : ∃ extra, r.locals = d.locals ++ extra ∧ Free extra

theorem Extended.clean (h : Extended d r) (c : Clean d) : Clean r := by
  obtain ⟨extra,same,plain⟩ := h.locals
  simp only [Clean,h.args,same,free_append]
  exact ⟨c.1,c.2,plain⟩

private theorem unchanged : Extended d d := ⟨rfl,rfl,rfl,[],by simp,free_nil⟩

private theorem staged (done : StagedResults.expand d = .ok r) (clean : Free d.args) : Extended d r := by
  simp only [StagedResults.expand,pure_bind] at done
  repeat' first | split at done | contradiction | obtain ⟨_,_,done⟩ := bind_ok done
  all_goals cases done; try exact unchanged
  refine ⟨rfl,rfl,rfl,_,rfl,?_⟩
  simp only [free_map]
  exact fun x h => clean x (List.mem_filter.mp h).1

private theorem copied (done : ValueInputs.copyInputs d names = .ok r) (clean : Free d.args) : Extended d r := by
  obtain ⟨⟨_,_⟩,loop,done⟩ := bind_ok done
  cases done
  refine ⟨rfl,rfl,rfl,_,rfl,?_⟩
  apply forIn_inv loop (fun st => Free st.1.toList) free_nil
  intro n _ old _ prev run
  split at run <;> try contradiction
  rename_i arg found
  split at run <;> try contradiction
  cases run
  simp only [Array.push_toList,free_append,free_cons,free_nil,and_true]
  exact ⟨prev,clean arg (List.mem_of_find?_eq_some found)⟩

theorem copy (done : ValueInputs.copyInputs d names = .ok r) (clean : Clean d) : Clean r :=
  (copied done clean.1).clean clean

theorem value (done : ValueInputs.expand d = .ok r) (clean : Free d.args) : Extended d r := by
  obtain ⟨source,first,done⟩ := bind_ok done
  have left := staged first clean
  simp only [pure_bind] at done
  split at done
  · cases done; exact left
  split at done <;> try contradiction
  split at done <;> try contradiction
  have right := copied done (left.args.symm ▸ clean)
  obtain ⟨xs,sx,hx⟩ := left.locals
  obtain ⟨ys,sy,hy⟩ := right.locals
  exact ⟨right.args.trans left.args,right.origin.trans left.origin,right.family.trans left.family,
    xs++ys,by rw [sy,sx,List.append_assoc],free_append.mpr ⟨hx,hy⟩⟩

theorem reused (done : ValueInputs.recheck d = .ok r) (ok : Free d.args) : Extended d r := by
  unfold ValueInputs.recheck at done
  split at done <;> first | exact value done ok | exact staged done ok

theorem mapped (s : MapSpec) (n o l : String) (v : Bool) : Clean (s.elaborate n o l v) := by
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
    | none => atSource q.location (if recheck then ValueInputs.recheck q else ValueInputs.expand q)) = Except.ok r at done
  split at done
  · split at done
    · rw [←Except.ok.inj done]; exact clean
    · rw [←Except.ok.inj done]; exact mapped _ q.name q.origin q.location q.isPrivate
  have raw := of_mapError done
  split at raw <;> first | exact (value raw clean.1).clean clean | exact (reused raw clean.1).clean clean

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
