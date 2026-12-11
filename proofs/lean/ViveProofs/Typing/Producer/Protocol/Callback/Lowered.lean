-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Protocol.Callback.Headers
import Vive.Core.Check.Inputs
import Vive.Core.ExclusiveSlices.Generation
import Vive.Core.Check.ProviderOrigin

/-! Provider headers through source expansion, parallel wrappers and lowered slice workers. -/
namespace ViveProofs.Typing.Producer.Protocol

open Vive.Core

namespace Callback

open Check Result ExclusiveSlices

namespace Claim

variable {claim : Claim}

theorem mapped (ok : claim.Holds d) (args locals : Slot → Slot)
    (a : ∀ s, (args s).derivedForget = s.derivedForget) (l : ∀ s, (locals s).derivedForget = s.derivedForget) :
    claim.Holds {d with args := d.args.map args,locals := d.locals.map locals} :=
  move ok id (fun h => h.map args locals a l)

private theorem worker (ok : claim.Holds d) (leaf : d.nativeLeaf = none) (target : q.nativeLeaf = d.nativeLeaf)
    (cb : q.callback = d.callback) (mode : q.foreignMode = d.foreignMode) (ordinary : q.isMethod = false) :
    claim.Holds q :=
  move ok (fun prov _ => cb.trans (prov (local_ leaf)))
    (fun h => Authored.local_ (target.trans leaf) ordinary (by rw [mode,h.not_transport leaf]))

private theorem modified (ok : claim.Holds d) (leaf : d.nativeLeaf = none) (target : q.nativeLeaf = d.nativeLeaf)
    (cb : q.callback = d.callback) (mode : q.foreignMode = d.foreignMode) (method : q.isMethod = d.isMethod)
    (fresh : Clear d.args → Clear d.locals → Clear q.args ∧ Clear q.locals) :
    claim.Holds q := by
  refine move ok (fun p _ => cb.trans (p (local_ leaf))) (fun h => ⟨by rw [target]; exact h.1,?_,?_⟩)
  · intro ext
    rw [target,method] at ext
    obtain ⟨args,locals⟩ := h.2.1 ext
    exact fresh args locals
  intro transit
  rw [mode,h.not_transport leaf] at transit
  contradiction

private theorem staged (done : StagedResults.expand d = .ok r) (ok : claim.Holds d) : claim.Holds r := by
  by_cases ext : d.nativeLeaf.isSome || d.isMethod
  · simp only [StagedResults.expand,pure_bind,ext,↓reduceIte] at done
    repeat' first | split at done | contradiction
    all_goals cases done; exact ok
  have local_ : d.nativeLeaf = none ∧ d.isMethod = false := by simpa using ext
  simp only [StagedResults.expand,pure_bind] at done
  repeat' first | split at done | contradiction | obtain ⟨_,_,done⟩ := bind_ok done
  all_goals cases done; try exact ok
  refine worker ok local_.1 ?_ ?_ ?_ ?_ <;> first | rfl | exact local_.2

private theorem copied (done : ValueInputs.copyInputs d names = .ok r) (ok : claim.Holds d) (leaf : d.nativeLeaf = none) :
    claim.Holds r := by
  obtain ⟨⟨copies,_⟩,loop,done⟩ := bind_ok done
  cases done
  refine modified ok leaf ?_ ?_ ?_ ?_ ?_ <;> try rfl
  intro args locals
  refine ⟨args,List.forall_mem_append.mpr ⟨locals,?_⟩⟩
  apply forIn_inv loop (fun st => Clear st.1.toList) (by simp [Clear])
  intro n _ old _ prev run
  split at run <;> try contradiction
  rename_i arg found
  split at run <;> try contradiction
  cases run
  simp only [Array.push_toList]
  exact List.forall_mem_append.mpr ⟨prev,List.forall_mem_singleton.mpr (args arg (List.mem_of_find?_eq_some found))⟩

private theorem value (done : ValueInputs.expand d = .ok r) (ok : claim.Holds d) : claim.Holds r := by
  obtain ⟨s,first,done⟩ := bind_ok done
  have prior := staged first ok
  simp only [pure_bind] at done
  split at done
  · cases done; exact prior
  split at done <;> try contradiction
  rename_i absent
  split at done <;> try contradiction
  exact copied done prior (by simpa using absent)

private theorem reused (done : ValueInputs.recheck d = .ok r) (ok : claim.Holds d) : claim.Holds r := by
  unfold ValueInputs.recheck at done
  split at done <;> first | exact value done ok | exact staged done ok

theorem expand (done : Admission.expandInput again d = .ok r) (ok : claim.Holds d) : claim.Holds r := by
  let clear := fun s : Slot => {s with placeHome := none}
  have fresh := mapped ok clear clear (fun _=>rfl) (fun _=>rfl)
  cases again <;> simp only [Admission.expandInput,Bool.false_eq_true,↓reduceIte] at done
  all_goals
    split at done
    · split at done
      · cases done; first | exact ok | exact fresh
      · rename_i spec _ _; cases done; exact map_spec spec d.name d.origin d.location d.isPrivate true
    first | exact value (of_mapError done) fresh | exact reused (of_mapError done) ok

theorem parallel (ok : claim.Inputs p.procs) (done : parallelProviders p [] = .ok q) : claim.Inputs q.procs := by
  intro v hit
  obtain ⟨d,mem,shape⟩ := parallel_origin done _ hit
  cases shape with
  | body eq => rw [eq]; exact ok d mem
  | forward _ _ _ _ _ _ no _ _ leaf body mode => exact ordinary leaf body no (by rw [mode]; rfl)

theorem installed (input : claim.Inputs ds) (h : ProcedureScope.bind ds stable = .ok scope) : claim.Inputs scope.procs := by
  rw [(ProcedureScope.bind_lexical h).ordered]
  intro q hit
  obtain ⟨d,member,rfl⟩ := List.mem_map.mp hit
  rw [ProcedureScope.installed_shape h member]
  exact input d member

private theorem edit (done : editWorker n sourceName name d kind = .ok (v,r)) (plain : claim.Holds d) : claim.Holds v := by
  obtain ⟨_,_,_,leaf,rfl⟩ := edit_installed done
  exact worker plain leaf rfl rfl rfl rfl

@[simp] private theorem clear_nil : Clear [] := by simp [Clear]
@[simp] private theorem clear_tail : Clear (s::ss) ↔ s.derivedForget = none ∧ Clear ss := List.forall_mem_cons
@[simp] private theorem clear_append : Clear (ss++ts) ↔ Clear ss ∧ Clear ts := List.forall_mem_append

@[simp] private theorem clear_flat (f : α → List Slot) (xs : List α) : Clear (xs.flatMap f) ↔ ∀ a ∈ xs, Clear (f a) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]

private theorem child (plain : claim.Holds d) (leaf : d.nativeLeaf = none) (f : ChildFrame) (n rows) :
    claim.Holds (f.worker d n rows) := by
  refine modified plain leaf rfl rfl rfl rfl ?_
  intro args locals
  simp [ChildFrame.worker,ChildFrame.head,liveSlot,args.drop,locals]

private theorem bounds (inputs : BoundInputs w v) (plain : claim.Holds w) (leaf : w.nativeLeaf = none) :
    claim.Holds v := by
  cases inputs with
  | same => exact plain
  | copied run => exact copied run plain leaf

private theorem group_plain (run : lowerProc records scope ids edits n pairs bound d = .ok group)
    (plain : claim.Holds d) : claim.Inputs group.members := by
  cases group_origin run with
  | ordinary _ _ => exact List.forall_mem_singleton.mpr plain
  | child f layout _ inputs =>
    have leaf := layout.leaf
    have kept := bounds inputs (child plain leaf f n _) leaf
    simp only [Claim.Inputs,Group.members,List.forall_mem_cons,List.forall_mem_map]
    exact ⟨kept,fun _ _ => worker plain leaf rfl rfl rfl rfl⟩

theorem slices (done : lower p [] [] "" = .ok (q,ws,a,rs)) (input : claim.Inputs p.procs) : claim.Inputs q.procs := by
  refine generation done input ?_ (fun bind_ inside run => edit run (installed input bind_ _ inside))
    (fun mem run => group_plain run (input _ mem))
  intro d made
  exact ordinary made.leaf made.method made.callback (by rw [made.mode]; rfl)

end Claim

theorem expand (done : Admission.expandInput again d = .ok r) (ok : Provider d) : Provider r :=
  Claim.expand (claim := .callback) done ok

theorem parallel (ok : Declared p.procs) (done : parallelProviders p [] = .ok q) : Declared q.procs :=
  Claim.parallel (claim := .callback) ok done

theorem installed (input : Declared ds) (h : ProcedureScope.bind ds stable = .ok scope) : Declared scope.procs :=
  Claim.installed (claim := .callback) input h

theorem slices (done : lower p [] [] "" = .ok (q,ws,a,rs)) (input : Declared p.procs) : Declared q.procs :=
  Claim.slices (claim := .callback) done input

end Callback
end ViveProofs.Typing.Producer.Protocol
