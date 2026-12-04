-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Provenance
import Vive.Core.ExclusiveSlices.Names

/-! Keys of the implementation table after policy and method resolution. -/
namespace Vive.Core
open Result

def MethodTable.Unique (table : MethodTable) := (table.map Prod.fst).Nodup

theorem MethodTable.Unique.replace (ok : MethodTable.Unique table) (n : String) (impls : ProcedureBindings) :
    MethodTable.Unique ((n,impls) :: table.filter (fun x => x.1 != n)) := by
  refine List.nodup_cons.mpr ⟨?_,List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ok⟩
  intro mem
  obtain ⟨row,eligible,eq⟩ := List.mem_map.mp mem
  have fresh := (List.mem_filter.mp eligible).2
  simp [eq] at fresh

namespace Methods

private def defaults (rows : List Proc) (table : MethodTable) : MethodTable :=
  rows.filterMap fun d =>
    if d.isMethod && (table.lookup d.name).isNone then some (d.name,{hasDefault := false}) else none

private theorem defaults_keys (ds : List Proc) (table : MethodTable) :
    (defaults ds table).map Prod.fst =
      (ds.filter (fun d => d.isMethod && (table.lookup d.name).isNone)).map Proc.name := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    unfold defaults at *
    cases same : d.isMethod && (table.lookup d.name).isNone <;>
      simp only [List.filterMap_cons, List.filter_cons, same, Bool.false_eq_true, if_true, if_false,
        List.map_cons, ih]

private theorem initial_unique (src : (ds.map Proc.name).Nodup) (imports : MethodTable.Unique table) :
    MethodTable.Unique (table ++ defaults ds table) := by
  unfold MethodTable.Unique
  rw [List.map_append, defaults_keys]
  refine List.pairwise_append.mpr ⟨imports, List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) src, ?_⟩
  intro n used k pending same
  obtain ⟨pair,imported,rfl⟩ := List.mem_map.mp used
  obtain ⟨d,origin,rfl⟩ := List.mem_map.mp pending
  have absent := (List.mem_filter.mp origin).2
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at absent
  have distinct := List.lookup_eq_none_iff.mp absent.2 pair imported
  simp [same] at distinct

private theorem link_invariant (done : link p scope imports = .ok methods)
    (inv : MethodTable → Prop) (start : inv (imports ++ defaults scope.procs imports))
    (advance : ∀ table origin name q impls, inv table → scope.resolve origin name = .ok q →
      inv ((q.name,impls) :: table.filter (fun row => row.1 != q.name))) :
    inv methods := by
  unfold link at done
  obtain ⟨table,loop,last⟩ := bind_ok done
  have yes : inv table := by
    refine ProcedureScope.scan_prefix (prior := []) (fun _ s => inv s) ?_ start loop
    intro prior d before out ok step
    obtain ⟨⟨key,impls⟩,one,step⟩ := bind_ok step
    have unpack {α : Type} {r : Result α} {v : α} {loc} (h : problemAt loc r = .ok v) : r = .ok v := by
      cases r <;> cases h; rfl
    obtain ⟨q,found,selected⟩ := bind_ok (unpack one)
    obtain ⟨_,_,eq⟩ := bind_ok selected
    cases Except.ok.inj eq
    cases step
    exact ⟨_,rfl,advance _ _ _ _ _ ok found⟩
  dsimp at last
  split at last
  · cases last; exact yes
  · obtain ⟨_,_,last⟩ := bind_ok last
    cases last
    exact yes

theorem link_unique (done : link p scope imports = .ok methods)
    (known : (scope.procs.map Proc.name).Nodup) (start : MethodTable.Unique imports) :
    MethodTable.Unique methods :=
  link_invariant done MethodTable.Unique (initial_unique known start)
    fun _ _ _ _ _ ok _ => ok.replace _ _

theorem link_names (done : link p scope [] = .ok methods) (lex : scope.Lexical raw) :
    methods.map Prod.fst ⊆ scope.procs.map Proc.name := by
  refine link_invariant done (fun rows => rows.map Prod.fst ⊆ scope.procs.map Proc.name) ?_ ?_
  · simp only [List.nil_append,defaults_keys]
    exact (List.Sublist.map _ List.filter_sublist).subset
  · intro table origin name q impls inv present n hn
    rcases List.mem_cons.mp hn with rfl | other
    · exact List.mem_map.mpr ⟨q,lex.resolves present,rfl⟩
    · exact inv ((List.Sublist.map _ List.filter_sublist).subset other)

theorem inherit_methods : (Methods.inheritPromises p).methods = p.methods := by
  unfold Methods.inheritPromises
  split <;> try rfl
  simp only [pure_bind]
  split <;> rfl

end Methods

theorem ByteLiterals.intern_methods : (ByteLiterals.intern p).methods = p.methods := by
  unfold ByteLiterals.intern
  split <;> rfl

private theorem distinct_subset {f : α → β} {all selected : List α}
    (pool : (all.map f).Nodup) (unique : selected.Nodup) (sub : selected ⊆ all) :
    (selected.map f).Nodup := by
  induction selected with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    refine List.nodup_cons.mpr ⟨?_,ih nd fun _ h => sub (.tail _ h)⟩
    intro h
    obtain ⟨y,m,eq⟩ := List.mem_map.mp h
    have same := ProcedureScope.distinct_images pool (sub (.tail _ m)) (sub (.head _)) eq
    exact fresh (same ▸ m)

namespace Admission

theorem lowerSlices_expanded (h : lowerSlices mode p [] {} memo = .ok (q,ws,some src,edits)) :
    ExclusiveSlices.lower p [] [] ((memo.map (·.package)).getD "") = .ok (q,ws,some src,edits) := by
  cases mode
  · exact h
  · cases Except.ok.inj h

/-- With a local program, the names in each method table are distinct.
    The checked table uses the primary workers after split lowering. -/
theorem bound_methodNames (done : bindBodies p concrete {} memo = .ok bound) :
    bound.sourceMethods.Unique ∧ bound.methods.Unique := by
  unfold bindBodies at done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨⟨raw,workers,authored,residents⟩,lowered,done⟩ := bind_ok done
  obtain ⟨scope,lex,done⟩ := bind_ok done
  obtain ⟨final,deps,done⟩ := bind_ok done
  change Except.ok scope = Except.ok final at deps
  cases Except.ok.inj deps
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨initial,linked,done⟩ := bind_ok done
  have names := (ProcedureScope.bind_wellNamed lex).unique
  have empty : MethodTable.Unique [] := .nil
  cases authored with
  | none =>
    simp only [pure_bind] at done
    cases Except.ok.inj done
    have known := Methods.link_unique linked names empty
    exact ⟨known,known⟩
  | some authored =>
    obtain ⟨methods,converted,done⟩ := bind_ok done
    obtain ⟨orig,known,sub⟩ := ExclusiveSlices.lower_names (lowerSlices_expanded lowered) lex
    have unique := Methods.link_unique linked known.unique empty
    have within := Methods.link_names linked orig
    have renamed := ExclusiveSlices.Authored.linkMethods_keys converted
    have checked : methods.Unique := by
      unfold MethodTable.Unique
      rw [renamed]
      exact distinct_subset (List.Nodup.sublist sub names) unique within
    cases Except.ok.inj done
    exact ⟨unique,checked⟩

theorem prepared_methodNames (done : prepareBindings p concrete {} memo excluded = .ok unit) :
    unit.sourceMethods.Unique ∧ unit.checked.methods.Unique := by
  obtain ⟨bound,ready,done⟩ := bind_ok done
  obtain ⟨⟨_,_⟩,_,done⟩ := bind_ok done
  cases Except.ok.inj done
  simp only [Methods.inherit_methods,ByteLiterals.intern_methods]
  exact bound_methodNames ready

end Admission

theorem check_methodNames (h : check p = .ok q) : q.methods.Unique := by
  obtain ⟨_,accepted,rfl⟩ := check_prepared h
  exact (Admission.prepared_methodNames accepted).2

theorem KeyLower.ConcreteImage.recheck_methodNames (img : KeyLower.ConcreteImage) (h : img.recheck = .ok q) :
    q.methods.Unique := by
  obtain ⟨_,accepted,rfl⟩ := img.recheck_prepared h
  exact (Admission.prepared_methodNames accepted).2

end Vive.Core
