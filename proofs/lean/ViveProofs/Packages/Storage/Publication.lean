-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Publication

namespace ViveProofs.Packages.Storage
open Vive.Core Vive.Compiler.Package

/-- Both publication scans accumulate facts and preserve earlier hits. -/
private theorem keeps {xs : List α} {f : α → β → Result (ForInStep β)}
    (done : forIn xs t f = .ok u) (invariant kept : β → Prop) (marked : α → Prop)
    (step : ∀ x ∈ xs, ∀ t r, invariant t → f x t = .ok r →
      ∃ v, r = .yield v ∧ invariant v ∧ (kept t ∨ marked x → kept v))
    (ok : invariant t) (hit : kept t ∨ ∃ x ∈ xs, marked x) : kept u := by
  induction xs generalizing t with
  | nil =>
    cases done
    simpa using hit
  | cons x xs ih =>
    rw [List.forIn_cons] at done
    obtain ⟨r,ran,more⟩ := Result.bind_ok done
    obtain ⟨v,rfl,safe,yes⟩ := step x (by simp) _ _ ok ran
    refine ih more (fun x m => step x (List.mem_cons_of_mem _ m)) safe ?_
    rcases hit with hit | ⟨y,here,mark⟩
    · exact Or.inl (yes (Or.inl hit))
    rcases List.mem_cons.mp here with rfl | here
    · exact Or.inl (yes (Or.inr mark))
    exact Or.inr ⟨y,here,mark⟩

/-- A Vive disposer contributes a callee. A host hook contributes a storage key. -/
def Carries (r : Record) (a : StorageProvider) (row : List String × List (String × Bool)) : Prop :=
  match a.callee? with
  | some k => k ∈ row.1
  | none => StorageProvider.key r.name a ∈ row.2

private def Recorded (r : Record) (a : StorageProvider) (n : String) (t : StorageUses) :=
  ∃ row, t[n]? = some row ∧ Carries r a row

/-- A call in the selected graph whose target has no authored frame. -/
def CallsInstance (p g : Checked) (caller callee : String) : Prop :=
  p.proceduresByName.contains callee = false ∧
    ∃ q ∈ g.procs, q.decl.name = caller ∧ callee ∈ calls q

private def collect (p : Checked) (uses : StorageUses) (q : CheckedProc) : Dependencies.Row (List String) :=
  let closed := fun n => !p.proceduresByName.contains n
  let n := q.decl.name
  ⟨n,(calls q).filter closed,if closed n && uses.contains n then [n] else []⟩

private theorem selected {p g : Checked} {q : CheckedProc} {uses : StorageUses}
    (source : q ∈ g.procs) (seen : uses.contains q.decl.name)
    (path : Dependencies.Inherits (CallsInstance p g) (· = q.decl.name) n)
    (closed : p.proceduresByName.contains q.decl.name = false) :
    q.decl.name ∈ (Dependencies.names.analyze g.procs (collect p uses)).getD n [] := by
  apply (Dependencies.strings.analyze _ _ _ _).mpr
  induction path with
  | own eq =>
    cases eq
    apply Dependencies.Inherits.own
    simp only [Dependencies.seeded]
    cases hit : Dependencies.stored Dependencies.names (g.procs.map (collect p uses)) q.decl.name with
    | none =>
      have no := List.find?_eq_none.mp hit (collect p uses q) (by simp [List.mem_map_of_mem source])
      simp [collect,closed,seen,Dependencies.names] at no
    | some row =>
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hit))
      have name : v.decl.name = q.decl.name := by
        have m := List.find?_some hit
        have := (Bool.and_eq_true_iff.mp m).1
        simpa [collect] using this
      simp [collect,name,closed,seen,Dependencies.strings]
  | call edge _ ih =>
    apply Dependencies.Inherits.call _ ih
    obtain ⟨hide,v,mem,rfl,called⟩ := edge
    exact ⟨collect p uses v,List.mem_map_of_mem mem,rfl,by simp [collect,called,hide]⟩

private theorem endpoint (path : Dependencies.Inherits (CallsInstance p g) (· = k) n) :
    n = k ∨ p.proceduresByName.contains k = false := by
  induction path with
  | own eq => exact .inl eq
  | call edge _ ih => exact .inr (ih.elim (· ▸ edge.1) id)

private def merge (t : StorageUses) (n : String) (children : List String)
    (order : (String × Bool) → (String × Bool) → Bool) :=
  let sites := (n :: children).filterMap (t[·]?)
  t.insert n ((sites.flatMap Prod.fst).eraseDups,(sites.flatMap Prod.snd).eraseDups.mergeSort order)

private theorem add (read : Recorded r a k t) (through : k ∈ n :: cs) :
    Recorded r a n (merge t n cs order) := by
  obtain ⟨row,stored,hook⟩ := read
  have m : row ∈ (n :: cs).filterMap (t[·]?) := List.mem_filterMap.mpr ⟨k,through,stored⟩
  refine ⟨_,Std.HashMap.getElem?_insert_self,?_⟩
  unfold Carries at hook ⊢
  cases action : a.callee? <;> simp only [action,List.mem_mergeSort,mem_eraseDups,List.mem_flatMap] at hook ⊢
  all_goals exact ⟨row,m,hook⟩

private theorem retain (read : Recorded r a k t) : Recorded r a k (merge t n cs order) := by
  by_cases same : n = k
  · subst k
    exact add read (by simp)
  simpa only [merge,Recorded,Std.HashMap.getElem?_insert,beq_iff_eq,same,↓reduceIte] using read

/-- A hook in the authored worker or in a selected instance reached by
    calls through other instances survives publication on the worker. -/
theorem records_hook {p g : Checked} {q : CheckedProc}
    (ran : storageUses p g = .ok table)
    (written : p.proceduresByName.contains n)
    (source : q ∈ g.procs)
    (unique : ∀ v ∈ g.procs, v.decl.name = q.decl.name → v = q)
    (path : Dependencies.Inherits (CallsInstance p g) (· = q.decl.name) n)
    (owns : Owns p.records (slots q) r a) :
    Carries r a (table.getD n ([],[])) := by
  cases policy : StorageProvider.required? p.records with
  | none =>
    have empty : required p.records (slots q) = .ok [] := by simp [required,policy]
    have := (required_iff empty).mpr owns
    simp at this
  | some select =>
    simp only [storageUses,policy] at ran
    obtain ⟨uses,scan,finish⟩ := Result.bind_ok ran
    have origin : Recorded r a q.decl.name uses := by
      apply keeps scan (fun _ => True) (Recorded r a q.decl.name) (· = q) ?_ trivial (.inr ⟨q,source,rfl⟩)
      intro v mv t advance _ run
      obtain ⟨providers,found,step⟩ := Result.bind_ok run
      by_cases names : v.decl.name = q.decl.name
      · obtain rfl := unique v mv names
        have e : required p.records (slots v) = .ok providers := by simpa [required,slots,policy] using found
        have mem := (required_iff e).mpr owns
        have full := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem mem)
        simp only [full,Bool.false_eq_true,↓reduceIte,pure_bind] at step
        cases step
        refine ⟨_,rfl,trivial,fun _ => ⟨_,Std.HashMap.getElem?_insert_self,?_⟩⟩
        cases action : a.callee?
        · simp only [Carries,action,List.mem_mergeSort,List.mem_filterMap]
          exact ⟨(r,a),mem,by simp [action]⟩
        · simp only [Carries,action,mem_eraseDups,List.mem_filterMap]
          exact ⟨(r,a),mem,action⟩
      have diff : v ≠ q := fun eq => names (congrArg (·.decl.name) eq)
      split at step <;> cases step <;> refine ⟨_,rfl,trivial,?_⟩
      all_goals simp [Recorded,Std.HashMap.getElem?_insert,names,diff]

    have seen : uses.contains q.decl.name := by
      obtain ⟨row,stored,_⟩ := origin
      simp [Std.HashMap.contains_eq_isSome_getElem?,stored]
    have result : Recorded r a n table := by
      split at finish
      · simp only [pure_bind,bind_pure,Std.HashMap.forIn_eq_forIn_toList] at finish
        apply keeps finish (Recorded r a q.decl.name) (Recorded r a n)
          (fun x => x.1 = n ∧ q.decl.name ∈ x.2) ?_ origin ?_
        · rintro ⟨v,cs⟩ _ t next ok step
          split at step
          · cases step
            refine ⟨t,rfl,ok,?_⟩
            rintro (old | ⟨same,_⟩)
            · exact old
            rename_i closed _
            change v = n at same
            simp only [same,written,Bool.not_true,Bool.false_eq_true] at closed
          · cases step
            refine ⟨_,rfl,retain ok,?_⟩
            rintro (old | ⟨same,tail⟩)
            · exact retain old
            change v = n at same
            exact same ▸ add ok (List.mem_cons_of_mem _ tail)
        rcases endpoint path with eq | closed
        · exact .inl (eq.symm ▸ origin)
        have m := selected source seen path closed
        rw [Std.HashMap.getD_eq_getD_getElem?] at m
        cases found : (Dependencies.names.analyze g.procs (collect p uses))[n]? with
        | none => simp [found] at m
        | some cs =>
          refine .inr ⟨(n,cs),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr found,rfl,?_⟩
          simpa [found] using m
      · cases finish
        rcases endpoint path with eq | closed
        · exact eq.symm ▸ origin
        rename_i missing
        exfalso
        apply missing
        apply List.any_eq_true.mpr
        exact ⟨q.decl.name,Std.HashMap.mem_keys.mpr seen,by simp [closed]⟩
    obtain ⟨row,stored,hook⟩ := result
    simpa [Std.HashMap.getD_eq_getD_getElem?,stored] using hook

/-- Each recorded application can contribute a cleanup callee or a native
    storage key even when the authored member has no such local slot. -/
theorem published_hook (desc : Publication.Describes p g deps hidden src body refuses needs m)
    (written : p.proceduresByName.contains src.name)
    (member : q ∈ (callbackGraph g).procs)
    (unique : ∀ v ∈ (callbackGraph g).procs, v.decl.name = q.decl.name → v = q)
    (path : Dependencies.Inherits (CallsInstance p (callbackGraph g)) (· = q.decl.name) src.name)
    (owns : Owns p.records (slots q) r a) : Carries r a (m.calls,m.storage) := by
  obtain ⟨t,read,edge,hooks,_⟩ := desc.calls
  have h := records_hook read written member unique path owns
  cases action : a.callee? <;> simp only [Carries,action,edge,hooks,List.mem_append] at h ⊢
  · exact h
  · exact .inr h

end ViveProofs.Packages.Storage
