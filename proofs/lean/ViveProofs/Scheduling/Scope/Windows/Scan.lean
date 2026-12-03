-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Windows.Extent
import ViveProofs.Scheduling.Scope.Nested

namespace ViveProofs.Scheduling.Scope.Windows
open Vive.Surface Vive.Surface.Concurrency

open Effects.Generation (subblocks)

private theorem scopes_step (st : Stmt) : (group,body) ∈ scopes st ↔
    st = .taskScope group body ∨ ∃ xs ∈ regions st, ∃ child ∈ xs, (group,body) ∈ scopes child := by
  conv => lhs; rw [scopes.eq_def]
  cases st <;> simp [regions,subblocks,eq_comm,or_and_right,exists_or]
  constructor
  · rintro ⟨tag,fields,xs,arm,found⟩; exact ⟨xs,⟨tag,fields,arm⟩,found⟩
  · rintro ⟨xs,⟨tag,fields,arm⟩,found⟩; exact ⟨tag,fields,xs,arm,found⟩

private theorem descend (h : xs ∈ subblocks st) : xs ∈ regions st := by
  cases st <;> simp_all [regions,subblocks]

theorem located (h : Encloses group body st) : (group,body) ∈ scopes st := by
  induction h with
  | here => exact (scopes_step _).mpr (.inl rfl)
  | under sub hit _ ih => exact (scopes_step _).mpr (.inr ⟨_,descend sub,_,hit,ih⟩)
  | task hit _ ih => exact (scopes_step _).mpr (.inr ⟨_,by simp [regions],_,hit,ih⟩)

private abbrev Flags := MProd (Option Site) (Option Nat)

private def Marked (a b : Flags) :=
  (a.1.isSome → b.1.isSome) ∧ (a.2.isSome → b.2.isSome)

private theorem Marked.refl (a) : Marked a a := ⟨id,id⟩
private theorem Marked.trans (h : Marked a b) (k : Marked b c) : Marked a c := ⟨k.1 ∘ h.1,k.2 ∘ h.2⟩

/-- The setup of a top-level scope ends just before its declaration.
    A nested scope includes the enclosing statement in the scan, so
    its other paths are checked for extent writes as well. -/
def cutoff (st : Stmt) (index : Nat) (group : Token) := if st.site.key == group.toSite.key then index else index+1

private def Visited (types : TypeEnv) (fn : CheckedFunction) (body : Array Stmt) (st : Stmt) (i : Nat)
    (scope_ : Token × Array Stmt) (markers : Flags) :=
  markers.1.isSome ∧ ∃ mode, checkScope types fn body (cutoff st i scope_.1) scope_.1 scope_.2 = .ok mode ∧
    (mode = true → markers.2.isSome)

private theorem Visited.grow (visit : Visited types fn body st i scope_ a) (h : Marked a b) :
    Visited types fn body st i scope_ b := by
  obtain ⟨first,mode,read,tag⟩ := visit
  exact ⟨h.1 first,mode,read,h.2 ∘ tag⟩

private def Searched (types : TypeEnv) (fn : CheckedFunction) (body : Array Stmt) (item : Stmt × Nat) (markers : Flags) :=
  ∀ p ∈ scopes item.1, Visited types fn body item.1 item.2 p markers

private theorem Searched.grow (visit : Searched types fn body pair a) (h : Marked a b) :
    Searched types fn body pair b := fun p mem => (visit p mem).grow h

@[simp] private theorem added (x : Option α) (y : α) : (x <|> some y).isSome := by cases x <;> rfl

private theorem examined (read : scanScopes types fn body = .ok (site,edit)) :
    ∀ z ∈ body.zipIdx, Searched types fn body z ⟨site,edit⟩ := by
  unfold scanScopes at read
  obtain ⟨⟨one,two⟩,walk,done_⟩ := Vive.Core.Result.bind_ok read
  cases done_
  refine (accumulates (claim := Searched types fn body) walk Marked.refl Marked.trans Searched.grow ?_).2
  rintro ⟨st,i⟩ ⟨a,b⟩ out ok
  obtain ⟨⟨first,last⟩,worker,done_⟩ := Vive.Core.Result.bind_ok ok
  cases done_
  refine ⟨_,rfl,accumulates (claim := Visited types fn body st i) worker Marked.refl Marked.trans Visited.grow ?_⟩
  rintro ⟨g,xs⟩ ⟨x,y⟩ out ok
  obtain ⟨mode,scope_,done_⟩ := Vive.Core.Result.bind_ok ok
  cases mode <;> cases done_
  all_goals refine ⟨_,rfl,by simp [Marked],by simp,_,scope_,by simp⟩

/-- Every lexical scope is checked by the parent scan, with its
    exact setup region. Mutable scopes set the parent's worklist mode. -/
theorem scan_scope {i : Nat} (read : scanScopes types fn body = .ok (first,edit))
    (index : body[i]? = some st) (member : Encloses group raw st) :
    first.isSome ∧ ∃ mode, checkScope types fn body (cutoff st i group) group raw = .ok mode ∧
      (mode = true → edit.isSome) :=
  examined read (st,i) (Array.mk_mem_zipIdx_iff_getElem?.mpr index) (group,raw) (located member)

end ViveProofs.Scheduling.Scope.Windows
