-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Nested
import ViveProofs.Effects.Link.Bodies

namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency
open Effects.Link (Published Renaming)
open Scope (Within Encloses)

namespace Location
open ViveProofs.Surface.Rewrite

theorem index {i : Nat} (paired : Paired rel xs ys) (source : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ rel x y := by
  obtain ⟨a,rfl⟩ := Array.getElem?_eq_some_iff.mp source
  have b := paired.1 ▸ a
  exact ⟨_,Array.getElem?_eq_getElem b,paired.2 i a b⟩

theorem forward (has : Encloses group body st) (same : Statement p st checked) :
    ∃ mapped, Encloses group mapped checked ∧ Block p body mapped := by
  induction has generalizing checked with
  | here =>
    cases same with
    | taskScope size body => exact ⟨_,.here,size,body⟩
  | under sub mem _ ih =>
    obtain ⟨ys,inside,block⟩ := same.nested.mem_left sub
    obtain ⟨child,hit,rel⟩ := Paired.mem_left block mem
    obtain ⟨mapped,path,body⟩ := ih rel
    exact ⟨mapped,.under inside hit path,body⟩
  | task mem _ ih =>
    cases same with
    | taskScope size blocks =>
      obtain ⟨child,hit,rel⟩ := Paired.mem_left ⟨size,blocks⟩ mem
      obtain ⟨mapped,path,body⟩ := ih rel
      exact ⟨mapped,.task hit path,body⟩

theorem backward (has : Encloses group mapped checked) (same : Statement p st checked) :
    ∃ body, Encloses group body st ∧ Block p body mapped := by
  induction has generalizing st with
  | here =>
    cases same with
    | taskScope size body => exact ⟨_,.here,size,body⟩
  | under sub mem _ ih =>
    obtain ⟨ys,inside,block⟩ := same.nested.mem_right sub
    obtain ⟨child,hit,rel⟩ := Paired.mem_right block mem
    obtain ⟨raw,path,body⟩ := ih rel
    exact ⟨raw,.under inside hit path,body⟩
  | task mem _ ih =>
    cases same with
    | taskScope size blocks =>
      obtain ⟨child,hit,rel⟩ := Paired.mem_right ⟨size,blocks⟩ mem
      obtain ⟨raw,path,body⟩ := ih rel
      exact ⟨raw,.task hit path,body⟩

/-- Renaming preserves the group token of each nested scope and
    applies the same module resolver to its complete statement body. -/
theorem scopes (pair : Renaming g provider opts unit fn xs ys) :
    Within ys group mapped ↔ ∃ raw, Within xs group raw ∧ Renaming g provider opts unit fn raw mapped := by
  obtain ⟨units,run,same⟩ := pair
  constructor
  · rintro ⟨st,mem,site⟩
    obtain ⟨_,member,rel⟩ := Paired.mem_right same mem
    obtain ⟨raw,loc,body⟩ := backward site rel
    exact ⟨raw,⟨_,member,loc⟩,units,run,body⟩
  · rintro ⟨raw,⟨st,mem,site⟩,body⟩
    obtain ⟨_,hit,rel⟩ := Paired.mem_left same mem
    obtain ⟨ys,where_,same⟩ := forward site rel
    have mapped : Renaming g provider opts unit fn raw ys := ⟨units,run,same⟩
    exact ⟨_,hit,mapped.unique body ▸ where_⟩

end Location

theorem source_body (h : Published g provider opts unit d f m row fn) (body : f.body = .statements xs) :
    ∃ ys, checkedStatements row = some ys ∧ Renaming g provider opts unit f xs ys := by
  obtain ⟨ys,checked,same⟩ := h.statements body
  exact ⟨ys,by simp [checkedStatements,functionDecl,h.value,checked],same⟩

def Located (row : CheckedFunction) (i : Nat) (site : Site) (group : Token) (raw : Array Stmt) :=
  ∃ ys st, checkedStatements row = some ys ∧ ys[i]? = some st ∧ st.site = site ∧ Encloses group raw st

/-- At the original enclosing statement index and site, the emitted
    function contains the same task group with its resolved body. -/
theorem source_location {i : Nat} (h : Published g provider opts u d f m row fn) (body : f.body = .statements xs)
    (index : xs[i]? = some st) (at_ : Encloses group raw st) :
    ∃ mapped, Located row i st.site group mapped ∧ Renaming g provider opts u f raw mapped := by
  obtain ⟨ys,ok,units,run,steps⟩ := source_body h body
  obtain ⟨stmt,hit,rel⟩ := Location.index steps index
  obtain ⟨mapped,loc,same⟩ := Location.forward at_ rel
  exact ⟨mapped,⟨ys,stmt,ok,hit,(rel.site (Effects.Link.engine_sites _ _ _)).symm,loc⟩,units,run,same⟩

theorem source_group (h : Published g provider opts u d f m row fn) (body : f.body = .statements xs)
    (site : Within xs group raw) :
    ∃ checked mapped, checkedStatements row = some checked ∧ Within checked group mapped ∧
      Renaming g provider opts u f raw mapped := by
  obtain ⟨st,mem,has⟩ := site
  obtain ⟨_,index⟩ := Array.mem_iff_getElem?.mp mem
  obtain ⟨mapped,⟨xs',stmt,check,hit,_,loc⟩,same⟩ := source_location h body index has
  exact ⟨xs',mapped,check,⟨stmt,Array.mem_of_getElem? hit,loc⟩,same⟩

end ViveProofs.Scheduling.Workers
