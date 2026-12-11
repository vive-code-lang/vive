-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Retained.Capture

/-! Both site-indexed and embedded frame lookup prefer a direct
    match. A generated worker retains one of the same input bodies,
    via the elaboration of its bound parent. -/
namespace ViveProofs.Parser.Layout.Retained
open Vive.Compiler.Correspondence
open Vive.Core (Result)
open Vive.Core.Result (bind_ok)

theorem named_entry {key : α → Option String} {entries : List (Result α)}
    (ok : (Vive.Analysis.NameIndex.firstResult key entries).get name = .ok (some value)) :
    .ok value ∈ entries ∧ key value = some name := by
  obtain ⟨item,seen,selected⟩ := (search _ _).mp ok
  obtain ⟨a,rfl,hit⟩ := bind_ok selected
  split at hit
  · rename_i named
    cases hit
    exact ⟨seen.member,by simpa using named⟩
  · cases hit

def Related (file proc name : String) (owner worker : Frame.Source) :=
  (owner.resolve name = some proc ∧ worker = owner) ∨ Helper file proc owner worker

theorem Related.body (h : Related file proc name owner worker) : worker.body = owner.body := by
  rcases h with ⟨_,rfl⟩ | helper
  · rfl
  · exact helper.body.1

theorem choose_origin (ok : (chooseFrame layouts file entries resolve scope).read target = .ok (some (.framed worker))) :
    ∃ sig raw owner, .ok (sig,raw) ∈ entries.toList ∧
      bindLayouts layouts file (instantiateFrame scope resolve target (sig,raw)) = .ok owner ∧
      Related file target.name sig.name owner worker := by
  unfold chooseFrame at ok
  dsimp only at ok
  obtain ⟨direct,scan,ok⟩ := bind_ok ok
  cases direct with
  | some item =>
    obtain ⟨owner,made,ok⟩ := bind_ok ok
    cases ok
    obtain ⟨mem,hit⟩ := named_entry scan
    exact ⟨item.1,item.2,_,mem,made,.inl ⟨by rw [(bound made).resolve]; exact hit,rfl⟩⟩
  | none =>
    obtain ⟨_,_,ok⟩ := bind_ok ok
    rw [Array.findSomeRevM?_eq_findSomeM?_reverse,←Array.findSomeM?_toList,Array.toList_reverse] at ok
    obtain ⟨item,seen,selected⟩ := (search _ _).mp ok
    obtain ⟨⟨sig,raw⟩,rfl,hit⟩ := bind_ok selected
    split at hit
    · obtain ⟨_,_,hit⟩ := bind_ok hit
      obtain ⟨owner,made,got⟩ := bind_ok hit
      obtain ⟨_,eq,helper⟩ := (lifted_iff.mp got).2
      cases eq
      exact ⟨sig,raw,owner,List.mem_reverse.mp seen.member,made,.inr helper⟩
    · cases hit

theorem Related.clean (h : Related file proc name owner worker) (absent : owner.slice? = none) :
    worker.slice? = none := by
  rcases h with ⟨_,rfl⟩ | helper
  · exact absent
  · cases helper; exact absent

theorem Related.parent (h : Related file proc name owner worker) (root : owner.enclosing = none) :
    (worker.enclosing.map Prod.fst).getD worker.declaration = owner.declaration := by
  rcases h with ⟨_,rfl⟩ | helper
  · simp [root]
  · simp [helper.body.2.1]

end ViveProofs.Parser.Layout.Retained
