-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Retained.Capture

/-! Both site-indexed and embedded frame lookup prefer a direct
    match. A generated worker retains one of the same input bodies,
    via the elaboration of its bound parent. -/
namespace ViveProofs.Parser.Layout.Retained
open Vive.Compiler.Correspondence
open Vive.Core (Result)
open Vive.Core.Result (bind_ok)

abbrev Reader (α : Type) := α → Result (String × Frame.Source)

def Listed (fetch : Reader α) (entries : Array α) (name : String) (raw : Frame.Source) :=
  ∃ item ∈ entries.toList, fetch item = .ok (name,raw)

def Related (file proc name : String) (owner worker : Frame.Source) :=
  (owner.resolve name = some proc ∧ worker = owner) ∨ Helper file proc owner worker

theorem Related.body (h : Related file proc name owner worker) : worker.body = owner.body := by
  rcases h with ⟨_,rfl⟩ | helper
  · rfl
  · exact helper.body.1

def Recovered (layouts : Thunk (Result Layouts)) (file proc : String)
    (entries : Array α) (fetch : Reader α) (worker : Frame.Source) :=
  ∃ name raw owner, Listed fetch entries name raw ∧ bindLayouts layouts file raw = .ok owner ∧
    Related file proc name owner worker

theorem choose_origin (ok : chooseFrame layouts file target entries fetch = .ok (some (.framed worker))) :
    Recovered layouts file target.name entries fetch worker := by
  unfold chooseFrame at ok
  obtain ⟨direct,scan,ok⟩ := bind_ok ok
  cases direct with
  | some raw =>
    obtain ⟨owner,made,ok⟩ := bind_ok ok
    cases ok
    rw [←Array.findSomeM?_toList] at scan
    obtain ⟨item,seen,hit⟩ := (search _ _).mp scan
    obtain ⟨⟨n,s⟩,read,hit⟩ := bind_ok hit
    dsimp only at hit
    split at hit
    · rename_i named
      cases hit
      exact ⟨n,raw,_,⟨item,seen.member,read⟩,made,.inl ⟨by rw [(bound made).resolve]; simpa using named,rfl⟩⟩
    · cases hit
  | none =>
    obtain ⟨_,_,ok⟩ := bind_ok ok
    rw [Array.findSomeRevM?_eq_findSomeM?_reverse,←Array.findSomeM?_toList,Array.toList_reverse] at ok
    obtain ⟨item,seen,hit⟩ := (search _ _).mp ok
    obtain ⟨⟨name,raw⟩,read,hit⟩ := bind_ok hit
    dsimp only at hit
    split at hit
    · obtain ⟨_,_,hit⟩ := bind_ok hit
      obtain ⟨owner,made,got⟩ := bind_ok hit
      obtain ⟨_,eq,helper⟩ := (lifted_iff.mp got).2
      cases eq
      exact ⟨name,raw,owner,⟨item,List.mem_reverse.mp seen.member,read⟩,made,.inr helper⟩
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
