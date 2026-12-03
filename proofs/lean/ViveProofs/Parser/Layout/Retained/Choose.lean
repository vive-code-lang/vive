-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Retained.Capture

/-! Both site-indexed and embedded frame lookup prefer a direct
    match. A generated worker retains one of the same input bodies,
    via the elaboration of its bound parent. -/
namespace ViveProofs.Parser.Layout.Retained
open Vive.Compiler.Correspondence
open Vive.Core (Result)
open Vive.Core.Result (bind_ok)

def next : ForInStep α → α
  | .done x | .yield x => x

theorem each {xs : List α} {f : α → β → Result (ForInStep β)} (run : forIn xs start f = .ok stop)
    (P : β → Prop) (initial : P start)
    (keep : ∀ x ∈ xs, ∀ s, P s → ∀ step, f x s = .ok step → P (next step)) : P stop := by
  induction xs generalizing start with
  | nil => cases run; exact initial
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨step,hit,run⟩ := bind_ok run
    have mid := keep x (by simp) start initial step hit
    cases step with
    | done v => cases run; exact mid
    | yield v => exact ih run mid (fun y h => keep y (List.mem_cons_of_mem _ h))

abbrev Reader (α : Type) := α → Result (Option (String × Frame.Source))

def Listed (fetch : Reader α) (entries : Array α) (name : String) (raw : Frame.Source) :=
  ∃ item ∈ entries.toList, fetch item = .ok (some (name,raw))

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

private def Returned (layouts : Thunk (Result Layouts)) (file proc : String)
    (entries : Array α) (fetch : Reader α) (out : Option (Option Authored)) :=
  ∀ worker, out = some (some (.framed worker)) → Recovered layouts file proc entries fetch worker

private def Inventory (layouts : Thunk (Result Layouts)) (file proc : String)
    (entries : Array α) (fetch : Reader α) (out : Option (Option Authored)) (scopes : List Frame.Source) :=
  Returned layouts file proc entries fetch out ∧ ∀ raw ∈ scopes, ∃ name, Listed fetch entries name raw

theorem choose_origin (ok : chooseFrame layouts file target entries fetch = .ok (some (.framed worker))) :
    Recovered layouts file target.name entries fetch worker := by
  unfold chooseFrame at ok
  obtain ⟨state,collect,ok⟩ := bind_ok ok
  have inventory : Inventory layouts file target.name entries fetch state.fst state.snd := by
    rw [←Array.forIn_toList] at collect
    refine each collect (fun r => Inventory layouts file target.name entries fetch r.fst r.snd)
      (by simp [Inventory,Returned]) ?_
    intro item mem prev kept step got
    obtain ⟨candidate,read,got⟩ := bind_ok got
    cases candidate with
    | none => cases got; exact ⟨by simp [Returned,next],kept.2⟩
    | some cand =>
      obtain ⟨name,raw⟩ := cand
      have listed : Listed fetch entries name raw := ⟨item,mem,read⟩
      dsimp only at got
      split at got
      · rename_i yes
        obtain ⟨owner,made,got⟩ := bind_ok got
        cases got
        refine ⟨?_,kept.2⟩
        intro s picked
        cases picked
        have same := (bound made).resolve
        exact ⟨name,raw,owner,listed,made,.inl ⟨by rw [same]; exact beq_iff_eq.mp yes,rfl⟩⟩
      · obtain ⟨_,_,got⟩ := bind_ok got
        split at got
        · cases got
          refine ⟨by simp [Returned,next],?_⟩
          intro s seen
          rcases List.mem_cons.mp seen with rfl | m
          · exact ⟨name,listed⟩
          · exact kept.2 _ m
        · cases got; exact ⟨by simp [Returned,next],kept.2⟩
  dsimp only at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_ok ok
    obtain ⟨raw,seen,ok⟩ := (search _ _).mp ok
    obtain ⟨owner,made,hit⟩ := bind_ok ok
    obtain ⟨_,eq,helper⟩ := (lifted_iff.mp hit).2
    cases eq
    obtain ⟨name,listed⟩ := inventory.2 _ seen.member
    exact ⟨name,raw,owner,listed,made,.inr helper⟩
  · rename_i value found
    cases ok
    exact inventory.1 _ found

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
