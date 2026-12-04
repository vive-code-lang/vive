-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Environment.Declarations.Steps

/-! Projection of the compiler's ordered declaration folds
    onto the entries that affect the value type environment. -/
namespace ViveProofs.Effects.Environment.Declarations
open Vive.Surface
open Vive.Core.Result (bind_ok)

private theorem reads {op : α → β → Except String α} {select : β → Option γ} {keep : α → δ} {plan : δ → γ → δ}
    (law : ∀ e d out, op e d = .ok out → keep out = step plan (keep e) (select d))
    {xs : Array β} (ok : xs.foldlM op init = .ok out) : keep out = (xs.toList.filterMap select).foldl plan (keep init) := by
  rw [←Array.foldlM_toList] at ok
  generalize xs.toList = rows at ok ⊢
  induction rows generalizing init with
  | nil => cases ok; rfl
  | cons d rows ih =>
    obtain ⟨e,hit,tail⟩ := bind_ok ok
    rw [ih tail,law _ _ _ hit]
    cases eq : select d <;> simp [step,eq]

private theorem extracts {op : α → β → α} {select : β → Option γ} {keep : α → δ} {plan : δ → γ → δ}
    (law : ∀ e d, keep (op e d) = step plan (keep e) (select d)) (xs : Array β) (env : α) :
    keep (xs.foldl op env) = (xs.toList.filterMap select).foldl plan (keep env) := by
  rw [←Array.foldl_toList]
  induction xs.toList generalizing env with
  | nil => rfl
  | cons d rows ih =>
    rw [List.foldl_cons,ih,law]
    cases eq : select d <;> simp [step,eq]

abbrev Units := Array (String × ParsedModule)

def initial (us : Units) (imports : TypeEnv) :=
  us.foldl (fun e u => u.2.declarations.foldl Elaboration.Environment.declare e) imports

theorem entering (us : Units) (env : TypeEnv) : erase (initial us env) = (groups us).foldl announce (erase env) := by
  unfold groups
  rw [←List.filterMap_eq_map']
  exact extracts (plan := announce) (select := fun u => some (group u)) (fun s u => extracts announces u.2.declarations s) us env

theorem prepares (ok : Elaboration.Environment.prepare e u = .ok out) : erase out = fill (erase e) (group u) := by
  rcases u with ⟨path,m⟩
  obtain ⟨mid,left,right⟩ := bind_ok ok
  rw [reads (op := Elaboration.Environment.register path) (fun _ _ _ => registers) right,
    reads (op := Elaboration.Environment.admitFrame path) (fun _ _ _ => framed) left]
  rfl

theorem loaded {us : Units} (ok : us.foldlM Elaboration.Environment.prepare (initial us env) = .ok out) :
    erase out = populate env (groups us) := by
  rw [populate,←entering]
  unfold groups
  rw [←List.filterMap_eq_map']
  exact reads (plan := fill) (select := fun u => some (group u)) (fun _ _ _ => prepares) ok

end ViveProofs.Effects.Environment.Declarations
