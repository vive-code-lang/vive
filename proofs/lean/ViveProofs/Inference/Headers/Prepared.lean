-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Register

/-! Every successful preparation gives the authored signature to each
    declaration and fills external names from the supplied environment.
    The last authored spelling supplies its row. Preparation starts with
    an empty frame, so the allocation bounds follow from construction. -/

namespace ViveProofs.Inference.Headers

open Vive.Surface Vive.Surface.Elaboration
open Unification

def authored (work : List Work) (key : String) := work.reverse.find? (·.decl.name.text == key)

def planned (work : Array Work) (env : TypeEnv) : Index := fun name =>
  ((authored work.toList name).map (source env)).or (env.signatures[name]?.map imported)

private theorem authored_fold (xs : List Work) (idx : Index) (env : TypeEnv) (key : String) :
    (xs.foldl (write env) idx) key = ((authored xs key).map (source env)).or (idx key) := by
  induction xs generalizing idx with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    unfold authored
    rw [List.reverse_cons, List.find?_append]
    cases xs.reverse.find? (·.decl.name.text == key) <;>
      by_cases eq : x.decl.name.text = key <;> simp [write, insert, eq]

private theorem supplied_fold (xs : List External) (idx : Index) (env : TypeEnv) (key : String) :
    (xs.foldl (supply env) idx) key = (idx key).or ((xs.find? (·.1 == key)).map (fun x => imported x.2)) := by
  induction xs generalizing idx with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    by_cases eq : x.1 = key <;> simp [supply, List.find?_cons, eq, Option.or_assoc]

private theorem import_find (env : TypeEnv) (key : String) :
    ((env.signatures.toList.find? (·.1 == key)).map (fun x => imported x.2)) = env.signatures[key]?.map imported := by
  cases found : env.signatures.toList.find? (·.1 == key) with
  | none =>
    cases e : env.signatures[key]? with
    | none => rfl
    | some sig =>
      have mem := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr e
      exact ((List.find?_eq_none.mp found) (key, sig) mem (by simp)).elim
  | some pair =>
    obtain ⟨name, sig⟩ := pair
    rw [(Std.HashMap.find?_toList_eq_some_iff_getKey?_eq_some_and_getElem?_eq_some.mp found).2]
    rfl

def initialTags (env : TypeEnv) :=
  env.sums.fold (fun s _ rows => rows.foldl (fun s row => s.insert row.1) s) (Std.HashSet.ofList ["Ok", "Err"])

def start (env : TypeEnv) (externalNames : Std.HashSet String) (templates : Std.HashMap String NumericTemplate) :
    Problem := {env, externalNames, templates, tags := initialTags env}

theorem prepared (ok : prepare work env ext templates = .ok checker) :
    Records (start env ext templates) checker.problem (planned work env) := by
  unfold prepare at ok
  obtain ⟨⟨_, q⟩, read, result⟩ := Vive.Core.Result.bind_ok ok
  cases Except.ok.inj result
  have h := registered work (q := start env ext templates) (blank empty_frame rfl) (ViveProofs.Parser.finish_iff.mp read)
  refine ⟨h.catalog, h.same, ?_⟩
  change index q = _
  rw [h.rows]
  funext key
  simp only [supplied_fold, authored_fold, import_find]
  simp [start, index, planned]

def UniqueNames (work : Array Work) :=
  ∀ a ∈ work, ∀ b ∈ work, a.decl.name.text = b.decl.name.text → a = b

theorem authored_name (unique : UniqueNames work) (mem : w ∈ work) :
    authored work.toList w.decl.name.text = some w := by
  unfold authored
  cases found : work.toList.reverse.find? (·.decl.name.text == w.decl.name.text) with
  | none => exact ((List.find?_eq_none.mp found) w (by simpa using mem) (by simp)).elim
  | some x =>
    have eq : x.decl.name.text = w.decl.name.text := by simpa using List.find?_some found
    rw [unique x (by simpa using List.mem_of_find?_eq_some found) w mem eq]

theorem prepared_row (ok : prepare work env ext templates = .ok checker)
    (unique : UniqueNames work) (mem : w ∈ work) :
    ∃ sig, checker.problem.signatures[w.decl.name.text]? = some sig ∧ layout checker.problem.store sig = source env w := by
  have h := congrFun (prepared ok).rows w.decl.name.text
  simp only [planned, authored_name unique mem, Option.map_some, Option.some_or, index] at h
  exact Option.map_eq_some.mp h

theorem planned_same (unique : UniqueNames work) (mem : ∀ w, w ∈ work ↔ w ∈ other) (env : TypeEnv) :
    planned work env = planned other env := by
  have unique' : UniqueNames other := by simpa only [UniqueNames, ← mem] using unique
  funext k
  unfold planned
  have eq : authored work.toList k = authored other.toList k := by
    cases found : authored work.toList k with
    | none =>
      apply Eq.symm
      unfold authored at *
      rw [List.find?_eq_none] at found ⊢
      intro w h
      apply found w
      simpa [mem] using h
    | some w =>
      have matchKey : w.decl.name.text = k := by simpa using List.find?_some found
      have inWork : w ∈ work := by simpa using List.mem_of_find?_eq_some found
      rw [← matchKey, authored_name unique' ((mem w).mp inWork)]
  rw [eq]

end ViveProofs.Inference.Headers
