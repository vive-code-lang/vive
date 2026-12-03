-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Catalog
import ViveProofs.Inference.Traversal

/-! Source signatures are allocated in declaration order. Imported
    signatures fill the names that the source did not supply. This
    pass records exact header layouts in the elaborator’s store. -/

namespace ViveProofs.Inference.Headers

open Vive.Surface Vive.Surface.Elaboration
open Unification

open ViveProofs.Parser (Reads reads_bind)
open Traversal

def write (env : TypeEnv) (before : Index) (w : Work) := insert before w.decl.name.text (source env w)
abbrev External := String × FunctionType

def supply (_env : TypeEnv) (before : Index) (item : External) : Index :=
  fun key => (before key).or (if item.1 = key then some (imported item.2) else none)

private theorem Records.added {q z : Problem} (h : Catalog q) (slots : Assigned q.store plan sig z.store)
    (state : StoreOnly q z) (key : String) :
    Records q {z with signatures := z.signatures.insert key sig} (insert (index q) key plan) := by
  have eq : {z with signatures := z.signatures.insert key sig} = put q key sig z.store := by
    have same := congrArg (fun s : Problem => {s with signatures := s.signatures.insert key sig}) state
    exact same
  rw [eq]
  exact Records.newRow h slots key

theorem registerWork_ok (start : Catalog q) (read : Reads (registerWork w) q () z) :
    Records q z (write q.env (index q) w) := by
  unfold registerWork at read
  obtain ⟨_, _, path, rest⟩ := (reads_bind ..).mp read
  cases path
  obtain ⟨_, _, header, put⟩ := (reads_bind ..).mp rest
  cases put
  obtain ⟨slots, same⟩ := formals_ok header
  have result := Records.added (start.changePath w.path) slots same w.decl.name.text
  exact ⟨result.catalog, result.same, result.rows⟩

private theorem supply_some (eq : p name = some h) : supply env p (name, f) = p := by
  funext k
  by_cases e : name = k
  · subst k
    simp [supply, eq]
  · simp [supply, e]

private theorem supply_none (eq : p name = none) : supply env p (name, f) = insert p name (imported f) := by
  funext k
  by_cases e : name = k
  · subst k
    simp [supply, eq, insert]
  · simp [supply, e, insert]

theorem registerImport_ok (start : Catalog q) (read : Reads (registerImport name f) q () z) :
    Records q z (supply q.env (index q) (name, f)) := by
  unfold registerImport at read
  obtain ⟨_, _, got, action⟩ := (reads_bind ..).mp read
  cases got
  simp only [Std.HashMap.contains_eq_isSome_getElem?] at action
  cases hit : q.signatures[name]? with
  | some existing =>
    simp only [hit, Option.isSome_some, ↓reduceIte] at action
    cases action
    rw [supply_some (show index q name = some (layout q.store existing) by simp [index, hit])]
    exact Records.refl start
  | none =>
    simp only [hit, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at action
    obtain ⟨_, _, header, put⟩ := (reads_bind ..).mp action
    cases put
    obtain ⟨slots, same⟩ := importedFormals_ok header
    rw [supply_none (show index q name = none by simp [index, hit])]
    exact Records.added start slots same _

private theorem series {action : α → Solve Unit} {change : TypeEnv → Index → α → Index}
    (step : ∀ {q z x}, Catalog q → Reads (action x) q () z → Records q z (change q.env (index q) x))
    (start : Catalog q) (run : Reads (sequence action xs) q () z) :
    Records q z (xs.foldl (change q.env) (index q)) := by
  induction xs generalizing q with
  | nil => cases run; exact .refl start
  | cons x xs ih =>
    obtain ⟨_, _, a, b⟩ := (reads_bind ..).mp run
    have one := step start a
    have two := ih one.catalog b
    rw [one.rows, one.env] at two
    exact one.then two

def registerItem (p : External) := registerImport p.1 p.2

private theorem register_series (work : Array Work) :
    registerSignatures work = (do
      let q ← get
      sequence registerWork work.toList
      sequence registerItem q.env.signatures.toList) := by
  unfold registerSignatures
  simp only [Std.HashMap.forIn_eq_forIn_toList, ← Array.forIn_toList]
  congr 1
  funext q
  change (do
    forIn work.toList () (fun a _ => do registerWork a; pure (ForInStep.yield ()))
    forIn q.env.signatures.toList () (fun x _ => do registerItem x; pure (ForInStep.yield ()))
    pure () : Solve Unit) = _
  rw [list_sequence, list_sequence]
  simp

theorem registered (work : Array Work) (h : Catalog q) (ok : Reads (registerSignatures work) q () z) :
    Records q z (q.env.signatures.toList.foldl (supply q.env) (work.toList.foldl (write q.env) (index q))) := by
  rw [register_series] at ok
  obtain ⟨_, _, got, rest⟩ := (reads_bind ..).mp ok
  cases got
  obtain ⟨_, _, decls, imports⟩ := (reads_bind ..).mp rest
  have one := series (action := registerWork) (change := write) registerWork_ok h decls
  have two := series (action := registerItem) (change := supply)
    (fun start run => registerImport_ok start run) one.catalog imports
  rw [one.rows, one.env] at two
  exact one.then two

end ViveProofs.Inference.Headers
