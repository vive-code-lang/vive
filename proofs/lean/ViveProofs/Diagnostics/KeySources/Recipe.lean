-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Keys.Generation

/-! The three structural traversal forms and the exact worker and helper transformations. -/
namespace ViveProofs.Diagnostics.KeySources
open Vive.Core

open Keys

abbrev Request := Kind × Ty

abbrev Naming := Kind → Ty → String

def spelling (k : Kind) (ty : Ty) :=
  if k == .hashRef then "structural_hash_pipeline" else k.name ++ "_" ++ ty.spelling

def target (name : Naming) (helper : String → String) (k : Kind) (ty : Ty) (callee : String) :=
  if k == .hashRef && callee == "fold_ref_word" then name .foldRef ty else helper callee

/-- The public worker of one selected recipe. Hashing adapts its
    borrowed parameter and redirects the template's folding call. -/
def worker (name : Naming) (helpers : String → String) (k : Kind) (ty : Ty) (src : Proc) :=
  let args := if k == .hashRef then src.args.modify 0 fun arg => {arg with ty := .ref ty} else src.args
  {src with name := name k ty, isPrivate := false, args, body := src.body.map (renameCall (target name helpers k ty))}

/-- A helper retains its signature under the generated symbol. -/
def helper (names : String → String) (src : Proc) :=
  {src with name := names src.name, isPrivate := false, body := src.body.map (renameCall names)}

theorem chosen (run : template lib which = .ok t) : lib.procs.find? (·.name == which) = some t.val := by
  unfold template at run
  split at run <;> try contradiction
  cases Except.ok.inj run
  assumption

theorem renamed {line : Line} (call : line.words = "call" :: callee :: operands) :
    renameCall symbols line = {line with content := .text ("call" :: symbols callee :: operands)} := by
  simp [renameCall,call]

theorem unchanged {line : Line} (other : line.words.head? ≠ some "call") : renameCall symbols line = line := by
  unfold renameCall
  split
  · rename_i name rest hit
    simp [hit] at other
  · rfl

/-- Each requested worker either realizes one structural traversal
    or uses the exact procedure found by name in the input library. -/
inductive Derived (library : Program) (records : List Record) (name : Naming) (helpers : String → String) :
    Request → Proc → Prop where
  | owned (kind read ty) (borrowed : kind.borrowed? = some read) :
      Derived library records name helpers (kind,ty) (Keys.owned kind read ty name)
  | integer (kind domain) :
      Derived library records name helpers (kind,.integer domain) (integerTraversal kind domain name)
  | record (kind sym ts) (found : records.find? (·.name == sym) = some r) :
      Derived library records name helpers (kind,.named sym ts) (recordTraversal kind r ts name)
  | template (kind ty) (found : library.procs.find? (·.name == spelling kind ty) = some d) :
      Derived library records name helpers (kind,ty) (worker name helpers kind ty d)

theorem Derived.name {r : Request} (d : Derived src rs symbol helpers r proc) :
    proc.name = symbol r.1 r.2 := by
  cases d with
  | template => rfl
  | owned => unfold Keys.owned; dsimp only [Id.run,pure,bind,Id.instMonad]; repeat' first | rfl | split
  | integer => unfold Keys.integerTraversal; dsimp only [Id.run,pure,bind,Id.instMonad]; repeat' first | rfl | split
  | record _ _ _ hit =>
    have sym := List.find?_some hit
    simp only [beq_iff_eq] at sym
    unfold Keys.recordTraversal
    rw [←sym]
    dsimp only [Id.run,pure,bind,Id.instMonad]
    repeat' first | rfl | split

end ViveProofs.Diagnostics.KeySources
