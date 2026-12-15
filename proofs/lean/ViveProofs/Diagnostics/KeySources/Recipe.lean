-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Keys.Generation

/-! The structural traversal forms and the exact worker transformations. -/
namespace ViveProofs.Diagnostics.KeySources
open Vive.Core

open Keys

abbrev Request := Kind × Ty

abbrev Naming := Kind → Ty → String

def spelling (k : Kind) (ty : Ty) := k.name ++ "_" ++ ty.spelling

def worker (symbol : String) (src : Proc) :=
  {src with name := symbol, isPrivate := false}

def supplied (input : LibrarySource) : Program := input.get.toOption.getD {}

theorem chosen (run : template input which = .ok t) :
    (supplied input).procs.find? (·.name == which) = some t := by
  unfold template at run
  obtain ⟨lib,read,found⟩ := Result.bind_ok run
  split at found <;> try contradiction
  cases Except.ok.inj found
  simp only [supplied,read,Except.toOption,Option.getD_some]
  assumption

/-- Each requested worker either realizes one structural traversal
    or uses the exact procedure found by name in the input library. -/
inductive Derived (library : Program) (records : List Record) (name : Naming) :
    Request → Proc → Prop where
  | owned (kind read ty) (borrowed : kind.borrowed? ty = some read) :
      Derived library records name (kind,ty) (Keys.owned kind read ty name)
  | pipeline (ty) : Derived library records name (.hashRef,ty) (Keys.pipeline ty name)
  | integer (kind ty) (leaf : integerLeaf ty) :
      Derived library records name (kind,ty) (integerTraversal kind ty name)
  | record (kind sym ts) (found : records.find? (·.name == sym) = some r) :
      Derived library records name (kind,.named sym ts) (recordTraversal kind r ts name)
  | template (kind ty) (found : library.procs.find? (·.name == spelling kind ty) = some d) :
      Derived library records name (kind,ty) (worker (name kind ty) d)

theorem Derived.name {r : Request} (d : Derived src rs symbol r proc) :
    proc.name = symbol r.1 r.2 := by
  cases d with
  | template | owned | integer | pipeline => rfl
  | record _ _ _ hit =>
    have sym := List.find?_some hit
    simp only [beq_iff_eq] at sym
    rw [←sym]
    rfl

end ViveProofs.Diagnostics.KeySources
