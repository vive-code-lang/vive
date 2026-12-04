-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Template.Origin
import ViveProofs.CoreSyntax.Composition.Assembly

/-! The fragment and static headers use the Surface grammar. Their
    indented payloads contain assembly members and physical frame
    fields, tables or maps together with logical declarations. -/
namespace ViveProofs.CoreSyntax.Composition
open Grammar (Closed Rules Sentence)
open Ebnf (Accepts)

def FrameRows (cg : Rules) (n : String) (fs : List String) (xs : List String) :=
  Accepts cg (.ref "frame") (Ebnf.FrameRules.text n fs (xs.map (words false)))

def FrameBlock (cg : Rules) : List String → Prop
  | [] => False
  | hd::xs => match words false hd with
    | "frame"::n::fs => Ended false xs (FrameRows cg n fs)
    | _ => False

instance : Decidable (FrameBlock cg xs) := by
  unfold FrameBlock
  split
  · infer_instance
  · split
    · apply ended; exact fun _ => inferInstanceAs (Decidable (Accepts _ _ _))
    · infer_instance

def Static (sg cg : Rules) (path hd : String) (xs : List String) :=
  (Sentence sg "static-header" path hd .mixed ∧ Indented (active false xs) ∧ FrameBlock cg (active false xs)) ∨
    Template.Static sg cg path hd xs

def static_ (c : Closed sg) (cg : Rules) (path hd xs) : Decidable (Static sg cg path hd xs) :=
  letI := sentence c "static-header" path hd .mixed
  letI := Template.static_ c cg path hd xs
  inferInstanceAs (Decidable ((_ ∧ _ ∧ _) ∨ _))

def Fragment (sg cg : Rules) (path hd : String) (xs : List String) :=
  Sentence sg "fragment-header" path hd .mixed ∧ Indented (active true xs) ∧
    active true xs ≠ [] ∧ ∀ v ∈ active true xs, Item sg cg path v

def fragment (c : Closed sg) (cg : Rules) (path hd xs) : Decidable (Fragment sg cg path hd xs) :=
  letI := sentence c "fragment-header" path hd .mixed
  letI : DecidablePred (Item sg cg path) := item c cg path
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ ∀ v ∈ _, Item sg cg path v))

end ViveProofs.CoreSyntax.Composition
