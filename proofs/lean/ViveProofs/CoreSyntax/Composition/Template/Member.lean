-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Template.Symbols
import ViveProofs.CoreSyntax.Composition.Template.Copies

/-! Nested physical intervals use the maintained Core storage
    productions with the parameters bound by the original header.
    Each logical stretch derives the Surface declarations on the
    deindented source. These checks precede substitution. -/
namespace ViveProofs.CoreSyntax.Composition.Template
open Grammar (Rules Rule Derives Vocabulary)
open Vive.Surface.Frame (StaticBlock ExpandedRow)
open Grammar (Closed Sentence)

/-- A physical layout entry is written as one word, `tag:codec`.
    Both its template and each instantiated row derive the three terminals. -/
private def terminals : List String → List String
  | "layouts" :: name :: entries =>
    ["layouts",name] ++ entries.flatMap (fun w => (w.splitOn ":").intersperse ":")
  | ws => ws

def stream (lines : List String) :=
  (active false lines).flatMap (fun line => terminals (words false line) ++ ["\n"])

def rule (p : Part) : Option String :=
  match words false p.head with
  | "table"::_ | "private"::"table"::_ => some "storage-table"
  | "map"::_ | "private"::"map"::_ => some "storage-map"
  | "layouts"::_ => some "storage-layouts"
  | "bind"::_ => some "storage-binding"
  | _ => none

def Member (sg cg : Rules) (path : String) (b : StaticBlock) (p : Part) :=
  match rule p with
  | some name => Derives cg (symbolic sg cg b.family.names) (.ref name) (stream p.source)
  | none => active false p.source = [] ∨ Sentence sg "logical-program" path p.text .logical

def member (c : Closed sg) (cg path b p) : Decidable (Member sg cg path b p) := by
  letI := sentence c "logical-program" path p.text .logical
  unfold Member
  split <;> infer_instance

def Storage (b : StaticBlock) := ∃ p ∈ parts b, (rule p).isSome

instance : Decidable (Storage b) := by unfold Storage; infer_instance

def Payload (sg cg : Rules) (path : String) (b : StaticBlock) :=
  Storage b ∧ ∀ p ∈ parts b, Member sg cg path b p

def payload (c : Closed sg) (cg path b) : Decidable (Payload sg cg path b) :=
  letI : DecidablePred (Member sg cg path b) := member c cg path b
  inferInstanceAs (Decidable (Storage b ∧ ∀ p ∈ parts b, Member sg cg path b p))

theorem Payload.storage {i : Nat} (h : Payload sg cg path b) (here : (parts b)[i]? = some p) (physical : rule p = some name) :
    Derives cg (symbolic sg cg b.family.names) (.ref name) (stream p.source) := by
  simpa [Member,physical] using h.2 p (List.mem_of_getElem? here)

end ViveProofs.CoreSyntax.Composition.Template
