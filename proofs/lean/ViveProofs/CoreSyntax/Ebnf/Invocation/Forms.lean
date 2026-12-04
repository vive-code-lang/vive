-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Cut
import ViveProofs.CoreSyntax.Ebnf.Edges
import ViveProofs.CoreSyntax.Ebnf.Restricted

/-! Physical call forms in the ordinary Core grammar. A cut
    can occupy several words, and each frame reference or
    grant retains its own packed spelling. -/
namespace ViveProofs.CoreSyntax.Ebnf.Invocation
open Grammar (Rule Rules Supplies)
open Grammar.Rule (token ref literal)
open Vive.Core.Check (Continuation)
open Header (Name)
local infixr:60 " ⋅ " => Rule.seq

abbrev name := token "NAME"
def opcode := Rule.alt (literal "call") (.alt (literal "call.isolated") Restricted.form)
def operands := Rule.optional (Rule.optional (literal "with") ⋅ ref "cut")
def targets := name ⋅ Rule.many name
def edges := Rule.optional (ref "edges")
def direct := opcode ⋅ name ⋅ operands ⋅ edges
def tail := literal "tail" ⋅ name ⋅ operands
def fork := literal "fork" ⋅ name ⋅ name ⋅ literal "with" ⋅ ref "cut" ⋅ literal "->" ⋅ name ⋅ name
def dispatch := literal "dispatch" ⋅ name ⋅ literal "in" ⋅ targets ⋅ literal "with" ⋅ ref "cut" ⋅
  literal "->" ⋅ name ⋅ name ⋅ Rule.optional name
def taildispatch := literal "taildispatch" ⋅ name ⋅ literal "in" ⋅ targets ⋅ literal "->" ⋅ name

def productions : Rules := [("instruction",direct),("instruction",tail),("instruction",fork),
  ("instruction",dispatch),("instruction",taildispatch)]

structure Ruleset (g : Rules) : Prop where
  permit : PermitRule g
  cut : CutRule g
  frames : FrameRules g
  edges : Edges g
  forms : Supplies g productions

def Mode (op : String) := op = "call" ∨ op = "call.isolated" ∨ Restricted.Syntax op

def marker (explicit : Bool) := if explicit then ["with"] else []

def Inputs (ws : List String) := ws = [] ∨ ∃ explicit cut, ws = marker explicit ++ cut ∧ CutRule.Syntax cut

def Destinations (e : Continuation) := e = .next ∨ Named true e

def Targets (ws : List String) := ws ≠ [] ∧ ∀ w ∈ ws, Name w

def Fallback (s : Option String) := ∀ name, s = some name → Name name

inductive Form : List String → Prop where
  | invoke (mode : Mode op) (callee : Name f) (inputs : Inputs args) (to_ : Destinations e) :
      Form (op :: f :: (args ++ e.words))
  | tail (callee : Name f) (inputs : Inputs args) : Form ("tail" :: f :: args)
  | fork (l : Name left) (r : Name right) (cut : CutRule.Syntax args) (ok : Name y) (err : Name n) :
      Form ("fork" :: left :: right :: "with" :: (args ++ ["->",y,n]))
  | dispatch (tag : Name index) (arms : Targets ts) (cut : CutRule.Syntax args)
      (ok : Name y) (err : Name n) (other : Fallback miss) :
      Form ("dispatch" :: index :: "in" :: (ts ++ "with" :: (args ++ "->" :: y :: n :: miss.toList)))
  | taildispatch (tag : Name index) (arms : Targets ts) (err : Name miss) :
      Form ("taildispatch" :: index :: "in" :: (ts ++ ["->",miss]))

theorem opcode_iff (link : PermitRule g) : Packed g opcode op ↔ Mode op := by
  simp only [opcode,Packed.alt_iff,Packed.lit_iff,Restricted.syntax_iff link,Mode]

theorem markers_iff : Accepts g (.optional (.literal "with")) ts ↔ ∃ e, ts = marker e := by
  simp [optional,literal_iff,marker]

theorem destinations_iff (link : Edges g) : Accepts g edges ws ↔ ∃ e, ws = e.words ∧ Destinations e := by
  rw [edges,optional,edges_iff link]
  simp only [Call.continuation_iff,Destinations]
  constructor
  · rintro (rfl | ⟨e,rfl,ok⟩)
    · exact ⟨.next,rfl,.inl rfl⟩
    · exact ⟨e,rfl,.inr ok⟩
  · rintro ⟨_,rfl,rfl | ok⟩
    · exact .inl rfl
    · exact .inr ⟨_,rfl,ok⟩

theorem targets_iff : Accepts g targets ts ↔ Targets ts := by
  rw [targets,name_first]
  simp only [name,FrameRules.name_list,FrameRules.Ids,Targets]
  cases ts <;> simp [and_assoc]

theorem fallback_iff : Accepts g (.optional name) ts ↔ ∃ o, ts = o.toList ∧ Fallback o := by
  rw [optional,name_iff]
  constructor
  · rintro (rfl | ⟨n,rfl,p⟩)
    · exact ⟨none,rfl,by simp [Fallback]⟩
    · exact ⟨some n,rfl,by simpa [Fallback]⟩
  · rintro ⟨o,rfl,ok⟩
    cases o with
    | none => exact .inl rfl
    | some n => exact .inr ⟨_,rfl,ok n rfl⟩

end ViveProofs.CoreSyntax.Ebnf.Invocation
