-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Children.Typed
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Projection
import ViveProofs.CoreSyntax.Ebnf.Edges

/-! Source roles for child calls and pairs of parallel workers.
    A checked set of grants links their shapes to the live C0 rules. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Grammar (Rule Rules Supplies)
open Grammar.Rule (literal token ref many optional)
local infixr:60 " ⋅ " => Rule.seq
namespace Forms

abbrev call := ref "storage-call"
abbrev target := ref "storage-target"
abbrev item := ref "storage-operand"
abbrev index := ref "storage-index"
abbrev label := token "LABEL"
abbrev child := ref "storage-child"
abbrev workers := ref "storage-workers"

def single := Rule.alt (literal "split.call") (literal "edit.call")
def task := single ⋅ target ⋅ token "NAME" ⋅ index ⋅ many item
def ranges := literal "ranges.call" ⋅ target ⋅ token "NAME" ⋅ index ⋅ index ⋅ index ⋅ index ⋅ many item
def exits := label ⋅ label ⋅ label ⋅ label ⋅ label
def pair := literal "parallel" ⋅ target ⋅ many item ⋅ literal "|" ⋅ target ⋅ many item ⋅ literal "->" ⋅ exits

def requirements : Rules := [
  ("storage-target",token "GENERIC-NAME"),("storage-child",task),("storage-child",ranges),
  ("storage-call",child ⋅ edges),("storage-workers",pair),("storage-call",workers)]

structure Linked (g : Rules) : Prop where
  rules : Supplies g requirements
  index : Schema g
  edge : Ebnf.Edges g

def link (g : Rules) : Except String (PLift (Linked g)) := do
  let forms ← Grammar.supply g requirements
  if i : Schema g ∧ Ebnf.Edges g then return ⟨forms.down,i.1,i.2⟩
  else throw "storage index or edge rule differs"

theorem Linked.target (h : Linked g) (parse_ : Types.NameArgs word n args) : Written g target [word] :=
  (Written.generic (.inl ⟨n,args,parse_⟩)).grant (h.rules _ _ (by simp [requirements]))

theorem Linked.idx (h : Linked g) (ok : Index w) : Written g Forms.index [w] :=
  Written.one ((index_iff h.index).mpr ⟨w,rfl,ok⟩)

def Inputs (g : Rules) (args : List String) := ∀ w ∈ args, Packed g item w

theorem Inputs.written (args : Inputs g ws) : Written g (many item) ws := by
  apply Written.many
  intro w m
  obtain ⟨ts,rule,spell⟩ := args w m
  exact ⟨[ts],.cons (.inl spell.symm) .nil,by simpa using rule⟩

private theorem copied (h : Accepts g r ws) : Written g r ws := by
  have ok (words : List String) : Types.Each Spells words (words.map (fun s => [s])) := by
    induction words with
    | nil => exact .nil
    | cons x xs ih => exact .cons (.inl (pack_one x)) ih
  exact ⟨_,ok ws,by change Accepts g r (ws.flatMap fun s => [s]); simpa using h⟩

def Suffix (ws : List String) := ws = [] ∨ ∃ e, Vive.Core.Check.Continuation.parse ws = .ok e ∧ Ebnf.Named true e

theorem Suffix.written (edge : Ebnf.Edges g) (s : Suffix ws) : Written g StorageCall.edges ws := by
  rcases s with rfl|read
  · exact .absent
  · exact (copied ((edges_iff edge).mpr read)).present

end Forms

end ViveProofs.CoreSyntax.Ebnf.StorageCall
