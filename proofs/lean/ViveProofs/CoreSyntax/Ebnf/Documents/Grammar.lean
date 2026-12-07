-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Imports
import ViveProofs.CoreSyntax.Ebnf.Ordinary.Tokens

/-! The body of an ordinary C0 document. Its import clauses form
    a prefix. Every remaining block derives from frame or procedure,
    in its original position. -/
namespace ViveProofs.CoreSyntax.Ebnf.Documents
open Grammar (Rules Rule)
open Grammar.Rule (ref)
open FrameRules (printed)

def declaration := Rule.alt (ref "frame") (ref "procedure")
def document := Rule.seq (.many (ref "import-line")) (.many declaration)
def Ruleset (g : Rules) := Imports.Ruleset g ∧ g.lookup "document" = some document

instance : Decidable (Ruleset g) := by unfold Ruleset; infer_instance

def Block (g : Rules) (ws : List String) := Accepts g (ref "frame") ws ∨ Accepts g (ref "procedure") ws

def Contents (g : Rules) (ts : List String) :=
  ∃ pre body : List (List String), (∀ line ∈ pre, Import.Directive line) ∧
    (∀ part ∈ body, Block g part) ∧ ts = pre.flatMap printed ++ body.flatten

theorem contents_iff (r : Ruleset g) : Accepts g (ref "document") ts ↔ Contents g ts := by
  have header (ws) : Accepts g (ref "import-line") ws ↔ ∃ x, Import.Directive x ∧ ws = printed x := Imports.line_iff r.1
  have block (ws) : Accepts g declaration ws ↔ ∃ x, Block g x ∧ ws = id x := by
    simp [declaration,choice,Block]
  rw [reference r.2,document,sequence]
  simp only [series header,series block,List.flatMap,List.map_id_fun]
  constructor
  · rintro ⟨_,_,rfl,⟨pre,p,rfl⟩,body,b,rfl⟩
    exact ⟨pre,body,p,b,rfl⟩
  · rintro ⟨pre,body,p,b,rfl⟩
    exact ⟨_,_,rfl,⟨pre,p,rfl⟩,body,b,rfl⟩

/-- Use the same packed slot, frame, label and permit conventions as
    the procedure reader. Dependency names occupy one whole token. -/
def groups (ws : List String) : List (List String) := match ws.head? with
  | some "private" | some "frame" | some "proc" => ws.map (Ordinary.splitWord true) ++ [["\n"]]
  | some "import" | some "imports" | some "pub" => (printed ws).map (fun s => [s])
  | _ => Ordinary.lineParts ws

theorem groups_pack (ws) : (groups ws).map pack = printed ws := by
  unfold groups
  split <;> simp [printed,Ordinary.line_packs,List.map_map,Function.comp_def,Ordinary.split_packs]

def terms (ws : List (List String)) := (ws.flatMap groups).flatten

theorem packs (ws : List (List String)) : (ws.flatMap groups).map pack = ws.flatMap printed := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [groups_pack,ih]

theorem written (r : Ruleset g) (h : Contents g (terms ws)) :
    Written g (ref "document") (ws.flatMap printed) := by
  rw [←packs]
  exact Written.ofParts ((contents_iff r).mpr h)

end ViveProofs.CoreSyntax.Ebnf.Documents
