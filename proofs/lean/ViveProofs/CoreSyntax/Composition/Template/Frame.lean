-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Immediate
import ViveProofs.CoreSyntax.Composition.Procedure
import ViveProofs.CoreSyntax.Composition.Partition
import ViveProofs.Parser.Family.Assembly.Rebind

/-! A family can supply a physical procedure or method keyword and
    interpolate names in its frame and body. Derive the supplied word
    over its original spelling, then read the Core declaration with
    each hole represented by its formal name. -/
namespace ViveProofs.CoreSyntax.Composition.Template
open Grammar (Rules Derives)
open Vive.Surface (lex)
open Parser.Family.Assembly (formals)

def Supplied (sg : Rules) (ns : Array String) (word : String) :=
  ∃ ts, lex "<keyword>" word 1 = .ok ts ∧
    Derives sg (Grammar.Layout.Template.scope (some ns) ts.toList.dropLast)
      (.ref "template-keyword") ts.toList.dropLast

instance : Decidable (Supplied sg ns word) := found _ _ (fun _ => inferInstance)

private def keywordIndex (ws : List String) :=
  if ws.take 2 == ["pub","policy"] then 2 else if ws.head? == some "pub" then 1 else 0

def form (ns : Array String) : String → String :=
  let env := formals ns
  fun row => Vive.Surface.Frame.Substitution.text row env

def heading (ns : Array String) (ws : List String) (kind : String) :=
  (ws.set (keywordIndex ws) kind).map (form ns)

/-- A trailing authority clause may use literal braces. Any remaining
    header hole must have a binding, including holes in slot types. -/
def Introduces (sg : Rules) (ns : Array String) (ws : List String) (kind : String) :=
  (∃ key ∈ ws[keywordIndex ws]?.toList, key = kind ∨ Supplied sg ns key) ∧
    ∀ w ∈ Header.refusal (heading ns ws kind), w.contains '{' = false

instance : Decidable (Introduces sg ns ws kind) := by unfold Introduces; infer_instance

/-- Recover the original keyword and the words on each side of it. -/
theorem Introduces.origin (h : Introduces sg ns ws kind) :
    ∃ before key rest, ws = before ++ key :: rest ∧ (key = kind ∨ Supplied sg ns key) ∧
      heading ns ws kind = (before ++ kind :: rest).map (form ns) := by
  obtain ⟨key,mem,ok⟩ := h.1
  let i := keywordIndex ws
  have hit : ws[i]? = some key := by simpa [i] using mem
  have live : i < ws.length := (List.getElem?_eq_some_iff.mp hit).1
  refine ⟨ws.take i,key,ws.drop (i+1),?_,ok,?_⟩
  · have full := (List.take_append_drop i ws).symm
    rwa [List.drop_eq_getElem?_toList_append,hit] at full
  · unfold heading
    rw [List.set_eq_take_append_cons_drop,if_pos live]

/-- The Core derivation uses formal names. The prepared grammar checks
    each concrete declaration emitted from an instantiation separately. -/
def Frame (sg cg : Rules) (ns : Array String) (p : Part) :=
  let ws := words false p.head
  (active false p.tail = [] ∧ Introduces sg ns ws "method" ∧ Method cg (heading ns ws "method")) ∨
    (Introduces sg ns ws "proc" ∧ Ended false (p.tail.map (form ns)) (fun ys =>
      Ebnf.StorageProc.Block cg (heading ns ws "proc") (ys.map (words false))))

def frame (sg : Rules) (r : Ebnf.Reference md) (ns p) : Decidable (Frame sg r.rules ns p) :=
  let ws := words false p.head
  letI := method r (heading ns ws "method")
  letI := ended false (p.tail.map (form ns)) (fun ys =>
    Ebnf.StorageProc.Block r.rules (heading ns ws "proc") (ys.map (words false)))
    (fun _ => decidable_of_iff _ r.procedureRules.block_iff)
  inferInstanceAs (Decidable ((_ ∧ _ ∧ _) ∨ (_ ∧ _)))

end ViveProofs.CoreSyntax.Composition.Template
