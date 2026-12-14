-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Window
import ViveProofs.Grammar.Shapes
import ViveProofs.CoreSyntax.Ebnf.Ordinary.Tokens
import ViveProofs.CoreSyntax.Ebnf.Written

/-! Derive a typed call before lexical substitution or argument
    resolution. Window and permit punctuation stays attached to
    the original physical word in the spelling witness. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Grammar (Rules Rule)
open Types (Each)

private def component (s : String) := if s = "" then [] else [s]

private theorem component_packs : Preserves component := by
  intro s
  unfold component
  split <;> simp_all

def qualified := pieces '.' (pieces '<' (pieces '>' (pieces ',' component)))

theorem qualified_packs : Preserves qualified :=
  Pieces.preserves (Pieces.preserves (Pieces.preserves (Pieces.preserves component_packs)))

private def dotted (w : String) :=
  w.contains '.' && !['%','@'].contains w.front && !Vive.Core.ByteLiterals.quoted w &&
    !(w.contains '<' && vocabulary.token "GENERIC-NAME" w)

/-- Brackets inside the literal are data. Expose only the bounds after
    the closing quote to the storage-call grammar. -/
private def quoted (w : String) :=
  let chars := w.toList.reverse
  let base := String.mk (chars.dropWhile (· != '"')).reverse
  let rest := String.mk (chars.takeWhile (· != '"')).reverse
  [base] ++ pieces '[' (pieces ',' (pieces ']' component)) rest

private theorem quoted_packs : Preserves quoted := by
  intro w
  unfold quoted
  rw [pack_append,pack_one,Pieces.preserves (Pieces.preserves (Pieces.preserves component_packs))]
  apply String.ext
  simp [String.data_append,← List.reverse_append]

/-- Keep the single type argument intact, including nested
    applications and spaces. The grammar checks both delimiters. -/
private def initializer (w : String) :=
  let k := "..0<".length
  let rest := w.data.drop k
  let n := rest.length - 1
  [String.mk (w.data.take k),String.mk (rest.take n),String.mk (rest.drop n)]

private theorem initializer_packs : Preserves initializer := by
  intro w
  apply String.ext
  simp [pack,initializer,-List.drop_drop]

def argument (w : String) :=
  match Window.parse w with
  | some v => v.parts
  | none =>
    if Vive.Core.ByteLiterals.quoted w && w.back == ']' then quoted w
    else if w.startsWith "..0<" then initializer w
    else if dotted w then qualified w else Ordinary.splitWord false w

theorem argument_packs (w : String) : pack (argument w) = w := by
  unfold argument
  split
  · rename_i v e
    exact (Window.parse_iff.mp e).1.symm
  · split
    · exact quoted_packs w
    · split
      · exact initializer_packs w
      · split
        · exact qualified_packs w
        · exact Ordinary.split_packs false w

def parts : List String → List (List String)
  | [] => []
  | head::rest => Ordinary.splitWord false head :: rest.map argument

theorem parts_pack (ws : List String) : (parts ws).map pack = ws := by
  cases ws <;> simp [parts,List.map_map,Function.comp_def,argument_packs,Ordinary.split_packs]

private theorem spelling (ts : List (List String)) : Each Spells (ts.map pack) ts := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih => exact .cons (.inl rfl) ih

def coreCall := Rule.alt (.ref "storage-direct") (.ref "storage-child")
def edges := Rule.optional (.ref "edges")
def resumed := Rule.seq coreCall edges

def operand (w : String) := !["->","else","?"].contains w

def variant : List String → Option String
  | "dispatch"::_ | "taildispatch"::_ => some "storage-dispatch"
  | "match"::"call"::_ => some "storage-match-call"
  | "match"::_ => some "storage-match"
  | "return"::_ => some "storage-return"
  | _ => none

def divide : List String → Option (List String × List String)
  | ws@(op::target::args) =>
    if ["parallel","fork","tail"].contains op || (variant ws).isSome then none
    else some (op :: target :: args.takeWhile operand, args.dropWhile operand)
  | _ => none

theorem divide_eq (h : divide ws = some (left,right)) : left ++ right = ws := by
  unfold divide at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  simp

def Before (g : Rules) (ws : List String) :=
  (Grammar.supply g [("storage-call",resumed)]).isOk ∧ Accepts g coreCall (parts ws).flatten

instance : Decidable (Before g ws) := by unfold Before; infer_instance

private theorem written (h : Accepts g r (parts ws).flatten) : Written g r ws :=
  ⟨parts ws,by simpa only [parts_pack] using spelling (parts ws),h⟩

private theorem continued (h : Before g left) (after_ : Accepts g edges (parts right).flatten) :
    Written g (.ref "storage-call") (left++right) := by
  obtain ⟨e,x⟩ := h
  cases rule : Grammar.supply g [("storage-call",resumed)] with
  | error _ => rw [rule] at e; contradiction
  | ok ok => exact ((written x).seq (written after_)).grant (ok.down _ resumed (by simp))

def Complete (g : Rules) (ws : List String) :=
  match variant ws with
  | none => Accepts g (.ref "storage-call") (parts ws).flatten
  | some name => (Grammar.supply g [("storage-call",.ref name)]).isOk ∧ Accepts g (.ref name) (parts ws).flatten

instance : Decidable (Complete g ws) := by unfold Complete; split <;> infer_instance

private theorem complete (h : Complete g ws) : Written g (.ref "storage-call") ws := by
  unfold Complete at h
  split at h
  · exact written h
  · rename_i name _
    cases ok : Grammar.supply g [("storage-call",.ref name)] with
    | error _ => rw [ok] at h; cases h.1
    | ok v => exact (written h.2).grant (v.down _ _ (by simp))

def Clauses (g : Rules) (ws : List String) :=
  match divide ws with
  | none => Complete g ws
  | some (pre,rest) => Before g pre ∧ Accepts g edges (parts rest).flatten

instance : Decidable (Clauses g ws) := by unfold Clauses; split <;> infer_instance

/-- Brackets, member dots and separators belong to their physical words. -/
def Attached (ws : List String) := ∀ w ∈ ws, w ∉ ["[","]",",",".","<",">"]

instance : Decidable (Attached ws) := by unfold Attached; infer_instance

def Source (g : Rules) (ws : List String) := Attached ws ∧ Clauses g ws

instance : Decidable (Source g ws) := by unfold Source; infer_instance

theorem Source.written (h : Source g ws) : Written g (.ref "storage-call") ws := by
  have forms := h.2
  unfold Clauses at forms
  split at forms
  · exact complete forms
  · rename_i pre rest cut
    rw [←divide_eq cut]
    exact continued forms.1 forms.2

end ViveProofs.CoreSyntax.Ebnf.StorageCall
