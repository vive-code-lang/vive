-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Dimensions
import ViveProofs.CoreSyntax.Composition.Grouping
import ViveProofs.CoreSyntax.Composition.Decision

/-! An explicit array extent can be a Surface expression inside a
    physical procedure. Read that expression as a dimension and derive
    the enclosing syntax with a decimal NAT at its position.
    For a layout query, derive the whole type and use a word in its slot.
    Neither representative claims a resolved width or type. -/
namespace ViveProofs.CoreSyntax.Composition.ArrayCounts
open Grammar (Closed Rules Sentence)

inductive Pieces where
  | rest (text : String)
  | count (before_ expr : String) (tail : Pieces)

def Pieces.print (fill : String → String) : Pieces → String
  | .rest xs => xs
  | .count hd expr more => hd ++ fill expr ++ more.print fill

def Pieces.counts : Pieces → List String
  | .rest _ => []
  | .count _ expr more => expr :: more.counts

def cut (xs : List Char) (start : Nat) : List (Nat × Nat) → Pieces
  | [] => .rest (String.mk xs)
  | (i,j)::rest =>
    let hd := xs.take (i-start)
    let body := xs.drop (i-start)
    .count (String.mk hd) (String.mk (body.take (j-i))) (cut (body.drop (j-i)) j rest)

theorem cut_covers (xs : List Char) (start : Nat) (ranges : List (Nat × Nat)) :
    ((cut xs start ranges).print id).data = xs := by
  induction ranges generalizing xs start with
  | nil => rfl
  | cons pair rows ih =>
    cases pair
    simp only [cut,Pieces.print,id,String.data_append,ih,List.append_assoc,List.take_append_drop]

def ranges (path s : String) : List (Nat × Nat) := Id.run do
  unless s.contains '<' && s.contains ',' do return []
  let .ok ts := Vive.Surface.lex path s 1 | return []
  let lines := s.splitOn "\n"
  let offset := fun (t : Vive.Surface.Token) =>
    (lines.take (t.line-1)).foldl (fun n row => n + row.length + 1) (t.column-1)
  return (Vive.Surface.Frame.Dimension.uses ts false).toList.map fun c =>
    (offset ts[c.first-1]! + 1,offset ts[c.stop]!)

def row (path s : String) : Pieces :=
  match ranges path s with
  | [] => .rest s
  | spans => cut s.toList 0 spans

theorem row_covers (path s : String) : (row path s).print id = s := by
  unfold row
  split
  · rfl
  · apply String.ext
    exact cut_covers ..

/-- A layout instruction uses a complete Surface type, including
    qualified names. Its position follows the label, opcode and destination. -/
def layoutSite? (ws : List String) : Option (Nat × String) := do
  let (label,op :: _ :: ty :: _) := Vive.Source.statement ws | none
  let _ ← Vive.Source.LayoutQuery.fromOp? op
  return (label.isSome.toNat+2,ty)

theorem layoutSite_iff (ws : List String) :
    layoutSite? ws = some (k,ty) ↔ ∃ label q dst edge,
      Vive.Source.statement ws = (label,(q : Vive.Source.LayoutQuery).op :: dst :: ty :: edge) ∧
      k = label.isSome.toNat+2 := by
  unfold layoutSite?
  generalize Vive.Source.statement ws = hd
  rcases hd with ⟨label, _ | ⟨op, _ | ⟨dst, _ | ⟨t,edge⟩⟩⟩⟩ <;>
    simp [Option.bind_eq_some,Vive.Source.LayoutQuery.fromOp?_iff,and_assoc]
  intro _ _
  rw [eq_comm (a := k),and_comm (a := t = ty)]

theorem layoutSite_written (ok : layoutSite? ws = some (k,ty)) :
    ws[k]? = some ty := by
  obtain ⟨_,_,_,_,h,rfl⟩ := (layoutSite_iff ws).mp ok
  cases ws with
  | nil => simp [Vive.Source.statement] at h
  | cons hd rest =>
    simp only [Vive.Source.statement] at h
    split at h <;> obtain ⟨rfl,body⟩ := Prod.mk.inj h <;> simp [body]

def operandRow (path s : String) : List (String × String) × String := Id.run do
  let ws := Vive.Source.tokens s
  if let some (at_,ty) := layoutSite? ws then
    return ([("place-type",ty)], String.intercalate " " (ws.set at_ "word"))
  let pieces := row path s
  return (pieces.counts.map ("dimension",·),pieces.print (fun _ => "1"))

def project (path : String) (p : Part) :=
  let head := operandRow path p.head
  let tail := p.tail.map (operandRow path)
  ((head::tail).flatMap Prod.fst, Part.mk head.2 (tail.map Prod.snd))

end ViveProofs.CoreSyntax.Composition.ArrayCounts

namespace ViveProofs.CoreSyntax.Composition
open Grammar (Closed Rules Sentence)

def Part.WithDimensions (p : Part) (sg : Rules) (path : String) (read : Part → Prop) :=
  p.WithGroups fun q => read q ∨
    let (terms,form) := ArrayCounts.project path q
    terms ≠ [] ∧ (∀ t ∈ terms, Sentence sg t.1 path t.2 .mixed) ∧ read form

def Part.withDimensions (p : Part) (c : Closed sg) (path : String) (read : Part → Prop)
    (check : DecidablePred read) : Decidable (p.WithDimensions sg path read) := by
  unfold WithDimensions
  apply p.withGroups
  intro q
  letI := check
  letI : DecidablePred (fun n : String × String => Sentence sg n.1 path n.2 .mixed) :=
    fun n => sentence c n.1 path n.2 _
  dsimp only
  infer_instance

end ViveProofs.CoreSyntax.Composition
