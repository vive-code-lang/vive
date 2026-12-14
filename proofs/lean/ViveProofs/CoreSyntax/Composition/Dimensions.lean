-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Dimensions
import ViveProofs.CoreSyntax.Composition.Grouping
import ViveProofs.CoreSyntax.Composition.Decision

/-! An explicit array extent can be a Surface expression inside a
    physical procedure. Read that expression as a dimension and derive
    the enclosing syntax with a decimal NAT at its position.
    The representative literal carries no claim about the resolved width. -/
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

def project (path : String) (p : Part) :=
  let head := row path p.head
  let tail := p.tail.map (row path)
  let render := Pieces.print (fun _ => "1")
  ((head::tail).flatMap Pieces.counts, Part.mk (render head) (tail.map render))

end ViveProofs.CoreSyntax.Composition.ArrayCounts

namespace ViveProofs.CoreSyntax.Composition
open Grammar (Closed Rules Sentence)

def Part.WithDimensions (p : Part) (sg : Rules) (path : String) (read : Part → Prop) :=
  p.WithGroups fun q => read q ∨
    let (counts,form) := ArrayCounts.project path q
    counts ≠ [] ∧ (∀ n ∈ counts, Sentence sg "dimension" path n .mixed) ∧ read form

def Part.withDimensions (p : Part) (c : Closed sg) (path : String) (read : Part → Prop)
    (check : DecidablePred read) : Decidable (p.WithDimensions sg path read) := by
  unfold WithDimensions
  apply p.withGroups
  intro q
  letI := check
  letI : DecidablePred (fun s => Sentence sg "dimension" path s .mixed) :=
    fun s => sentence c _ _ s _
  dsimp only
  infer_instance

end ViveProofs.CoreSyntax.Composition
