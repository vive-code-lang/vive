-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.WindowSyntax
import Vive.Compiler.Correspondence.Framed.PlaceSyntax

/-! The original indexed destination, its selectors at each depth
    and the evaluation sites preceding the replacement. -/
namespace Vive.Compiler.Correspondence.Framed

def PlacePath.receiver : PlacePath → String
  | .root key fields _ => ".".intercalate (key.text :: fields.reverse.map Surface.Token.text)
  | .index parent .. => parent.receiver

def PlacePath.selectors : PlacePath → List (List String)
  | .root .. => []
  | .index parent _ _ fields => parent.selectors ++ [fields.reverse.map Surface.Token.text]

theorem PlacePath.lengths (p : PlacePath) : p.selectors.length = p.coordinates.length := by
  induction p <;> simp_all [selectors,coordinates]

/-- The selected read takes the saved coordinates from the last subscript
    back to the root. It never evaluates the original selectors again. -/
def PlacePath.atIndices (p : PlacePath) (xs : List Surface.Expr) :
    Option {q : PlacePath // q.receiver = p.receiver ∧ q.selectors = p.selectors ∧ q.coordinates = xs.reverse} :=
  match p, xs with
  | .root key fs _, [] => some ⟨.root key fs none,rfl,rfl,rfl⟩
  | .index parent site _ fs, i :: rest => do
    let q ← parent.atIndices rest
    return ⟨.index q.val site i fs, by
      obtain ⟨root,fields,coords⟩ := q.property
      simp [receiver,selectors,coordinates,root,fields,coords]⟩
  | _, _ => none

namespace Indexed
structure Store extends ResidentSource where
  names : Names
  coords : List Windows.Coordinate
  written : coords.map Windows.Coordinate.expr = path.coordinates
  kind : String
  item : String
  rhsFirst : String
  rhsReady : String
  committed : String
  refused : String

def Store.receiver (w : Store) := w.names.place w.path.receiver
def Store.selectors (w : Store) := w.coords.zip w.path.selectors

theorem Store.original (w : Store) :
    w.path.rebuild = requested w.target ∧ w.coords.map Windows.Coordinate.expr = w.path.coordinates ∧
      w.coords.length = w.path.selectors.length := by
  refine ⟨w.toResidentSource.targetAt,w.written,?_⟩
  rw [PlacePath.lengths,←w.written,List.length_map]

structure PathRead where
  path : PlacePath
  names : Names
  coords : List Windows.Coordinate
  written : coords.map Windows.Coordinate.expr = path.coordinates
  output : String
  ready : String
  first : String

def PathRead.receiver (w : PathRead) := w.names.place w.path.receiver
def PathRead.selectors (w : PathRead) := w.coords.zip w.path.selectors

abbrev Views.Query := PathRead
abbrev Residents.Query := PathRead

namespace Fields
structure Query where
  path : PlacePath
  input : String
  output : String
  ready : String

def Query.owner (q : Query) := match q.path with
  | .root t _ opened => opened.getD (.name t)
  | .index p site i _ => Surface.Expr.index p.rebuild site i

def Query.names (q : Query) := match q.path with
  | .root _ fields _ | .index _ _ _ fields => fields.reverse.map Surface.Token.text

end Fields

end Indexed
end Vive.Compiler.Correspondence.Framed
