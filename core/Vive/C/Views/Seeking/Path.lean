-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Seeking.Model
import Vive.C.Views.Lanes.Path

/-! Follow the branch and load after a search prelude through
    the physical backedge to its next invocation. Predicate
    implications are checked on the entire byte domain. -/
namespace Vive.C.Views.Seeking
open Scalar (Expr)
open Lanes (word)

abbrev equalKey (p : Plan) := Expr.binary .eq (word p.last) p.key.expr
abbrev keyEqual (p : Plan) := Expr.binary .eq p.key.expr (word p.last)

def possible (p : Plan) (x : UInt8) := match p.query,p.key with
  | .needle,.arg _ => true
  | .needle,.fixed n => x.toUInt64 != n
  | .repeated,_ => true
  | .while_ e,_ => (Query.permit (.while_ e) 0 x).getD false
  | .masked bits value,_ => (x.toBitVec &&& bits) == value

def Query.equality? : Query → Option Bool
  | .needle => some false
  | .repeated => some true
  | .while_ _ | .masked .. => none

/-- Continuing requires the query's equality result. Exiting takes the opposite branch. -/
abbrev keyBranch (p : Plan) (e : Expr) (dir accept : Bool) :=
  p.query.equality? = some (if accept then dir else !dir) ∧ (e = equalKey p ∨ e = keyEqual p)

abbrev chooses (p : Plan) : Lanes.Choice := fun phase e dir =>
  (phase = .loaded ∧ keyBranch p e dir true) ∨
  (phase.sampled ∧ Lanes.localTest p.last (fun x => possible p x) e dir)

def cycle (w : Worker) (p : Plan) := Lanes.path w p.lap (chooses p) (p.head,.advanced) p.direct .enter w.blocks.length

def cost (w : Worker) (p : Plan) := ((cycle w p).map Subtype.val).getD 0

abbrev misses (p : Plan) : Lanes.Choice := fun k e dir =>
  k = .loaded ∧ keyBranch p e dir false

def finalPath (w : Worker) (p : Plan) (l : String) :=
  Lanes.path w p.lap (misses p) (l,.loaded) p.direct .enter w.blocks.length

def finalCost (w : Worker) (p : Plan) (l : String) := ((finalPath w p l).map Subtype.val).getD 0

end Vive.C.Views.Seeking
