-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Route

/-! Resolve the original field names in an edit path against the
    instantiated record declarations. The remaining subscripts in
    a generated worker occupy successive argument positions. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
open Core Reference
open FrameOccupancy.Composition (layout)

inductive Label where
  | field (text : String)
  | index (pos : Arg)

def labels : List (Arg × List String) → List Label :=
  List.flatMap fun (i,fields) => .index i :: fields.map Label.field

def parameters (fs : List (List String)) := labels <| fs.zipIdx.map fun (xs,i) => ((.reg i : Arg),xs)
def workerPath (s : EditorSource) := match s.path.selectors.drop s.outer.val with
  | [] => []
  | fs::rest => fs.map Label.field ++ parameters rest

inductive Spells (rs : List Record) (site : LayoutSite) : Ty → List Label → Path → Ty → Prop where
  | done : Spells rs site t [] [] t
  | field (decl : FieldLoan.Declared rs site ty k i child) (prod : layout rs ty = .product ts) (pick : ts[i]? = some child)
      (rest : Spells rs site child labels_ path leaf_) :
      Spells rs site ty (.field k::labels_) (.field ts.length i::path) leaf_
  | array (tail_ : Spells rs site child labels_ path leaf_) :
      Spells rs site (.array n child) (.index arg::labels_) (.cell arg::path) leaf_
  | buffer (tail_ : Spells rs site child labels_ path leaf_) :
      Spells rs site (.buf child) (.index arg::labels_) (.cell arg (if labels_.isEmpty then .dense else .cursor)::path) leaf_
  | single (tail_ : Spells rs site child labels_ path leaf_) :
      Spells rs site (.cell child) (.index arg::labels_) (.cell arg .single::path) leaf_
  | slots (tail_ : Spells rs site child labels_ path leaf_) :
      Spells rs site (.slots child) (.index arg::labels_) (.cell arg .sparse::path) leaf_

theorem Spells.shape (h : Spells rs site ty labels_ path leaf_) : Shape rs ty path leaf_ := by
  induction h with
  | done => exact .leaf
  | field _ prod pick _ ih => exact .field prod pick ih
  | array _ ih => exact .array ih
  | buffer _ ih => split <;> first | exact .buffer ih | exact .cursor ih
  | single _ ih => exact .single ih
  | slots _ ih => exact .slots ih

def parse (rs : List Record) (site : LayoutSite) (ty leaf : Ty) :
    (xs : List Label) → Result {path // Spells rs site ty xs path leaf}
  | [] => if ok : ty = leaf then .ok ⟨[],by cases ok; exact .done⟩ else .error "different replacement type"
  | .field k :: rest =>
    match h : FieldProjection.field rs site ty k, form : layout rs ty with
    | .ok (i,child),.product fields => do
      if pick : fields[i]? = some child then
        let ps ← parse rs site child leaf rest
        return ⟨.field fields.length i :: ps.val,.field (FieldLoan.Declared.of_lookup h) form pick ps.property⟩
      else throw s!"different declaration for '{k}'"
    | _,_ => .error s!"missing field '{k}' in indexed destination"
  | .index pos :: rest =>
    match ty with
    | .array _ t => do
      let ps ← parse rs site t leaf rest
      return ⟨.cell pos::ps.val,.array ps.property⟩
    | .buf t => do
      let ps ← parse rs site t leaf rest
      return ⟨.cell pos (if rest.isEmpty then .dense else .cursor)::ps.val,.buffer ps.property⟩
    | .cell t => do
      let ps ← parse rs site t leaf rest
      return ⟨.cell pos .single::ps.val,.single ps.property⟩
    | .slots t => do
      let ps ← parse rs site t leaf rest
      return ⟨.cell pos .sparse::ps.val,.slots ps.property⟩
    | _ => .error "missing mutable resident storage"

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers

