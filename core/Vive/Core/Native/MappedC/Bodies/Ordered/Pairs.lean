-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Premises
import Vive.Core.Native.MappedC.Bodies.Ordered.State

/-! Relate physical C labels to the block at the original program
counter. Label spelling proposes the map. Every edge and the paired
operations at its destination are checked independently. -/
namespace Vive.Core.Native.MappedC.Bodies.Ordered
open Vive.C.Mapped.Body (Block Vars Branch)
open Analysis.Premises (matches?)

def canonical (name : String) :=
  match name.splitOn "_" with
  | [head,"entry"] | [head,"ordered",_,"next"] => head
  | [_,"ordered",_,site] => "L" ++ site
  | _ => name

def index (name : String) := ((name.drop 1).toNat?).getD 0
def position (name : String) := index (canonical name)

def rename : Block → Option Block
  | .jump dst => some (.jump (canonical dst))
  | .assign d e dst => some (.assign d e (canonical dst))
  | .get d v e i y n => some (.get d v e i (canonical y) (canonical n))
  | .branch t y n => some (.branch t (canonical y) (canonical n))
  | _ => none

def head (b : Branch) := Block.branch b.test (canonical b.yes) (canonical b.no)
def routes (a b : Branch) := canonical a.yes = canonical b.yes ∧ canonical a.no = canonical b.no
instance : Decidable (routes a b) := by unfold routes; infer_instance

def bounded (s : Scope) (src : Nat) (a : Affine) :=
  src ∈ s.region.gate.views ∧ a.slope = s.region.gate.scale ∧ a.offset < a.slope
instance : Decidable (bounded s src a) := by unfold bounded; infer_instance

inductive Paired (vs : Vars) (row : Row) : Mode → Block → Block → Prop where
  | plain (same : rename b = some base) : Paired vs row m b base
  | word (left : term vs s.forms x = some f) (right : term vs s.forms y = some f) :
      Paired vs row (some s) (.assign d x dst) (.assign d y (canonical dst))
  | omit (left : s.forms.arg x = some f) (right : s.forms.arg y = some f) (fits : bounded s v f) :
      Paired vs row (some s) (.assign d (.item v e x) dst) (.get d v e y (canonical dst) fail)
  | ordered (plan : Legal vs row r forms) (running : Always vs s r forms entry) (same : routes r.slow r.fast) :
      Paired vs row s (.ordered r entry) (head r.slow)
  | guarded (miss : Paired vs row none cold base) (hit : Paired vs row (some ⟨r,forms⟩) hot base)
      (plan : Legal vs row r forms) (direct : r.iteration = none ∧ r.gate.minimum > 0) :
      Paired vs row s (.guarded r cold hot) base

private def modified (vs : Vars) (row : Row) :
    (s : Mode) → (b base : Block) → Option (PLift (Paired vs row s b base))
  | some s,.assign _ x _,(.assign _ y _) => do
    let ⟨_,got⟩ ← (term vs s.forms x).attach
    matches? _ (Paired.word (y := y) got)
  | some s,.assign _ (.item _ _ x) _,(.get _ _ _ y _ fail) => do
    let ⟨_,got⟩ ← (s.forms.arg x).attach
    matches? _ (Paired.omit (y := y) (fail := fail) got)
  | _,.ordered r _,_ => do
    let fs ← seed vs r
    matches? _ (Paired.ordered (forms := fs))
  | _,_,_ => none

def pair (vs : Vars) (row : Row) (s : Mode) (b base : Block) : Option (PLift (Paired vs row s b base)) :=
  match b with
  | .guarded r cold hot => do
    let fs ← seed vs r
    let a ← pair vs row none cold base
    let b ← pair vs row (some ⟨r,fs⟩) hot base
    Analysis.Premises.check? (Paired.guarded a.down b.down)
  | other => if same : rename other = some base then some ⟨.plain same⟩ else modified vs row s other base

end Vive.Core.Native.MappedC.Bodies.Ordered
