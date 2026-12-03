-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Ordered.State

/-! Relate physical C labels to the block at the original program
counter. Label spelling proposes the map. Every edge and the paired
operations at its destination are checked independently. -/
namespace Vive.Core.Native.MappedC.Bodies.Ordered
open Vive.C.Mapped.Body (Block Vars Branch)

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
  s.region.gate.view = src ∧ a.slope = s.region.gate.scale ∧ a.offset < a.slope
instance : Decidable (bounded s src a) := by unfold bounded; infer_instance

inductive Paired (vs : Vars) (row : Row) : Mode → Block → Block → Prop where
  | plain (same : rename b = some base) : Paired vs row m b base
  | word (left : term vs s.forms x = some f) (right : term vs s.forms y = some f) :
      Paired vs row (some s) (.assign d x dst) (.assign d y (canonical dst))
  | omit (left : s.forms.arg x = some f) (right : s.forms.arg y = some f) (fits : bounded s v f) :
      Paired vs row (some s) (.assign d (.item v e x) dst) (.get d v e y (canonical dst) fail)
  | ordered (plan : Legal vs row r forms) (running : Always vs s r forms entry) (same : routes r.slow r.fast) :
      Paired vs row s (.ordered r entry) (head r.slow)

private def wordPair (vs : Vars) (row : Row) (s : Scope) (d : Nat) (x y : Vive.C.Mapped.Body.Expr) (next : String) :
    Option (PLift (Paired vs row (some s) (.assign d x next) (.assign d y (canonical next)))) :=
  match got : term vs s.forms x with
  | none => none
  | some f => if checked : term vs s.forms y = some f then some ⟨.word got checked⟩ else none

private def itemPair (vs : Vars) (row : Row) (s : Scope) (d v : Nat) (e : Vive.C.Mapped.Body.Element)
    (x y : Arg) (next fail : String) :
    Option (PLift (Paired vs row (some s) (.assign d (.item v e x) next) (.get d v e y (canonical next) fail))) :=
  match got : s.forms.arg x with
  | none => none
  | some f => if ok : s.forms.arg y = some f ∧ bounded s v f then some ⟨.omit got ok.1 ok.2⟩ else none

private def modified (vs : Vars) (row : Row) :
    (s : Mode) → (b base : Block) → Option (PLift (Paired vs row s b base))
  | some s,.assign d x dst,.assign d' y dst' => do
    if eq : d' = d ∧ dst' = canonical dst then
      let h ← wordPair vs row s d x y dst
      return ⟨by rw [eq.1,eq.2]; exact h.down⟩
    else none
  | some s,.assign d (.item v e x) dst,.get d' v' e' y dst' fail => do
    if eq : d' = d ∧ v' = v ∧ e' = e ∧ dst' = canonical dst then
      let h ← itemPair vs row s d v e x y dst fail
      return ⟨by rw [eq.1,eq.2.1,eq.2.2.1,eq.2.2.2]; exact h.down⟩
    else none
  | s,.ordered r entry,base => do
    let fs ← seed vs r
    if h : base = head r.slow ∧ Legal vs row r fs ∧ Always vs s r fs entry ∧ routes r.slow r.fast then
      return ⟨h.1.symm ▸ .ordered h.2.1 h.2.2.1 h.2.2.2⟩
    else none
  | _,_,_ => none

def pair (vs : Vars) (row : Row) (s : Mode) (b base : Block) : Option (PLift (Paired vs row s b base)) :=
  if same : rename b = some base then some ⟨.plain same⟩ else modified vs row s b base

end Vive.Core.Native.MappedC.Bodies.Ordered
