-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Grants.Retirement
import Vive.Compiler.Correspondence.Framed.Windows.Read
import Vive.Compiler.Correspondence.Framed.Addresses

/-! Recover the receiver and coordinate expressions directly from
    the expanded logical argument, including its edit marker. -/
namespace Vive.Compiler.Correspondence.Framed.Grants
open Core
open Windows (Coordinate Snapshot)

def term (expr : Surface.Expr) := match expr with
  | .unary marker base => if marker.text == "edit" then base else expr
  | _ => expr

def parent (expr : Surface.Expr) := match term expr with
  | .window root .. => root
  | other => other

def range? (expr : Surface.Expr) : Option (Surface.Expr × Surface.Expr) := match term expr with
  | .window _ _ first count => some (first,count)
  | _ => none

structure Bounds where
  first : Snapshot
  count : Snapshot

def Bounds.args (b : Bounds) := (b.first.saved,b.count.saved)

def Bounds.window (b : Bounds) (pos : Nat) : CallWindow := ⟨pos,b.first.saved,b.count.saved⟩

structure Written (p : Frame.Order.Program) (q : CheckedProc) (pc : Nat) (x : Surface.Expr) (b : Snapshot) : Prop where
  read_ : ∃ c : Coordinate, c.expr = x ∧ c.Known p.script b
  value : b.Valid p q pc

private def coordinate (p : Frame.Order.Program) (q : CheckedProc) (pc : Nat) (e : Surface.Expr) (copy : Coordinate) :
    Result {b // Written p q pc e b} :=
  let c := {copy with expr := e}
  match hit : c.resolve p.script with
  | .error why => .error why
  | .ok v => if valid : c.direct?.all (· == c.value) ∧ v.Valid p q pc then
      .ok ⟨v,⟨c,rfl,hit,valid.1⟩,valid.2⟩
    else .error "different grant coordinate"

inductive Requested (p : Frame.Order.Program) (q : CheckedProc) (pc : Nat) : Option (Surface.Expr × Surface.Expr) → Option Bounds → Prop where
  | whole : Requested p q pc none none
  | subrange (first : Written p q pc a b.first) (count : Written p q pc c b.count)
      (ordered : b.first.ready ≤ b.count.first) : Requested p q pc (some (a,c)) (some b)

def bounds (p : Frame.Order.Program) (q : CheckedProc) (pc : Nat) (expr : Surface.Expr) (g : Grant) :
    Result {b // Requested p q pc (range? expr) b} :=
  match e : range? expr, g.bounds? with
  | none,none => .ok ⟨none,.whole⟩
  | some (a,c),some (x,y) => do
    let ⟨first,l⟩ ← coordinate p q pc a x
    let ⟨count,r⟩ ← coordinate p q pc c y
    if h : first.ready ≤ count.first then return ⟨some ⟨first,count⟩,.subrange l r h⟩
    throw "different grant coordinate order"
  | _,_ => .error "missing grant bounds"

def Addressed (p : Frame.Order.Program) (name : String) (slot : Nat) (path : Core.PlacePath) :=
  ∃ root fields owner, name.splitOn "." = root::fields ∧ Capture.operand p.script root = .ok (.reg owner) ∧
    FieldLoan.locate p owner fields = .ok (slot,path)

def locate (p : Frame.Order.Program) (name : String) :
    Result {loc : Nat × Core.PlacePath // Addressed p name loc.1 loc.2} :=
  match ns : name.splitOn "." with
  | [] => .error "missing grant parent"
  | base::fields => match got : Capture.operand p.script base with
    | .ok (.reg root) => match sel : FieldLoan.locate p root fields with
      | .ok loc => .ok ⟨loc,base,fields,root,ns,got,sel⟩
      | .error e => .error e
    | _ => .error s!"missing grant place '{base}'"

def Lexical (scope : PlaceScope) (expr : Surface.Expr) (name : String) :=
  (scope.path? (parent expr)).all (fun path => name.splitOn "." == path.1 :: path.2)

def Suitable (inv : Invocation) := (inv.windows.map (·.position)).Nodup ∧ ∀ w ∈ inv.windows, w.position < inv.args.length

instance : Decidable (Suitable inv) := by unfold Suitable; infer_instance

def accepts (mode : Option Method) (want : Option Bounds) (pos : Nat) (call : Invocation) :=
  let windows := call.windows.filter (·.position == pos)
  match mode with
  | some (.slice i n) => windows.isEmpty && want.all (fun b => decide (Bounds.args b = (i,n)))
  | _ => decide (windows = ((want.map (Bounds.window · pos)).toList))

end Vive.Compiler.Correspondence.Framed.Grants
