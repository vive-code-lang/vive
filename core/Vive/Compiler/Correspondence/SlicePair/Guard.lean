-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.SlicePair.Symbols

/-! The preflight of a nested grant is a short-circuit decision
    over its parent's relative coordinates. A whole range request
    delegates the same decision with the complete parent. -/
namespace Vive.Compiler.Correspondence.SlicePair
open Core Reference Library

inductive Guard where
  | pass
  | refuse
  | le (lhs rhs : Axis) (yes no : Guard)

def Guard.accepts (x : Input) : Guard → Bool
  | .pass => true
  | .refuse => false
  | .le a b l r => if a.value x ≤ b.value x then l.accepts x else r.accepts x

def Guard.require_ (a b : Axis) (next : Guard) := Guard.le a b next .refuse

def Kind.guards : Kind → Guard
  | .split => .require_ .lowA .size .pass
  | .splitChild => .require_ .lowA .count .pass
  | .window => .require_ .lowA .size (.require_ .highA (.minus .size .lowA) .pass)
  | .windowChild => .require_ .lowA .count (.require_ .highA (.minus .count .lowA) .pass)
  | .ranges => .pass
  | .rangesChild =>
    .require_ .lowA .highA <| .require_ .lowB .highB <|
    .require_ .highA .count <| .require_ .highB .count <|
    .le .highA .lowB .pass (.require_ .highB .lowA .pass)

theorem Kind.accepts (k : Kind) (x : Input) : k.guards.accepts x = true ↔ k = .ranges ∨ x.valid k := by
  cases k <;> simp [guards,Guard.require_,Guard.accepts,Axis.value,Input.valid,Input.parent,Input.request,
    Request.allowed,child,splitAt,single,and_left_comm,and_assoc] <;> grind

theorem Input.delegated (x : Input) : x.direct.valid .rangesChild ↔ x.valid .ranges := by rfl

private def calculate (n : Nat) (f : IR.Bin) (a b : Number) : Option (Adapter.Calculation (world n) f a b) :=
  match f,a,b with
  | .add,.ref x,.ref y => some ⟨.ref (.plus x y),fun _ => rfl⟩
  | .sub,.ref x,.ref y => some ⟨.ref (.minus x y),fun _ => rfl⟩
  | _,_,_ => none

private def primitive (n : Nat) (op : Op) (s : Template) (m : Nat) : Option (Adapter.Effect (world n) op s m) :=
  match op with
  | .len d i =>
    if h : s[i]? = some (.object ()) then
      some ⟨true,s.set! d (.word (.ref .size)),m,fun u => by
        have root : liveAt ((world n u).slots s) i = .ok u.x.owner := (world n u).live h rfl
        simp only [runOp,readLength,root,Input.owner,bind,Except.bind,pure,Except.pure,Adapter.Env.put]
        rfl⟩
    else none
  | _ => none

def reader (p : Checked) (n : Nat) : Adapter.Reader (world n) p := {calculate:=calculate n,primitive:=primitive n}

theorem compared {s : Template} (u : Given) (a : s.number? lhs = some (.ref x)) (b : s.number? rhs = some (.ref y)) :
    runOp u.x.policy ((world n u).slots s) u.x.mem (.cmp .le lhs rhs) =
      .ok ⟨decide (x.value u.x ≤ y.value u.x),(world n u).slots s,u.x.mem⟩ := by
  simp only [runOp,(world n u).arg a,(world n u).arg b,bind,Except.bind,pure,Except.pure]; rfl

end Vive.Compiler.Correspondence.SlicePair
