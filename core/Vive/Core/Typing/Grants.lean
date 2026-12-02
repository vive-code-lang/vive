-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Operands
import Vive.Core.Parallel.Site
import Vive.Model.Encoding

/-! Protocol authority moves separately from data. In particular, the
    gate joins two worker results and has a separate unstarted edge. -/
namespace Vive.Core.Typing

abbrev Grants := Std.HashMap Nat Standard.Ctx

def protocols (p : Checked) := p.procs.any fun q =>
  q.decl.capabilities.used || q.code.any fun i => i matches .step (.protocol _) .. | .step .joinStart ..

def Arrives (q : CheckedProc) (held : Grants) (dst : Nat) (g : Standard.Ctx) : Prop :=
  dst < q.code.size ∧ Found held[dst]? (fun expected => Standard.rules.fits g expected)

instance : Decidable (Arrives q held dst g) := by unfold Arrives; infer_instance

private def exits (d : Proc) (ok : Bool) :=
  (if ok then d.capabilities.yes else d.capabilities.no).model

private def cut (q : CheckedProc) (pc : Nat) (usual : IR.GrantCut) :=
  ((q.decl.body[pc]?.bind (·.grantCut)).getD usual).model

private def authority : Vive.Std.Operation → Standard.Op
  | .sendWord block _ => .inl (.channel (.send block (.word 0)))
  | .recvWord block _ => .inl (.channel (.recv block .word))
  | other => other.model

def Fork (p : Checked) (q : CheckedProc) (held : Grants) (s : Parallel.Site) (g : Standard.Ctx) : Prop :=
  Found (p.findProc? s.left.name) fun l => Found (p.findProc? s.right.name) fun r =>
    let grants := cut q s.gate (l.decl.capabilities.entry.forkCut r.decl.capabilities.entry)
    Found (Standard.rules.split grants g) fun part =>
      Standard.rules.fits part.1 l.decl.capabilities.entry.model ∧
      Standard.rules.fits part.2 r.decl.capabilities.entry.model ∧
      (∀ a b : Bool, Found (Standard.rules.join grants (exits l.decl a) (exits r.decl b))
        (Arrives q held (s.continuation a b))) ∧
      (!q.decl.body[s.gate]?.any (·.totalFork) → Arrives q held s.unstarted g)

instance : Decidable (Fork p q held s g) := by unfold Fork; infer_instance

def Authorized (p : Checked) (q : CheckedProc) (pc : Nat) (held : Grants) (faulty : Std.HashSet String)
    (g : Standard.Ctx) : Instr → Prop
  | .ret ok => Standard.rules.fits g (exits q.decl ok)
  | .fault => Standard.rules.fits g ({} : IR.Grants).model
  | .jump dst => Arrives q held dst g
  | .step (.protocol action) yes no =>
    Found (Standard.rules.prim (authority action) g) fun next =>
      (∀ a ∈ next.1.toList, Arrives q held yes a) ∧ (∀ b ∈ next.2.toList, Arrives q held no b)
  | .step (.call name _ _ ws) yes no =>
    Found (p.findProc? name) fun callee =>
      let grant := cut q pc callee.decl.capabilities.entry.callCut
      Found (Standard.rules.split grant g) fun frame =>
        Standard.rules.fits frame.1 callee.decl.capabilities.entry.model ∧
        (name ∈ faulty → Standard.rules.fits frame.2 ({} : IR.Grants).model) ∧
        (∀ ok : Bool, Found (Standard.rules.join grant (exits callee.decl ok) frame.2)
          (Arrives q held (if ok then yes else no))) ∧
        (!ws.isEmpty → Arrives q held no g)
  | .step .joinStart .. => Found (Parallel.site q pc).toOption (fun site => Fork p q held site g)
  | .step op yes no => Arrives q held yes g ∧ (op.canTakeFailure → Arrives q held no g)

instance : Decidable (Authorized p q pc held faults g ins) := by unfold Authorized; split <;> infer_instance

def Protocols (p : Checked) (q : CheckedProc) (held : Grants) (faulty : Std.HashSet String) : Prop :=
  (q.decl.nativeLeaf.isSome → !q.decl.capabilities.used) ∧
  (q.code.size > 0 → Arrives q held 0 q.decl.capabilities.entry.model) ∧
  ∀ pc ∈ List.range q.code.size, ∀ g ∈ held[pc]?.toList,
    Found q.code[pc]? (Authorized p q pc held faulty g)

instance : Decidable (Protocols p q held faults) := by unfold Protocols; infer_instance

end Vive.Core.Typing
