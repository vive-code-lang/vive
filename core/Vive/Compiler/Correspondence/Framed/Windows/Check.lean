-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Segments
import Vive.Compiler.Correspondence.Framed.Windows.Read
import Vive.Compiler.Correspondence.Framed.Arguments
import Vive.Compiler.Correspondence.Framed.Windows.Carrier

/-! Bind every evaluated window to the positional typed call frame.
    The selected operands use the original parent and each saved
    coordinate at the declared position. -/
namespace Vive.Compiler.Correspondence.Framed.Windows
open Core

structure Binding where
  view : View
  carrier : Carrier
  start : Snapshot
  count : Snapshot

abbrev Binding.parent (b : Binding) := b.carrier.parent

def Binding.window (b : Binding) : CallWindow := ⟨b.view.position,b.start.saved,b.count.saved⟩

def samples (xs : List Binding) := xs.flatMap fun b => [b.start,b.count]

abbrev Coordinate.Known (x : Coordinate) (s : Frame.Script) (v : Snapshot) :=
  x.resolve s = .ok v ∧ x.direct?.all (· == x.value) = true

theorem Coordinate.Known.original {x : Coordinate} (h : x.Known s v) (direct : x.direct? = some name) :
    Capture.operand s name = .ok v.value := by
  have same : name = x.value := by simpa [direct] using h.2
  exact same.symm ▸ (Coordinate.resolved h.1).2.2.2.1

abbrev Binding.Checked (b : Binding) (plan : Plan) (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation) :=
  (Capture.operand p.script (plan.names.place b.view.parent) = .ok (.reg b.carrier.owner) ∧ b.carrier.Valid p.graph q) ∧
  inv.args[b.view.position]? = some b.parent ∧
  b.view.start.Known p.script b.start ∧ b.view.count.Known p.script b.count ∧
  b.start.Valid p q inv.pc ∧ b.count.Valid p q inv.pc

private def one (plan : Plan) (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation) (at_ : View) :
    Result {b : Binding // b.view = at_ ∧ b.Checked plan p q inv} :=
  match h : Capture.operand p.script (plan.names.place at_.parent) with
  | .ok (.reg slot) =>
    match start : at_.start.resolve p.script, count : at_.count.resolve p.script with
    | .ok a,.ok b =>
      match arg : inv.args[at_.position]? with
      | some parent => do
        let origin ← Carrier.check ⟨slot,parent⟩ p.graph q
        if written : at_.start.direct?.all (· == at_.start.value) ∧ at_.count.direct?.all (· == at_.count.value) then
          if seen : a.Valid p q inv.pc ∧ b.Valid p q inv.pc then
            .ok ⟨⟨at_,⟨slot,parent⟩,a,b⟩,rfl,⟨h,origin.down⟩,arg,⟨start,written.1⟩,⟨count,written.2⟩,seen⟩
          else .error s!"a coordinate of '{at_.parent}' may change before invocation"
        else .error s!"a coordinate of '{at_.parent}' has a different lexical value"
      | none => .error s!"missing window argument position {at_.position}"
    | .error e,_ | _,.error e => .error e
  | _ => .error s!"missing window parent '{at_.parent}'"

private def bindViews (plan : Plan) (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation) :
    (xs : List View) → Result {bs : List Binding // bs.map Binding.view = xs ∧ ∀ b ∈ bs, b.Checked plan p q inv}
  | [] => .ok ⟨[],rfl,by simp⟩
  | x::xs => do
    let h ← one plan p q inv x
    let tail_ ← bindViews plan p q inv xs
    return ⟨h.val::tail_.val,by simp [h.property.1,tail_.property.1],List.forall_mem_cons.mpr ⟨h.property.2,tail_.property.2⟩⟩

abbrev Layout (plan : Plan) (src : Frame.Source) (p : Frame.Order.Program) (q : CheckedProc)
    (inv : Invocation) (rows : List Binding) :=
  (InvocationPlan.namedCall plan.target src p inv).toOption = some (InvocationPlan.Invocation.operation inv) ∧
  rows.map Binding.view = plan.args.views ∧ rows.map Binding.window = inv.windows ∧
    (inv.windows.map (·.position)).Nodup ∧ (samples rows).Pairwise (fun x y => x.ready ≤ y.first) ∧
    ∀ b ∈ rows, b.Checked plan p q inv

def beginAt (xs : List Binding) (last : Nat) := (xs.head?.map (fun b => b.start.first)).getD last

abbrev Sequence (xs : List Binding) (p : Frame.Order.Program) (last : Nat) :=
  let low := beginAt xs last
  low ≤ last ∧ Frame.Order.Increasing p low last ∧ ∀ x ∈ samples xs, low ≤ x.first

def Plan.Valid (plan : Plan) (src : Frame.Source) (p : Frame.Order.Program) (q : CheckedProc) :=
  ∃ inv rows, plan.call p.script = .ok inv ∧ Layout plan src p q inv rows ∧ Sequence rows p inv.pc

def Plan.check (plan : Plan) (src : Frame.Source) (p : Frame.Order.Program) (q : CheckedProc) :
    Result (PLift (plan.Valid src p q)) := do
  match found : plan.call p.script with
  | .error e => throw e
  | .ok inv =>
    let ⟨rows,origin,detail⟩ ← bindViews plan p q inv plan.args.views
    if same : (InvocationPlan.namedCall plan.target src p inv).toOption = some (InvocationPlan.Invocation.operation inv) then
      if uses : rows.map Binding.window = inv.windows ∧ (inv.windows.map (·.position)).Nodup then
        if ordered : (samples rows).Pairwise (fun x y => x.ready ≤ y.first) then
          if once : Sequence rows p inv.pc then return ⟨inv,rows,found,⟨same,origin,uses.1,uses.2,ordered,detail⟩,once⟩
          else throw "window coordinate evaluation can repeat or skip a lexical position"
        else throw "window coordinates are out of source order"
      else throw "changed the windows of the selected call"
    else throw "changed the target of the window call"

def all (src : Frame.Source) (p : Frame.Order.Program) (q : CheckedProc) :
    (xs : List Plan) → Result (PLift (∀ site ∈ xs, site.Valid src p q))
  | [] => .ok ⟨by simp⟩
  | x::xs => do
    let h ← (x.check src p q).mapError (fun e => s!"{x.target}: {e}")
    let rest ← all src p q xs
    return ⟨List.forall_mem_cons.mpr ⟨h.down,rest.down⟩⟩

end Vive.Compiler.Correspondence.Framed.Windows
