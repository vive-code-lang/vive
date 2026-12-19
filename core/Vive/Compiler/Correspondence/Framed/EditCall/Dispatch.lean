-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.EditCall.Roles
import Vive.Compiler.Correspondence.Framed.CallOperands
import Vive.Certification.Traversal
import Vive.Compiler.Correspondence.Framed.Grants.Check

/-! A selected storage callback uses the complete ordered operand
    row and the method instance prescribed by its lexical target. -/
namespace Vive.Compiler.Correspondence.Framed.EditCall
open Core Reference CallOperands

def Roles.values (r : Roles) (s : Slots) := (r.arguments.map (operand s)).toArray

def Opening.Issued (x : Opening) (g : Checked) (q : CheckedProc) (args : List Nat) :=
  ∀ r ∈ x.loans, r.target ∈ args ∧ Grants.Carrier g q args r.slot r.path r.target r.target (some r.method)

def Opening.check (x : Opening) (g : Checked) (q : CheckedProc) (args : List Nat) :
    Option (PLift (x.Issued g q args)) :=
  Certification.all (fun r => do
    if used : r.target ∈ args then
      let flow ← r.check g q
      let end_ ← r.seal g q
      return ⟨used,.issued r rfl rfl rfl flow.down end_.down⟩
    none) x.loans

/-- Each supplied snapshot selects the named field and remains
    available until the selected callback takes its arguments. -/
abbrev Projection.Ready (x : Projection) (p : Frame.Order.Program) (q : CheckedProc) (key : Nat) :=
  (Capture.operand p.script x.root).toOption = some (.reg x.src) ∧
  (FieldLoan.inputPath p x.src x.fields).toOption = some x.path ∧
  (Frame.Lifetime.mk (.reg x.src) (.reg x.dst) x.first key).Available p q (.selected x.kind x.path)

structure Dispatch (p : Frame.Order.Program) (q : CheckedProc) (pc : Nat) (r : Roles) where
  name : String
  types : List Ty
  args : List Nat
  yes : Nat
  no : Nat
  callee : CheckedProc
  adapter : ProcInstance
  call : q.code[pc]? = some (.step (.call name types args []) yes no)
  found : p.graph.findProc? name = some callee
  ordinary : callee.decl.nativeLeaf = none
  issued : r.toOpening.Issued p.graph q args
  projected : ∀ x ∈ r.projections, x.Ready p q r.key
  supplied : CallOperands.supplied (available p.graph q pc) args r.arguments
  requested : Selection.instanceOf p.context.named callee.decl.name = some adapter
  params : r.handler.types ≠ [] → adapter.types = r.handler.types

def dispatch (p : Frame.Order.Program) (q : CheckedProc) (r : Roles) (homes : Frame.Homes.Reader q)
    (pc : Nat) : Result (Dispatch p q pc r) :=
  match site : q.code[pc]? with
  | some (.step (.call name ts args []) y n) =>
    match found : p.graph.findProc? name with
    | some callee =>
      match requested : Selection.instanceOf p.context.named callee.decl.name with
      | some adapter =>
        if h : callee.decl.nativeLeaf.isNone ∧ supplied (availableFrom p.graph q homes.val pc) args r.arguments ∧
            (r.handler.types ≠ [] → adapter.types = r.handler.types) then do
          let some loans := r.toOpening.check p.graph q args | throw s!"different storage grants at {pc}"
          let projected ← Certification.all (fun x => if ready : x.Ready p q r.key then .ok (PLift.up ready)
            else .error s!"different storage field '{x.place}' at {pc}") r.projections
          return ⟨name,ts,args,y,n,callee,adapter,site,found,Option.isNone_iff_eq_none.mp h.1,loans.down,projected.down,
            by simpa only [available,homes.property] using h.2.1,requested,h.2.2⟩
        else .error s!"different storage operands at {pc} for '{r.handler.name}'"
      | none => .error s!"missing storage instance at {pc}"
    | none => .error s!"missing selected adapter '{name}'"
  | _ => .error s!"missing storage invocation at {pc}"

variable {p : Frame.Order.Program} {r : Roles} {pc : Nat} {q : CheckedProc}

open Source.Targets (HandlerKind)

/-- A resident editor receives one value. A child pair receives the
    owner and both windows. Only trailing roles can be forwarded. -/
abbrev HandlerFields (r : Roles) (w : Plan) (kind : HandlerKind) (decl : Proc) :=
  let supplied := w.extra.fields.drop kind.extraBounds
  let roles := w.local?.elim supplied fun fn =>
    let fields := fn.frame.formals
    supplied ++ (fields.drop (fields.length - fn.actuals.length)).map fun f => SourceSlots.operandName f.name
  let leading := if kind matches .edit then 1 else 1 + 2 * kind.roles
  let labels := Frontend.Layouts.protectedRoles decl.sourceSlots
  let roles := if labels.isEmpty then roles else roles.map (Frontend.Layouts.operand labels)
  w.written.contains ".." → (memberSlots r.layouts decl.origin labels roles).toOption = some ((decl.args.drop leading).map (·.name))

structure Bound (c : Dispatch p q pc r) (w : Plan) (kind : HandlerKind) (name : String) (decl : Proc) where
  handler : ProcInstance
  target : Selection.instanceOf p.context.named name = some handler
  binding : p.context.linked.selectMethod (.ofCall r.handler.name c.adapter.types []) = .ok handler
  fields : HandlerFields r w kind decl

def Dispatch.bind (c : Dispatch p q pc r) (w : Plan) (kind : HandlerKind) (name : String) (decl : Proc) :
    Result (Bound c w kind name decl) := do
  match h : p.context.linked.selectMethod (.ofCall r.handler.name c.adapter.types []) with
  | .error why => throw why
  | .ok chosen =>
    if same : Selection.instanceOf p.context.named name == some chosen then
      if roles : HandlerFields r w kind decl then return ⟨chosen,eq_of_beq same,h,roles⟩
      throw s!"different storage handler roles at {pc} for '{w.handler}'"
    throw s!"different storage handler '{r.handler.name}' at {pc}"

theorem Dispatch.prepare (c : Dispatch p q pc r) (width : s.size = q.decl.slots.length)
    (path : Frame.Order.Actual p.graph q policy start pc s log) : prepareCall s c.args [] = .ok (some (r.values s,[])) := by
  have eq := values c.supplied (available_holds (path.size.symm.trans width) path)
  change Except.ok (some ((c.args.map _).toArray,[])) = _
  rw [eq]
  rfl

theorem Dispatch.returns (c : Dispatch p q pc r) {s : Slots} (named : r.arguments[j]? = some (.reg i))
    (last : i ∉ c.args.drop (j+1)) (bound : i < s.size) (out : Slots) :
    (restoreArgs (moveArgs s c.args) c.args out)[i]? = some out[j]! := by
  rw [Range.restore_moved,Range.restore_at ⟨position c.supplied named,last⟩ bound]

end Vive.Compiler.Correspondence.Framed.EditCall
