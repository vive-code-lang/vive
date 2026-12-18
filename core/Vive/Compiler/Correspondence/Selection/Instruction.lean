-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Selection.Inputs
import Vive.Core.Check.Arguments
import Vive.Core.Check.Continuation
import Vive.Core.Check.Resolve.Scalar
import Vive.Core.Check.Integer
import Vive.Core.Check.Resolve.References
import Vive.Core.IR.Object.Selection
import Vive.Core.Instantiation.Callees
import Vive.Core.TypeLayout
import Vive.Core.TypeSyntax
import Vive.Core.ValueInputs
import Vive.Source.Call

/-! Interpret calls from the admitted definitions and policy rows. The
    comparison never takes a body or an implementation choice from the
    linked output. Only its list of concrete worker names is a proposal. -/
namespace Vive.Compiler.Correspondence.Selection
open Core

/-- Apply priority across all contributing units. In particular an exact
    binding from a dependency wins over a local default. -/
def choose (rows : MethodTable) (requested : ProcInstance) : Option ProcInstance :=
  let bs := rows.filterMap fun (n,row) => if n == requested.name then some row else none
  if bs.isEmpty then some requested else
  let exact := bs.findSome? fun b => b.targets.lookup requested.types
  let receiver := bs.findSome? fun b => b.receiverTarget? requested.types
  let family := bs.findSome? fun b => b.familyTarget? requested.types
  let worker := fun name types =>
    match rows.findSome? (fun (n,b) => if name == n then b.targets.lookup types else none) with
    | some selected => ProcInstance.mk selected []
    | none => ⟨name,types⟩
  exact.map (fun n => ⟨n,[]⟩) <|> receiver.map (fun n => worker n requested.types.tail) <|>
    (if bs.any (·.hasDefault) then some requested else family.map fun (n,ts) => worker n ts)

def target (src : Inputs) (linked : Checked) (named : Names) (requested : ProcInstance) : Option String := do
  let choice ← choose src.bindings requested
  let actual ← (linked.selectMethod requested).toOption
  guard (actual == choice)
  let sym ← symbolOf named choice
  guard (instanceOf named sym == some choice)
  return sym

theorem target_selected (h : target src linked named request = some symbol) :
    ∃ i, choose src.bindings request = some i ∧ linked.selectMethod request = .ok i ∧
      symbolOf named i = some symbol ∧ instanceOf named symbol = some i := by
  unfold target at h
  cases request_ : choose src.bindings request <;> simp [request_,bind,Option.bind] at h
  rename_i choice
  cases checked : linked.selectMethod request <;> simp [checked,Except.toOption] at h
  rename_i actual
  by_cases same : actual = choice
  · subst actual
    cases assigned : symbolOf named choice <;> simp [guard,assigned,Option.bind] at h
    rename_i dest
    by_cases roundtrip : instanceOf named dest = some choice
    · simp [guard,roundtrip,Option.bind] at h
      subst dest
      exact ⟨choice,rfl,rfl,assigned,roundtrip⟩
    · simp [guard,roundtrip,Option.bind] at h
  · simp [guard,same,Option.bind] at h

/-- Reconstruct the geometry of a typed view from the admitted element
    and nominal record definitions. Only substitution can change it. -/
def specializedObject (src : Inputs) (d : Proc) (args : List (String × Ty))
    (op : ObjectOp Nat Arg) : Option (ObjectOp Nat Arg) := do
  if let .view dst parent pos count _ := op then
    if args.isEmpty then return op
    let opening ← (ObjectShape.opening src.records
      ((Check.slotAt d parent).ty.subst args) ((Check.slotAt d dst).ty.subst args)).toOption
    return .view dst parent pos count opening
  if let .project dst parent index pr := op then
    let .view _ outer := (Check.slotAt d parent).ty | none
    let geometry ← match (Check.slotAt d dst).ty with
      | .view _ elem => (ObjectShape.projection src.records (outer.subst args) (elem.subst args) pr.path).toOption
      | .bytes | .mutbytes | .packedBytes .. => (ObjectShape.selectWindow src.records (outer.subst args) none pr.path).toOption
      | _ => none
    return .project dst parent index geometry
  let place ← match op with
    | .read _ v .. | .write v .. => pure v
    | _ => return op
  let .view _ elem := (Check.slotAt d place).ty | none
  let ty := elem.subst args
  if ty == elem then return op
  let shape ← (ObjectShape.ofType src.records ty).toOption
  match op with
  | .read dst v i _ => return .read dst v i shape
  | .write v i s _ => return .write v i s shape
  | _ => return op

/-- View strides and explicit layout queries have become word assignments.
    Match their source operands and the original literal before substituting. -/
def specializedLiteral (src : Inputs) (d : Proc) (args : List (String × Ty))
    (pc dst : Nat) (old : UInt64) : Option UInt64 := do
  if args.isEmpty then return old
  let some line := d.body[pc]? | return old
  match line.words with
  | "read.place" :: out :: view :: "stride" :: edge =>
    guard (Check.Continuation.parse edge).isOk
    let scope := Check.OperandScope.ofProc d
    guard ((← (scope.typed out .word).toOption) == dst)
    let ty := (scope.slot (← (scope.index view).toOption)).ty
    let .view _ elem := ty | do
      guard ((Check.viewStride? src.records ty).bind Except.toOption == some old.toNat)
      return old
    let formal ← (ObjectShape.layoutOf src.records elem).toOption
    guard (formal.size == old.toNat)
    let actual ← (ObjectShape.layoutOf src.records (elem.subst args)).toOption
    let size := actual.size
    guard (size < UInt64.size)
    return size.toUInt64
  | op :: out :: spelling :: edge =>
    let some query := Source.LayoutQuery.fromOp? op | return old
    let some [t] := line.resolvedCall | none
    guard (TypeExpr.read (SourceSlots.operandLabel spelling)).isOk
    guard (Check.Continuation.parse edge).isOk
    let scope := Check.OperandScope.ofProc d
    guard ((← (scope.typed out .word).toOption) == dst)
    guard ((← (TypeLayout.measure src.records t query).toOption) == old)
    (TypeLayout.measure src.records (t.subst args) query).toOption
  | _ => return old

private def numericArg (target : Ty) : OpenArg Nat → Option Arg
  | .reg i => some (.reg i)
  | .value n => some (.lit (intWord n))
  | .endpoint upper => do
    let domain ← target.intDomain?
    return .lit (intWord (if upper then domain.hi else domain.lo))

/-- Allocation has already selected a home for each read. Substitution
    changes the scalar type and its bounds, preserving operand order. -/
def specializedScalar (d : Proc) (subst : List (String × Ty)) (dst : Nat)
    (fn : OpenFn) (args : List (OpenArg Nat)) : Option ScalarInstr := do
  let ty := fun i => (Check.slotAt d i).ty.subst subst
  let target := ty dst
  let source := ty ((args.findSome? OpenArg.reg?).getD dst)
  let inputs ← args.mapM (numericArg target)
  match fn with
  | .integer f =>
    let out ← if f.compares then pure IntDomain.word else target.intDomain?
    if let some p := f.floatSource? source then
      let [.reg i] := inputs | none
      return .toInt p out i
    let input ← (if f.shifts then target else source).intDomain?
    guard (inputs.length == if f.unary then 1 else 2)
    return .integer ⟨f,input.rep,out⟩ inputs.head! (inputs[1]?.getD (.lit 0))
  | .floating f =>
    let .fp p := if f == .bits then source else target | none
    match f,inputs with
    | .bits,[.reg i] => return .bits p i
    | .fromBits,[a] => return .fromBits p a
    | .fromBits,[a,b] => return .fromBits p (if p == .binary32 then a else b)
    | .ofInt,[a] =>
      let t := match a with | .lit _ => Ty.word | .reg i => ty i
      return .ofInt p (← t.intDomain?).rep a
    | .convert,[.reg i] =>
      let .fp q := source | none
      return if p == q then .copy i else .convert q p i
    | .neg,[.reg i] => return .neg p i
    | .sqrt,[.reg i] => return .sqrt p i
    | .add,[.reg i,.reg j] => return .binary p .add i j
    | .sub,[.reg i,.reg j] => return .binary p .sub i j
    | .mul,[.reg i,.reg j] => return .binary p .mul i j
    | .div,[.reg i,.reg j] => return .binary p .div i j
    | .fma,[.reg i,.reg j,.reg k] => return .fma p i j k
    | _,_ => none

/-- A generic call still counts the same elements after substitution.
    Their concrete layout supplies the byte offset multiplier. -/
def specializedWindows (src : Inputs) (d : Proc) (bindings : List (String × Ty))
    (slots : List Nat) (ws : List CallWindow) : Option (List CallWindow) :=
  if bindings.isEmpty then some ws else ws.mapM fun w => do
    let ty := (Check.slotAt d slots[w.position]!).ty
    if !ty.isTypedView then return w
    guard ((Check.projectionStride src.records ty).toOption == some w.stride)
    let stride ← (Check.projectionStride src.records (ty.subst bindings)).toOption
    return {w with stride}

def instruction (src : Inputs) (linked : Checked) (named : Names)
    (d : Proc) (args : List (String × Ty)) (pc : Nat) : Instr → Option Instr
  | .step (.call n ts xs ws) y z => do
    let windows ← specializedWindows src d args xs ws
    (target src linked named (.ofCall n ts args)).map fun sym => .step (.call sym [] xs windows) y z
  | ins@(.step (.scalar dst (.copy s)) y z) =>
    let ty := (Check.slotAt d s).ty
    if ty != .word && ty.subst args == .word then some (.step (.set dst (.reg s)) y z)
    else some ins
  | .step (.openScalar dst fn operands) y z =>
    (specializedScalar d args dst fn operands).map fun op => .step (.scalar dst op) y z
  | .step (.object op) y z =>
    (specializedObject src d args op).map fun resolved => .step (.object resolved) y z
  | .step (.set dst (.lit value)) y z =>
    (specializedLiteral src d args pc dst value).map fun size => .step (.set dst (.lit size)) y z
  | ins => some ins

end Vive.Compiler.Correspondence.Selection
