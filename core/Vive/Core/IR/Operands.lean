-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operation

namespace Vive.Core.IR

/-- A primitive changes its outputs only on success. A call can return new
    actuals on either exit. Taking an operand also ends its lifetime. -/
inductive Role where
  | read | write | update | take | clear | address | actual
  deriving BEq, Repr

end Vive.Core.IR

namespace Vive.Core

/-- Does more than one formal refer to this caller slot? -/
def repeatedSlots (args : List Nat) (slot : Nat) : Bool :=
  args.count slot > 1

section
open Lean
set_option compiler.extract_closed false

-- The single payload of each of these constructors is itself an instruction.
-- Compose its fields directly, preserving the original monadic action order.
private def delegated (ty : Name) : Option (Unit → Operand.Fields) :=
  [(`DestinationOp,DestinationOp.fieldRoles),(`ObjectOp,ObjectOp.fieldRoles),
    (`HostView.Operation,HostView.Operation.fieldRoles),(`IR.BankOp,IR.BankOp.fieldRoles),
    (`Vive.Std.ProtocolOp,Std.ProtocolOp.fieldRoles)].lookup ty

private partial def operandAction (s w many : Ident) (scalar : Option Term) (name : Name) : MacroM Term := do
  let .str col key := name | Macro.throwUnsupported
  if col == `List || col == `Option then
    let mapM := if col == `List then many else mkIdent (col ++ `mapM)
    return ← `($mapM $(← operandAction s w many scalar (Name.mkSimple key)))
  if name == `word then return w
  if name == `ScalarOp then return scalar.get!
  if name == `OpenArg then return ← `(fun arg => OpenArg.traverse ($s .read) arg)
  if name == `CallRange then
    return ← `(fun v => do return ⟨v.position, ← $w v.start, ← $w v.count, v.stride⟩)
  if scalar.isNone then return s
  `($s .$(mkIdent name):ident)

private def ctorTerm (name : Name) : MacroM Term := `(.$(mkIdent name):ident)

private def mapFields (m : Term) (s w many : Ident) (scalar : Option Term) (op : Term)
    (custom : List (Name × Term) := []) : MacroM Term := do
  let row := fun (wrap : Term → Term) (ctor : Name) (fields : List (Name × Term)) => do
    let args ← fields.toArray.mapM fun (role,v) => do
      if role == .anonymous then return v
      `((← $(← operandAction s w many scalar role) $v))
    let value := wrap (Syntax.mkApp (← ctorTerm ctor) args)
    `(do pure (f := $m) $value)
  if scalar.isNone then return ← Operand.onFields ScalarOp.fieldRoles op (row id)
  Operand.onFields Operation.fieldRoles op (fun ctor fields => do
    if let [(ty,v)] := fields then
      if let some inner := delegated ty then
        let outer ← ctorTerm ctor
        return ← Operand.onFields inner v (row fun x => Syntax.mkApp outer #[x])
    row id ctor fields) custom

local macro_rules
| `(scalarFields $m:ident $s:ident $w:ident $op:ident) =>
  mapFields m s w (mkIdent `List.mapM) none op
| `(walkFields ($m:term) $s:ident $w:ident $many:ident ($scalar:term) $op:ident) => do
  -- These roles depend on flags or on the components of a window.
  let window ← `(fun ⟨dst,src,start,count,series⟩ => do
    let dst ← $s:ident .write dst
    let src ← $s:ident .address src
    let start ← $w:ident start
    let count ← $w:ident count
    let series ← series.mapM fun v => do return ⟨← $w v.pitch, ← $w v.rows, ← $w v.index⟩
    return .openWindow ⟨dst,src,start,count,series⟩)
  let restore ← `(fun a v n t edit => do
    let loan ← $s:ident .read v
    return .restore (← $s (if edit then .write else .read) a) loan n t edit)
  let openCase ← `(fun a tag fields borrowed => do
    return .caseOf (← $s (if borrowed then .address else .take) a) tag (← $many ($s .write) fields) borrowed)
  mapFields m s w many (some scalar) op [(`openWindow,window),(`restore,restore),(`caseOf,openCase)]
set_option compiler.extract_closed true

@[specialize inst] def ScalarOp.traverse [inst : Monad m] (s : S → m T) (w : A → m B) :
    ScalarOp S A → m (ScalarOp T B) := fun op =>
  scalarFields m s w op

/-- The source resolver, SSA builder and frame lowering share this operand
    vocabulary. Bank numbers, record fields and formal positions are indices
    in their own namespaces and are never renamed as values. A loan
    takes the address of its backing slot, even when an equal value
    is available in another slot. -/
@[specialize inst] def Operation.traverse [inst : Monad m] (s : IR.Role → S → m T) (w : A → m B) :
    Operation S A → m (Operation T B) := fun op =>
  walkFields (m) s w List.mapM (ScalarOp.traverse (s .read) w) op

/-- Share the pure instruction dispatch across SSA and optimizer renamings. -/
@[noinline] def Operation.mapOperands (s : IR.Role → S → T) (w : A → B) (op : Operation S A) :
    Operation T B := Id.run (op.traverse (m := Id) s w)

/-- These operations can reach frame slots outside the explicit operand list. -/
abbrev Operation.implicitFrame (op : Operation S A) : Bool :=
  op matches .bank _ | .protocol _ | .choice | .joinStart

@[inline] private def discardList (visit : α → StateM σ β) (xs : List α) : StateM σ (List β) :=
  fun init => ([],xs.foldl (fun state arg => (visit arg state).2) init)

/-- Fold over exactly the same operand roles without retaining a rebuilt
    operation. Keeping the fold separate avoids specializing the instruction
    dispatch for each data-flow domain. -/
@[noinline] def Operation.foldOperands (op : Operation S A) (init : σ)
    (slot : σ → IR.Role → S → σ) (word : σ → A → σ) : σ :=
  let visitSlot := fun role i => show StateM σ S from do modify (slot · role i); return i
  let visitWord := fun a => show StateM σ A from do modify (word · a); return a
  ((inline (op.traverse visitSlot visitWord)).run init).2

@[noinline] private def foldBulk (op : Operation S A) (init : σ)
    (slot : σ → IR.Role → S → σ) (word : σ → A → σ) : σ :=
  let visitSlot : IR.Role → S → StateM σ S := fun role i state => (i, slot state role i)
  let visitWord : A → StateM σ A := fun a state => (a, word state a)
  let expr : StateM σ (Operation S A) :=
    walkFields (StateM σ) visitSlot visitWord discardList
      (fun f => inline (ScalarOp.traverse (visitSlot .read) visitWord f)) op
  (expr.run init).2

end

theorem OpenArg.reads_state (xs : List (OpenArg S)) (visit : S → StateM σ T) (init : σ) :
    ((xs.mapM (OpenArg.traverse visit)).run init).2 = (((OpenArg.reads xs).mapM visit).run init).2 := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons]
    cases x with
    | reg i =>
      simp only [OpenArg.reads, List.filterMap_cons, OpenArg.reg?, List.mapM_cons]
      exact ih (visit i init).2
    | value _ | endpoint _ => exact ih init

private theorem map_state (xs : List α) (visit : α → StateM σ β) (init : σ) :
    ((xs.mapM visit).run init).2 = xs.foldl (fun state x => (visit x state).2) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact ih _

/-- Discarding the rebuilt lists preserves the order of visits and their final state. -/
@[csimp] private theorem foldBulk_eq : @Operation.foldOperands = @foldBulk := by
  funext S A σ op init slot word
  cases op
  case' destination a | object a | bank a | host a | protocol a => cases a
  case' openWindow w => cases w
  all_goals try rfl
  case call name types args windows =>
    let actual := fun (i : S) state => (i,slot state .actual i)
    let window := fun (w : CallRange A) state => (w,word (word state w.start) w.count)
    change ((windows.mapM (m := StateM σ) window).run ((args.mapM (m := StateM σ) actual).run init).2).2 = _
    rw [map_state,map_state]
    rfl

  case openScalar d _ args =>
    exact map_state _ (OpenArg.traverse (m := StateM σ) (fun i state => (i,slot state .read i))) _
  all_goals first
    | exact map_state _ (fun i state => (i,slot state _ i)) _
    | exact map_state _ (fun a state => (a,word state a)) _

end Vive.Core
