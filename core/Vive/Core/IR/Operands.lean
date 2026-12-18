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

-- List actions in constructor order. A role visits a slot, a function
-- visits a typed operand, and _ preserves metadata. An explicit arm
-- can inspect another field or visit the operands in a different order.
section
open Lean
set_option compiler.extract_closed false
@[noinline] private def operandFields (s : Ident) (p : Term) : MacroM (Term × Term) := do
  let `($ctor:term $actions:term*) := p | return (p,p)
  let args ← actions.mapM fun (action : Term) => do
    let v ← withFreshMacroScope `(operand)
    if let `(_) := action then return (v,v)
    let call := match action with
      | `(.$_:ident) => Syntax.mkApp s #[action,v]
      | _ => Syntax.mkApp action #[v]
    return (v,← `((← $call)))
  let (patterns,values) := args.unzip
  return (Syntax.mkApp ctor patterns, Syntax.mkApp ctor values)

local macro_rules
| `(visitRoles $s:ident $op:ident [$xs:term,*]) => do
  let rows ← xs.getElems.mapM fun (p : Term) => do
    if let `((fun | $pat:term => $body:term)) := p then return (pat,body)
    let (args,values) ← match p with
      | `($outer:term ($ctor:term)) => do
        let (l,r) ← operandFields s ctor
        pure (Syntax.mkApp outer #[l],Syntax.mkApp outer #[r])
      | _ => operandFields s p
    return (args, ← `(do return $values))
  let (patterns,results) := rows.unzip
  `(match $op:ident with $[| $patterns:term => $results:term]*)
set_option compiler.extract_closed true

@[specialize inst] def ScalarOp.traverse [inst : Monad m] (s : S → m T) (w : A → m B) :
    ScalarOp S A → m (ScalarOp T B) := fun op =>
  visitRoles s op [
    .integer _ w w,
    .copy s,
    .tag s _,
    .project s _,
    .boolSet _,
    .boolXor s s,
    .wordOfBool s,
    .octetOfWord w,
    .wordOfOctet s,
    .fromBits _ w,
    .bits _ s,
    .ofInt _ _ w,
    .toInt _ _ s,
    .convert _ _ s,
    .neg _ s,
    .sqrt _ s,
    .binary _ _ s s,
    .fma _ s s s]

/-- The source resolver, SSA builder and frame lowering share this operand
    vocabulary. Bank numbers, record fields and formal positions are indices
    in their own namespaces and are never renamed as values. A loan
    takes the address of its backing slot, even when an equal value
    is available in another slot. -/
@[specialize inst] def Operation.traverse [inst : Monad m] (s : IR.Role → S → m T) (w : A → m B) :
    Operation S A → m (Operation T B) := fun op =>
  visitRoles s op [
    .destination (.prepare .write w),
    .destination (.claim .write .address w),
    -- The ticket identifies the receiver by its declared slot name.
    .destination (.fill .address .take .take),
    .destination (.cancel .address .take),
    .destination (.finish .write .take),
    .lend .write .address _ _,
    (fun | .restore a v n t edit => do
      let loan ← s .read v
      return .restore (← s (if edit then .write else .read) a) loan n t edit),
    .object (.fill .write .read _),
    .object (.beginPrefix .write _),
    .object (.openPrefix .write .take _),
    .object (.closePrefix .write .take _),
    .object (.pushPrefix .update .take _),
    .object (.popPrefix .update .write),
    .object (.reborrow .write .address),
    .object (.view .write .address w w _),
    .object (.project .write .address w _),
    .object (.read .write .read w _),
    .object (.write .update w .read _),
    .joinStart,
    .choice,
    .boolEq .read .read,
    .host (.field .write .read _ _ _),
    .host (.get .write .address w),
    .host (.shareBytes .write .address),
    .host (.table .write .address (List.mapM (s .address))),
    .host (.textEq .read .read),
    .protocol (.channel _),
    .protocol (.publication _),
    .protocol (.transaction _),
    .protocol (.sendWord _ .read),
    .protocol (.recvWord _ .write),
    .bank (.save _ w),
    .bank (.restore .write _),
    .bank (.copy .update w .read w w),
    .bank (.views .update _),
    .bank (.cleanup),
    (fun | .endLoans loans => return .endLoans (← loans.mapM (s .clear))),
    .clear .clear,
    .scalar .write (ScalarOp.traverse (s .read) w),
    .set .write w,
    .countZeros _ .write w,
    .bin _ .write w w,
    .divmod .write .write w w,
    .cmp _ w w,
    .select _ .write w w w w,
    .lookup .update _,
    .move .take .write,
    .drop .take,
    .inject .write _ (List.mapM (s .take)),
    (fun | .caseOf a tag fields borrowed => return .caseOf (← s (if borrowed then .address else .take) a) tag (← fields.mapM (s .write)) borrowed),
    (fun | .openWindow ⟨dst,src,start,count,series⟩ => do
      let dst ← s .write dst
      let src ← s .address src
      let start ← w start
      let count ← w count
      let series ← series.mapM fun v => do return ⟨← w v.pitch, ← w v.rows, ← w v.index⟩
      return .openWindow ⟨dst,src,start,count,series⟩),
    .pack .write (List.mapM (s .take)),
    .unpack .take (List.mapM (s .write)),
    .alloc .write w,
    .fromWords .write (List.mapM w),
    .store .update w w,
    .load .write .read w,
    .byteLoad .write .read w _,
    .octetLoad .write .read w _,
    .octetFind .write .read .read _,
    .byteStore .update w w _,
    .openSpan .write .address w w,
    .openSlice .write .address w w,
    .equalViews .write .read .read,
    .borrow .write .address _,
    .borrowCell .write .address w,
    .relateRefs _ .write .read .read,
    .init .write w,
    .reserve .update w,
    .shrinkTo .update w,
    .len .write .read,
    .capacity .write .read,
    .cellStorage .write .take _,
    .cellNew .write .take,
    .cellTake .take .write,
    .exchangeField .update w _ .update,
    .put .update .take,
    .take .update .write,
    .exchange .update w .update,
    .swap .update w w,
    .copyWithin .update w w w,
    .extendWithin .update w w,
    .reverseRange .update w w,
    .copyFromSlice .update w w .read,
    .fillRange .update (Option.mapM w) w .read,
    .appendSlice .update .read,
    .compactOpen .write .take w,
    .compactClose .write .take,
    .compactNext .update .write,
    .compactNextBack .update .write,
    .compactKeep .update .take,
    .compactLast .write .address,
    .releaseEmpty .take,
    .sinit .write w,
    .slen .write .read,
    .scap .write .read,
    .smask .write .read w,
    .sfind .write .read w w,
    .shas .read w,
    .sput .update w .take,
    .stake .update w .write,
    .smove .update w .update w,
    .smoveWithin .update w w w,
    .srotate .update w w w,
    -- Structural keys become call actuals. The helper requires the original
    -- available home, and reflexive equality depends on its identity.
    .hash .write .address,
    .hashRef .write .read,
    .equal .address .address,
    .compareKeys .write .address .address,
    .openScalar .write _ (List.mapM (OpenArg.traverse (s .read))),
    (fun | .call name types args windows => do
      let actuals ← args.mapM (s .actual)
      let ranges ← windows.mapM fun v => do return ⟨v.position, ← w v.start, ← w v.count, v.stride⟩
      return .call name types actuals ranges)]

end

/-- Share the pure instruction dispatch across SSA and optimizer renamings. -/
@[noinline] def Operation.mapOperands (s : IR.Role → S → T) (w : A → B) (op : Operation S A) :
    Operation T B := Id.run (op.traverse (m := Id) s w)

/-- These operations can reach frame slots outside the explicit operand list. -/
abbrev Operation.implicitFrame (op : Operation S A) : Bool :=
  op matches .bank _ | .protocol _ | .choice | .joinStart

/-- Fold over exactly the same operand roles without retaining a rebuilt
    operation. Keeping the fold separate avoids specializing the instruction
    dispatch for each data-flow domain. -/
@[noinline] def Operation.foldOperands (op : Operation S A) (init : σ)
    (slot : σ → IR.Role → S → σ) (word : σ → A → σ) : σ :=
  let visitSlot := fun role i => show StateM σ S from do modify (slot · role i); return i
  let visitWord := fun a => show StateM σ A from do modify (word · a); return a
  ((inline (op.traverse visitSlot visitWord)).run init).2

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

@[noinline] private def foldBulk (op : Operation S A) (init : σ)
    (slot : σ → IR.Role → S → σ) (word : σ → A → σ) : σ :=
  match op with
  | .scalar d expr =>
    let read := fun i state => (i,slot state .read i)
    let use := fun a state => (a,word state a)
    ((inline (expr.traverse (m := StateM σ) read use)).run (slot init .write d)).2
  | .endLoans ids => ids.foldl (fun s i => slot s .clear i) init
  | .call _ _ args windows =>
    let state := args.foldl (fun s i => slot s .actual i) init
    windows.foldl (fun s w => word (word s w.start) w.count) state
  | _ => op.foldOperands init slot word

@[csimp] private theorem foldBulk_eq : @Operation.foldOperands = @foldBulk := by
  funext S A σ op init slot word
  cases op <;> try rfl
  case endLoans ids =>
    exact map_state ids (fun i state => (i,slot state .clear i)) init
  case call name types args windows =>
    let actual := fun (i : S) state => (i,slot state .actual i)
    let window := fun (w : CallRange A) state => (w,word (word state w.start) w.count)
    change ((windows.mapM (m := StateM σ) window).run ((args.mapM (m := StateM σ) actual).run init).2).2 = _
    rw [map_state,map_state]
    rfl

end Vive.Core
