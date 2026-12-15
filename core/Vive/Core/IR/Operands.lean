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

@[specialize inst] def ScalarOp.traverse [inst : Monad m] (s : S → m T) (w : A → m B) :
    ScalarOp S A → m (ScalarOp T B)
  | .integer op a b => return .integer op (← w a) (← w b)
  | .copy a => return .copy (← s a)
  | .tag a b => return .tag (← s a) b
  | .project a path => return .project (← s a) path
  | .boolSet b => pure (.boolSet b)
  | .boolXor a b => return .boolXor (← s a) (← s b)
  | .wordOfBool a => return .wordOfBool (← s a)
  | .octetOfWord a => return .octetOfWord (← w a)
  | .wordOfOctet a => return .wordOfOctet (← s a)
  | .fromBits p a => return .fromBits p (← w a)
  | .bits p a => return .bits p (← s a)
  | .ofInt p r a => return .ofInt p r (← w a)
  | .toInt p d a => return .toInt p d (← s a)
  | .convert p q a => return .convert p q (← s a)
  | .neg p a => return .neg p (← s a)
  | .sqrt p a => return .sqrt p (← s a)
  | .binary p f a b => return .binary p f (← s a) (← s b)
  | .fma p a b c => return .fma p (← s a) (← s b) (← s c)

/-- The source resolver, SSA builder and frame lowering share this operand
    vocabulary. Bank numbers, record fields and formal positions are indices
    in their own namespaces and are never renamed as values. A loan
    takes the address of its backing slot, even when an equal value
    is available in another slot. -/
@[specialize inst] def Operation.traverse [inst : Monad m] (s : IR.Role → S → m T) (w : A → m B) :
    Operation S A → m (Operation T B)
  | .destination (.prepare d n) => return .destination (.prepare (← s .write d) (← w n))
  | .destination (.claim d a i) => return .destination (.claim (← s .write d) (← s .address a) (← w i))
  -- The ticket identifies the receiver by its declared slot name.
  | .destination (.fill a d e) => return .destination (.fill (← s .address a) (← s .take d) (← s .take e))
  | .destination (.cancel a d) => return .destination (.cancel (← s .address a) (← s .take d))
  | .destination (.finish d a) => return .destination (.finish (← s .write d) (← s .take a))
  | .lend v a n t => return .lend (← s .write v) (← s .address a) n t
  | .restore a v n t edit => do
    let loan ← s .read v
    return .restore (← s (if edit then .write else .read) a) loan n t edit
  | .object (.fill d e n) => return .object (.fill (← s .write d) (← s .read e) n)
  | .object (.beginPrefix d n) => return .object (.beginPrefix (← s .write d) n)
  | .object (.openPrefix d a n) => return .object (.openPrefix (← s .write d) (← s .take a) n)
  | .object (.closePrefix d a n) => return .object (.closePrefix (← s .write d) (← s .take a) n)
  | .object (.pushPrefix a e n) => return .object (.pushPrefix (← s .update a) (← s .take e) n)
  | .object (.popPrefix a e) => return .object (.popPrefix (← s .update a) (← s .write e))
  | .object (.reborrow d a) => return .object (.reborrow (← s .write d) (← s .address a))
  | .object (.view d a i n shape) => return .object (.view (← s .write d) (← s .address a) (← w i) (← w n) shape)
  | .object (.project d a i shape) => return .object (.project (← s .write d) (← s .address a) (← w i) shape)
  | .object (.read d a i shape) => return .object (.read (← s .write d) (← s .read a) (← w i) shape)
  | .object (.write a i v shape) => return .object (.write (← s .update a) (← w i) (← s .read v) shape)
  | .joinStart => pure .joinStart
  | .choice => pure .choice
  | .boolEq a b => return .boolEq (← s .read a) (← s .read b)
  | .host (.field d a rec field i) => return .host (.field (← s .write d) (← s .read a) rec field i)
  | .host (.get d a i) => return .host (.get (← s .write d) (← s .address a) (← w i))
  | .host (.shareBytes d s0) => return .host (.shareBytes (← s .write d) (← s .address s0))
  | .host (.table d h rows) => return .host (.table (← s .write d) (← s .address h) (← rows.mapM (s .address)))
  | .host (.textEq a b) => return .host (.textEq (← s .read a) (← s .read b))
  | .protocol (.channel op) => pure (.protocol (.channel op))
  | .protocol (.publication op) => pure (.protocol (.publication op))
  | .protocol (.transaction op) => pure (.protocol (.transaction op))
  | .protocol (.sendWord wait a) => return .protocol (.sendWord wait (← s .read a))
  | .protocol (.recvWord wait d) => return .protocol (.recvWord wait (← s .write d))
  | .bank (.save n a) => return .bank (.save n (← w a))
  | .bank (.restore d n) => return .bank (.restore (← s .write d) n)
  | .bank (.copy d i a j n) => return .bank (.copy (← s .update d) (← w i) (← s .read a) (← w j) (← w n))
  | .bank (.views a body) => return .bank (.views (← s .update a) body)
  | .bank .cleanup => pure (.bank .cleanup)
  | .endLoans loans => return .endLoans (← loans.mapM (s .clear))
  | .clear d => return .clear (← s .clear d)
  | .scalar d expr => return .scalar (← s .write d) (← expr.traverse (s .read) w)
  | .set d a => return .set (← s .write d) (← w a)
  | .countZeros f d a => return .countZeros f (← s .write d) (← w a)
  | .bin f d a b => return .bin f (← s .write d) (← w a) (← w b)
  | .divmod q r a b => return .divmod (← s .write q) (← s .write r) (← w a) (← w b)
  | .cmp f a b => return .cmp f (← w a) (← w b)
  | .select f d a b yes no => return .select f (← s .write d) (← w a) (← w b) (← w yes) (← w no)
  | .lookup i table => return .lookup (← s .update i) table
  | .move a d => return .move (← s .take a) (← s .write d)
  | .drop a => return .drop (← s .take a)
  | .inject d tag fields => return .inject (← s .write d) tag (← fields.mapM (s .take))
  | .caseOf a tag fields borrowed => return .caseOf (← s (if borrowed then .address else .take) a) tag (← fields.mapM (s .write)) borrowed
  | .openWindow ⟨dst,src,start,count,series⟩ => do
    let dst ← s .write dst
    let src ← s .address src
    let start ← w start
    let count ← w count
    let series ← series.mapM fun v => do return ⟨← w v.pitch, ← w v.rows, ← w v.index⟩
    return .openWindow ⟨dst,src,start,count,series⟩
  | .pack d fields => return .pack (← s .write d) (← fields.mapM (s .take))
  | .unpack a fields => return .unpack (← s .take a) (← fields.mapM (s .write))
  | .alloc d n => return .alloc (← s .write d) (← w n)
  | .fromWords d xs => return .fromWords (← s .write d) (← xs.mapM w)
  | .store a i v => return .store (← s .update a) (← w i) (← w v)
  | .load d a i => return .load (← s .write d) (← s .read a) (← w i)
  | .byteLoad d a i l => return .byteLoad (← s .write d) (← s .read a) (← w i) l
  | .octetLoad d a i l => return .octetLoad (← s .write d) (← s .read a) (← w i) l
  | .octetFind d a b rev => return .octetFind (← s .write d) (← s .read a) (← s .read b) rev
  | .byteStore a i v l => return .byteStore (← s .update a) (← w i) (← w v) l
  | .openSpan d a i n => return .openSpan (← s .write d) (← s .address a) (← w i) (← w n)
  | .openSlice d a i n => return .openSlice (← s .write d) (← s .address a) (← w i) (← w n)
  | .equalViews d a b => return .equalViews (← s .write d) (← s .read a) (← s .read b)
  | .borrow d a path => return .borrow (← s .write d) (← s .address a) path
  | .borrowCell d a i => return .borrowCell (← s .write d) (← s .address a) (← w i)
  | .relateRefs f d a b => return .relateRefs f (← s .write d) (← s .read a) (← s .read b)
  | .init d n => return .init (← s .write d) (← w n)
  | .reserve a n => return .reserve (← s .update a) (← w n)
  | .shrinkTo a n => return .shrinkTo (← s .update a) (← w n)
  | .len d a => return .len (← s .write d) (← s .read a)
  | .capacity d a => return .capacity (← s .write d) (← s .read a)
  | .cellStorage d a n => return .cellStorage (← s .write d) (← s .take a) n
  | .cellNew a e => return .cellNew (← s .write a) (← s .take e)
  | .cellTake a e => return .cellTake (← s .take a) (← s .write e)
  | .exchangeField a i f e => return .exchangeField (← s .update a) (← w i) f (← s .update e)
  | .put a e => return .put (← s .update a) (← s .take e)
  | .take a e => return .take (← s .update a) (← s .write e)
  | .exchange a i e => return .exchange (← s .update a) (← w i) (← s .update e)
  | .swap a i j => return .swap (← s .update a) (← w i) (← w j)
  | .copyWithin a i j k => return .copyWithin (← s .update a) (← w i) (← w j) (← w k)
  | .extendWithin a i j => return .extendWithin (← s .update a) (← w i) (← w j)
  | .reverseRange a i n => return .reverseRange (← s .update a) (← w i) (← w n)
  | .copyFromSlice d i j a => return .copyFromSlice (← s .update d) (← w i) (← w j) (← s .read a)
  | .fillRange d i j a =>
    return .fillRange (← s .update d) (← i.mapM w) (← w j) (← s .read a)
  | .appendSlice d a => return .appendSlice (← s .update d) (← s .read a)
  | .compactOpen d a i => return .compactOpen (← s .write d) (← s .take a) (← w i)
  | .compactClose d a => return .compactClose (← s .write d) (← s .take a)
  | .compactNext a d => return .compactNext (← s .update a) (← s .write d)
  | .compactNextBack a d => return .compactNextBack (← s .update a) (← s .write d)
  | .compactKeep a e => return .compactKeep (← s .update a) (← s .take e)
  | .compactLast d a => return .compactLast (← s .write d) (← s .address a)
  | .releaseEmpty a => return .releaseEmpty (← s .take a)
  | .sinit d n => return .sinit (← s .write d) (← w n)
  | .slen d a => return .slen (← s .write d) (← s .read a)
  | .scap d a => return .scap (← s .write d) (← s .read a)
  | .smask d a i => return .smask (← s .write d) (← s .read a) (← w i)
  | .sfind d a i n => return .sfind (← s .write d) (← s .read a) (← w i) (← w n)
  | .shas a i => return .shas (← s .read a) (← w i)
  | .sput a i e => return .sput (← s .update a) (← w i) (← s .take e)
  | .stake a i e => return .stake (← s .update a) (← w i) (← s .write e)
  | .smove a i b j => return .smove (← s .update a) (← w i) (← s .update b) (← w j)
  | .smoveWithin a i j k => return .smoveWithin (← s .update a) (← w i) (← w j) (← w k)
  | .srotate a i j k => return .srotate (← s .update a) (← w i) (← w j) (← w k)
  -- Structural keys become call actuals. The helper requires the original
  -- available home, and reflexive equality depends on its identity.
  | .hash d a => return .hash (← s .write d) (← s .address a)
  | .hashRef d a => return .hashRef (← s .write d) (← s .read a)
  | .equal a b => return .equal (← s .address a) (← s .address b)
  | .compareKeys d a b => return .compareKeys (← s .write d) (← s .address a) (← s .address b)
  | .openScalar d fn args =>
    return .openScalar (← s .write d) fn (← args.mapM (OpenArg.traverse (s .read)))
  | .call name types args windows => do
    let actuals ← args.mapM (s .actual)
    let ranges ← windows.mapM fun v => do return ⟨v.position, ← w v.start, ← w v.count, v.stride⟩
    return .call name types actuals ranges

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
