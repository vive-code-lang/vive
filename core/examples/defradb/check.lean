import Vive.TxnCursor
import Vive.Elaborate

/-! Executable, library-defined transaction/cursor clients. Run from core/:
    lake build Vive.TxnCursor
    lake env lean examples/defradb/check.lean
The fixtures use the ordinary source IR consumed by `Elaborate.infer`.
They require no transaction/cursor cases in the compiler. -/
namespace Vive.TxnCursor.Examples

abbrev Proc := Elaborate.SourceProc Ty Op Unit
abbrev Source := Elaborate.Source Ty Op Unit

/-- The current row is released before advancing, cancelling, or closing.
    A cancellation observed by the scan returns the still-open transaction. -/
def scan : Proc := ⟨openTxn, (openTxn, openTxn), [
  .prim .openCursor 1 1,
  .prim .poll 2 8,
  .prim .nextRow 3 6,
  .prim .readRow 4 4,
  .prim .releaseRow 5 5,
  .jump 1,
  .prim .closeCursor 7 7,
  .ret true,
  .prim .closeCursor 9 9,
  .ret false]⟩

def recover : Proc := ⟨pending, (settled, settled), [
  .prim (.protocol (.invoke .reconcile)) 1 2,
  .prim (.protocol (.finish .applied)) 4 4,
  .prim (.protocol (.invoke .abandon)) 3 3,
  .prim (.protocol (.finish .unapplied)) 4 4,
  .ret true]⟩

/-- A cancelled caller can return failure after recovery even when its commit
    applied. Cancellation changes the caller result, not the remote outcome. -/
def worker : Proc := ⟨openTxn, (settled, settled), [
  .call () 3 1 4,
  .prim .poll 2 4,
  .prim (.protocol (.invoke .submit)) 3 6,
  .prim (.protocol (.finish .applied)) 9 9,
  .prim (.protocol (.invoke .abandon)) 5 5,
  .prim (.protocol (.finish .unapplied)) 10 10,
  .prim .poll 7 8,
  .call () 4 9 10,
  .call () 4 10 10,
  .ret true,
  .ret false]⟩

def parent : Proc := ⟨openTxn, (settled, settled), [
  .fork () 1 2 1 2, .ret true, .ret false]⟩

def sibling : Proc := ⟨empty, (empty, empty), [.ret true]⟩

def source : Source := [parent, worker, sibling, scan, recover]

def checked := Elaborate.infer rules source
#guard checked.isOk

private def edit (proc pc : Nat) (instruction : Language.Instr Op Unit) : Source :=
  source.modify proc fun p => {p with blocks := p.blocks.set pc instruction}

private def rejectedAt (s : Source) (proc pc : Nat) : Bool :=
  match Elaborate.infer rules s with
  | .error err => err.proc == proc && err.block == some pc
  | .ok _ => false

-- These are rejected while inferring the offending operation's input state.
#guard rejectedAt (edit 3 3 (.prim .nextRow 4 6)) 3 3
#guard rejectedAt (edit 3 3 (.prim .closeCursor 4 4)) 3 3
#guard rejectedAt (edit 3 1 (.prim (.protocol (.invoke .submit)) 2 8)) 3 1
#guard rejectedAt (edit 3 3 (.ret true)) 3 3
#guard rejectedAt (edit 3 1 (.ret true)) 3 1
#guard rejectedAt (edit 1 6 (.prim (.protocol (.invoke .submit)) 3 6)) 1 6
#guard rejectedAt (edit 1 6 (.prim (.protocol (.invoke .abandon)) 5 5)) 1 6
#guard rejectedAt (edit 1 6 (.prim (.protocol (.finish .unapplied)) 10 10)) 1 6
#guard rejectedAt (edit 1 6 (.ret false)) 1 6

-- The empty sibling cannot receive a duplicate transaction owner.
#guard rejectedAt (source.modify 2 fun p => {p with entry := openTxn}) 0 0

private def tick (event : Event := {}) (path : List Bool := [true]) : Language.Turn Event :=
  {env := event, path}

private def initial (rows : List Nat := [7, 11]) : Local :=
  {transaction := some 17, snapshot := rows}

private def run (s : Source) (turns : List (Language.Turn Event)) (rows : List Nat := [7, 11]) :=
  Language.run runtime (s.map Elaborate.SourceProc.blocks) (.active 0 0 (initial rows)) {} turns

private def start := [tick, tick {} [false]]
private def ack := tick {network := some ⟨true, true⟩}
private def cancel := tick {cancel := true, network := some ⟨false, false⟩}
private def timeout := tick {cancel := true}
private def lost (delivered : Bool) := tick {network := some ⟨delivered, false⟩}

private structure Result where
  success : Bool
  read : List Nat
  transaction : Option Nat
  cursor : Option (List Nat)
  borrowed : Option Nat
  applied : Nat
  receipts : List Resource.Receipt
  deriving DecidableEq, Repr

private def result (turns : List (Language.Turn Event)) (rows : List Nat := [7, 11]) :=
  (run source turns rows).bind fun (m, g) => m.result?.map fun (b, x) =>
    Result.mk b x.read x.transaction x.remaining x.borrowed g.applied g.receipts

#guard decide (result (start ++ List.replicate 100 ack) =
  some ⟨true, [7, 11], none, none, none, 1, [⟨17, .finish⟩]⟩)

-- End-of-cursor is distinct from a row, even on an empty snapshot.
#guard decide (result (start ++ List.replicate 100 ack) [] =
  some ⟨true, [], none, none, none, 1, [⟨17, .finish⟩]⟩)

#guard decide (result (start ++ List.replicate 100 cancel) =
  some ⟨false, [], none, none, none, 0, [⟨17, .abort⟩]⟩)

-- Cancellation arrives with the first row borrowed. Release executes before
-- the next poll observes it, and the cursor closes before the transaction aborts.
#guard decide (result (start ++ List.replicate 5 tick ++ List.replicate 100 cancel) =
  some ⟨false, [7], none, none, none, 0, [⟨17, .abort⟩]⟩)

private def awaiting (delivered : Bool) :=
  start ++ List.replicate 18 tick ++ [lost delivered, timeout, tick]

private def leaf : Language.Machine Local Unit → Option (Nat × Nat × Local)
  | .active f pc x => some (f, pc, x)
  | .calling _ _ _ _ _ child | .joining _ _ _ _ child _ => leaf child
  | .returned _ _ => none

private def pendingView (turns : List (Language.Turn Event)) :=
  (run source turns).map fun (m, g) =>
    (leaf m, handles m, g.applied, g.receipts)

-- Delivered commit, lost acknowledgment: still one owner, no terminal receipt.
#guard pendingView (awaiting true) =
  some (some (4, 0, {initial with remaining := none, read := [7, 11]}), [17], 1, [])

-- Repeated timeout/cancellation events cannot turn Pending into rollback.
#guard pendingView (awaiting true ++ List.replicate 100 timeout) = pendingView (awaiting true)
#guard pendingView (awaiting false ++ List.replicate 100 timeout) = pendingView (awaiting false)

#guard decide (result (awaiting true ++ List.replicate 100 ack) =
  some ⟨false, [7, 11], none, none, none, 1, [⟨17, .finish⟩]⟩)

#guard decide (result (awaiting false ++ List.replicate 100 ack) =
  some ⟨false, [7, 11], none, none, none, 0, [⟨17, .abort⟩]⟩)

-- The rejected retry really duplicates the external effect when run unchecked.
private def retry := edit 1 6 (.prim (.protocol (.invoke .submit)) 3 6)
#guard ((run retry (start ++ List.replicate 18 tick ++ [lost true] ++
  List.replicate 100 ack)).map fun (_, g) => g.applied) = some 2

end Vive.TxnCursor.Examples
