import Vive.LowLevel

/-! One reference interpreter and observation format for the low-level CLI and
the native differential runner. The source checker does not depend on these
host choices. -/
namespace Vive.LowLevel

open Language
open Standard (Cut Local Event Shared)

structure RunOptions where
  allocation : Bool := true
  branch : Bool := true
  deny : Option (Nat × Nat) := none
  channelIO : Bool := true
  cancel : Bool := false
  deliver : Bool := true
  ack : Bool := true

def RunOptions.parse (cfg : RunOptions) : List String → Frontend.Result RunOptions
  | [] => return cfg
  | "--allocation-fails" :: rest => parse {cfg with allocation := false} rest
  | "--branch-false" :: rest => parse {cfg with branch := false} rest
  | "--cancel" :: rest => parse {cfg with cancel := true} rest
  | "--undelivered" :: rest => parse {cfg with deliver := false} rest
  | "--lost-ack" :: rest => parse {cfg with ack := false} rest
  | "--channel-io-error" :: rest => parse {cfg with channelIO := false} rest
  | "--deny" :: bank :: epoch :: rest => do
    if cfg.deny.isSome then throw "--deny may only be supplied once"
    let some b := bank.toNat? | throw "expected bank number"
    let some n := epoch.toNat? | throw "expected epoch number"
    unless b < 2^64 && n < 2^64 do throw "bank or epoch exceeds a word"
    parse {cfg with deny := some (b,n)} rest
  | flag :: _ => throw s!"invalid run option '{flag}'"

/-- Each fork alternates between its children until one returns. Successive
bits of the tick choose among nested forks. -/
private def choose (tick : Nat) : Machine X C → List Bool
  | .calling _ _ _ _ _ child => choose tick child
  | .joining _ _ _ _ (.returned _ _) r => false :: choose tick r
  | .joining _ _ _ _ l (.returned _ _) => true :: choose tick l
  | .joining _ _ _ _ l r =>
    if tick % 2 == 0 then true :: choose (tick / 2) l else false :: choose (tick / 2) r
  | _ => []

/-- Locate the instruction this scheduler turn will execute. Allocation failure
depends on its bank and epoch, even when nested inside a fork. -/
private def activeAt : Machine Local Cut → List Bool → Option (Nat × Nat × Local)
  | .active f pc x, _ => some (f,pc,x)
  | .calling _ _ _ _ _ child, path => activeAt child path
  | .joining _ _ _ _ l r, side :: path => activeAt (if side then l else r) path
  | _, _ => none

private def turn (p : StandardFrontend.Checked) (cfg : RunOptions)
    (tick : Nat) (m : Machine Local Cut) : Turn Event := Id.run do
  let path := choose tick m
  let denied := do
    let (f, pc, x) ← activeAt m path
    let .prim (.inl (.system op)) _ _ ← fetch p.image f pc | none
    let (dst, length, issue) ← match op with
      | .allocate dst length => some (dst, length, true)
      | .grow dst length => some (dst, length, false)
      | _ => none
    let row ← x.1.1[dst]?
    let count ← length.eval x.1.1
    return count.toNat > (2^64 - 1) / 8 || (issue && row.next ≥ 2^64 - 1) ||
      cfg.deny == some (row.bank, row.next)
  return ⟨path, cfg.branch, (cfg.allocation && !denied.getD false, cfg.channelIO), 1,
    ⟨some ⟨cfg.deliver, cfg.ack⟩, cfg.cancel⟩⟩

/-- Only fixed ASCII field names and status/action tags enter JSON strings.
All program-supplied values are unsigned integers. -/
private def token (name : String) := "\"" ++ name ++ "\""

private def jsonArray {α : Type} (render : α → String) (xs : List α) :=
  "[" ++ String.intercalate "," (xs.map render) ++ "]"

private def jsonObject (fields : List (String × String)) :=
  "{" ++ String.intercalate "," (fields.map fun (key, value) => token key ++ ":" ++ value) ++ "}"

private def rowJson (row : System.Row) : String :=
  let value := match row.val with | .word w => toString w.toNat | _ => "null"
  jsonObject [("word", value), ("saved", jsonArray (toString ∘ UInt64.toNat) row.saved),
    ("receipts", jsonArray toString row.receipts), ("next", toString row.next), ("bank", toString row.bank)]

private def receiptJson (r : Resource.Receipt) : String :=
  let action := match r.action with | .abort => "abort" | .finish => "finish" | .dispose => "dispose"
  jsonObject [("id", toString r.id), ("action", token action)]

private def observe (a : Grants) (ok : Bool) (x : Local) (g : Shared 3) : String := Id.run do
  let mut fields := []
  if a.ends.tx || a.ends.rx then
    let values := jsonArray (toString ∘ UInt64.toNat ∘ Protocol.Value.bits)
    let fifo := g.1.2
    fields := [("channel", jsonObject [("sent", values fifo.sent), ("received", values fifo.received),
      ("discarded", values fifo.discarded)])]
  if a.publication then
    fields := ("publication", x.2.1.elim "null" (toString ∘ AtomicLibrary.Local.value)) :: fields
  fields := ("status", token (if ok then "ok" else "err")) :: ("rows", jsonArray rowJson x.1.1) :: fields
  if a.transaction then
    let txn := g.2.2
    fields := ("transaction", jsonObject [("receipts", jsonArray receiptJson txn.receipts),
      ("applied", toString txn.applied)]) :: fields
  return jsonObject fields

private def execute (p : StandardFrontend.Checked) (e : Executable p) (cfg : RunOptions) :
    Nat → Nat → Machine Local Cut → Shared 3 → Frontend.Result String
  | _, _, .returned ok x, g => return observe e.grants ok x g
  | 0, tick, _, _ => throw s!"execution has not returned after {tick} steps"
  | fuel+1, tick, m, g => do
    let some (next,h) := step (Standard.runtime 1 Standard.ticket) p.image (turn p cfg tick m) m g
      | throw "low-level reference machine faulted"
    execute p e cfg fuel (tick+1) next h

def runProgram (p : StandardFrontend.Checked) (cfg : RunOptions := {}) : Frontend.Result String := do
  let e ← checkExecutable p
  execute p e cfg 100000 0 (.active e.mainId 0 (e.initial 17)) e.shared

end Vive.LowLevel
