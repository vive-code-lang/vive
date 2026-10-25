import Vive.SourceFiles
import Vive.Native

open Vive

private structure Options where
  allocation : Bool := true
  branch : Bool := true
  deny : Option (Nat × Nat) := none

private def options (opts : Options) : List String → Except String Options
  | [] => .ok opts
  | "--allocation-fails" :: tail => options {opts with allocation := false} tail
  | "--branch-false" :: tail => options {opts with branch := false} tail
  | "--deny" :: bank :: epoch :: tail => do
    if opts.deny.isSome then throw "--deny may only be supplied once"
    let some bank := bank.toNat? | throw "expected bank number"
    let some epoch := epoch.toNat? | throw "expected epoch number"
    unless bank < 2^64 && epoch < 2^64 do throw "bank or epoch exceeds a word"
    options {opts with deny := some (bank, epoch)} tail
  | _ => .error "expected --allocation-fails, --branch-false, or --deny BANK EPOCH"

/-- Schedule the left child until it returns. Each child has a disjoint bank
    slice, so a denial by bank and epoch is independent of scheduling order. -/
private def focus : Language.Machine System.State Nat → List Bool × Option (Nat × Nat × System.State)
  | .active f pc x => ([], some (f, pc, x))
  | .returned .. => ([], none)
  | .calling _ _ _ _ _ child => focus child
  | .joining _ _ _ _ (.returned ..) right => let (p,x) := focus right; (false :: p, x)
  | .joining _ _ _ _ left _ => let (p,x) := focus left; (true :: p, x)

private def turn (p : Frontend.Checked) (cfg : Options) (m : Language.Machine System.State Nat) :
    Language.Turn Bool := Id.run do
  let (path, node) := focus m
  let denied := do
    let (f, pc, x) ← node
    let .prim op _ _ ← Language.fetch p.image f pc | none
    let (d, n, issue) ← match op with
      | .allocate s n => some (s, n, true)
      | .grow s n => some (s, n, false)
      | _ => none
    let row ← x[d]?
    let count ← n.eval x
    -- The native allocator refuses a byte count or next epoch that does not fit LP64.
    return count.toNat > (2^64 - 1) / 8 || (issue && row.next ≥ 2^64 - 1) ||
      cfg.deny == some (row.bank, row.next)
  return ⟨path, cfg.branch, cfg.allocation && !denied.getD false⟩

private def observe (ok : Bool) (rows : System.State) : String :=
  let texts := rows.map fun row =>
    let word := match row.val with | .word n => toString n | _ => "null"
    let receipts := String.intercalate "," (row.receipts.map toString)
    let saved := String.intercalate "," (row.saved.map toString)
    "{" ++ s!"\"bank\":{row.bank},\"next\":{row.next},\"word\":{word},\"receipts\":[{receipts}],\"saved\":[{saved}]" ++ "}"
  "{" ++ s!"\"status\":\"{if ok then "ok" else "err"}\",\"rows\":[{String.intercalate "," texts}]" ++ "}"

private def runRef (p : Frontend.Checked) (cfg : Options) :
    Nat → Language.Machine System.State Nat → Except String String
  | _, .returned ok rows => .ok (observe ok rows)
  | 0, _ => .error "reference run reached its 100,000-step limit"
  | fuel + 1, machine => do
    let some (next, _) := Language.step System.runtime p.image (turn p cfg machine) machine ()
      | throw "raw System machine faulted"
    runRef p cfg fuel next

private def reference (source : String) (flags : List String) : Except String String := do
  let p ← Frontend.compile source
  let e ← Frontend.checkExecutable p
  let cfg ← options {} flags
  runRef p cfg 100000 (.active e.mainId 0 (System.initial e.decl.entry.length))

def main (args : List String) : IO UInt32 := do
  let (path, action) ← match args with
    | [path] => pure (path, Native.compile)
    | "reference" :: path :: flags => pure (path, fun src => reference src flags)
    | _ =>
      IO.eprintln "usage: nativeC FILE | nativeC reference FILE [flags]"
      return 2
  match action (← Vive.readSource path) with
  | .ok out => IO.println out; return 0
  | .error err => IO.eprintln s!"{path}: {err}"; return 1
