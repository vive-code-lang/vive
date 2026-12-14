import Lean.Data.Json
import Vive.Compiler.Load
import Vive.Compiler.Scheduler
import Vive.Language
import Vive.Runtime.State
import Vive.Compiler.RowAdapter

namespace Vive.ForkPlan
open Language

structure Targets where
  ff : Nat
  ft : Nat
  tf : Nat
  tt : Nat
  deriving Repr

def Targets.select (k : Targets) : Bool → Bool → Nat
  | false, false => k.ff | false, true => k.ft | true, false => k.tf | true, true => k.tt

def Targets.table (k : Targets) : List Nat := [k.ff, k.ft, k.tf, k.tt]

theorem Targets.table_at (k : Targets) (left right : Bool) :
    k.table[2 * left.toNat + right.toNat]? = some (k.select left right) := by
  cases left <;> cases right <;> rfl

/-- Use the combined bit, one child's bit or the complete table according to
    which destination names the caller actually distinguishes. -/
inductive Route where
  | both (no yes : Nat) | left (no yes : Nat) | right (no yes : Nat) | table

def Targets.route (k : Targets) : Route :=
  if k.ff = k.ft ∧ k.ff = k.tf then .both k.ff k.tt
  else if k.ff = k.ft ∧ k.tf = k.tt then .left k.ff k.tf
  else if k.ff = k.tf ∧ k.ft = k.tt then .right k.ff k.ft
  else .table

def Route.target (k : Targets) (left right : Bool) : Route → Nat
  | .both no yes => if left && right then yes else no
  | .left no yes => if left then yes else no
  | .right no yes => if right then yes else no
  | .table => k.select left right

theorem Targets.route_target (k : Targets) (left right : Bool) :
    k.route.target k left right = k.select left right := by
  unfold route
  split <;> (try split) <;> (try split) <;> cases left <;> cases right <;>
    simp_all [Route.target, select] <;> omega

/-- Each continuation is an already-checked procedure. A tail call checks both
    its input and its two ordinary return states against the enclosing caller. -/
def admits (rules : Rules T Op Cut) (p : Program T Op Cut) (parent : Proc T Op Cut)
    (input : T) (cut : Cut) (left right : Nat) (k : Targets) : Bool :=
  (rules.split cut input).any fun parts => p[left]?.any fun l => p[right]?.any fun r =>
    rules.fits parts.1 l.entry && rules.fits parts.2 r.entry &&
    both fun bl => both fun br => (rules.join cut (pick l.exits bl) (pick r.exits br)).any fun u =>
      checkBlock rules p parent u (.tail (k.select bl br))

private theorem selected {test : Bool → Bool} (h : both test = true) (b : Bool) : test b = true := by
  cases b <;> simp_all [both]

theorem admitted_target {rules : Rules T Op Cut} {p : Program T Op Cut} {parent l r : Proc T Op Cut}
    {input lt rt : T} {cut : Cut} {left right : Nat} {k : Targets}
    (accepted : admits rules p parent input cut left right k = true)
    (split : rules.split cut input = some (lt, rt)) (hl : p[left]? = some l) (hr : p[right]? = some r)
    (bl br : Bool) :
    ∃ u, rules.join cut (pick l.exits bl) (pick r.exits br) = some u ∧
      checkBlock rules p parent u (.tail (k.select bl br)) = true := by
  simp only [admits, split, hl, hr, Option.any_some, Bool.and_eq_true] at accepted
  have edge := selected (selected accepted.2 bl) br
  cases h : rules.join cut (pick l.exits bl) (pick r.exits br) with
  | none => simp [h] at edge
  | some u => exact ⟨u, rfl, by simpa [h] using edge⟩

/-- Once both children have returned in a common world, the existing Core model
    can join their concrete states at the selected continuation. Either ordinary
    return of that continuation fits the enclosing procedure. -/
theorem ordinary_join {rules : Rules T Op Cut} {rt : Runtime X Op Cut E G}
    {m : Model D T X Cut G} (laws : Laws rules rt m) {p : Program T Op Cut}
    {parent l r : Proc T Op Cut} {input lt st : T} {cut : Cut} {left right : Nat}
    {k : Targets} (accepted : admits rules p parent input cut left right k = true)
    (split : rules.split cut input = some (lt, st)) (hl : p[left]? = some l)
    (hr : p[right]? = some r) (bl br : Bool) {d dl dr : D} (family : m.family cut d dl dr)
    {x y : X} {g : G} (leftState : m.rep dl (pick l.exits bl) x g)
    (rightState : m.rep dr (pick r.exits br) y g) (world : m.world g) :
    ∃ cal z, p[k.select bl br]? = some cal ∧ rt.join cut x y = some z ∧
      m.rep d cal.entry z g ∧ ∀ b, rules.fits (pick cal.exits b) (pick parent.exits b) = true := by
  obtain ⟨u, hj, edge⟩ := admitted_target accepted split hl hr bl br
  cases hc : p[k.select bl br]? with
  | none => simp [checkBlock, hc] at edge
  | some cal =>
    have entryAndExits : rules.fits u cal.entry = true ∧
        (both fun b => rules.fits (pick cal.exits b) (pick parent.exits b)) = true := by
      simpa [checkBlock, hc] using edge
    obtain ⟨z, joined, state⟩ := laws.recombine hj family leftState rightState world
    exact ⟨cal, z, rfl, joined, laws.widen entryAndExits.1 state, selected entryAndExits.2⟩

private def heapOnly (p : Model.Scheduler.Checked) := p.core.all fun proc => proc.blocks.all fun (_, ins) =>
  match ins with
  | .prim (.inl (.system _)) _ _ => true
  | .prim .. => false
  | _ => true

private def symbol (i : Nat) := s!"join_proc_{i}"

private def render (cut left right : Nat) (k : Targets) (route : Route) : String :=
  let args := s!"({symbol left}, {symbol right}, rows, words, {cut})"
  let call := fun id => s!"return {symbol id}(rows, words);"
  let branch := fun (test : String) (no yes : Nat) =>
    [s!"  if ({test}) {call yes}", "  " ++ call no]
  let twoBits := "fork_status" ++ args
  let body := match route with
    | .both no yes => branch ("vv_rt_fork" ++ args) no yes
    | .left no yes => branch (twoBits ++ " & 2u") no yes
    | .right no yes => branch (twoBits ++ " & 1u") no yes
    | .table =>
      [s!"  switch ({twoBits})" ++ " {"] ++
      (k.table.zipIdx.map fun (id, n) => s!"    case {n}: {call id}") ++
      ["  }", "  __builtin_unreachable();"]
  String.intercalate "\n" <| ["extern uint8_t fork_status(vv_rt_procedure, vv_rt_procedure, struct vive_row *, uint64_t *, size_t);",
    "static bool joined(struct vive_row *rows, uint64_t *words) {"] ++ body ++ ["}"]

/-- Emit the dispatch and the procedure bodies it actually reaches. -/
def lower (program : Vive.Core.Checked) (p : Model.Scheduler.Checked) (caller : Proc Standard.Ctx Standard.Op Standard.Cut)
    (input : Standard.Ctx) (cut : Standard.Cut) (left right : Nat) (k : Targets) (fullTable : Bool) : Except String String :=
  if admits Standard.rules p.core caller input cut left right k then
    do
      let units ← (left :: right :: k.table).eraseDups.mapM fun id => Compiler.RowAdapter.unit program p.names[id]! (symbol id) false
      let bodies := String.intercalate "\n" (Compiler.RowAdapter.header :: units)
      let code := render cut.1.1 left right k (if fullTable then .table else k.route)
      return bodies ++ "\n" ++ code ++ "\nbool vive_checked_join(struct vive_row *rows, uint64_t *words) {\n" ++
        "  bool ok = joined(rows, words);\n#if VIVE_OBSERVE\n" ++ s!"  vv_rt_collect_receipts(rows, {input.1.1.length});" ++ "\n#endif\n  return ok;\n}\n"
  else .error "worker inputs, an outcome's continuation entry, or its returns do not fit"

theorem lower_admitted {program : Vive.Core.Checked} {p : Model.Scheduler.Checked} {caller input cut left right k fullTable c}
    (emitted : lower program p caller input cut left right k fullTable = .ok c) :
    admits Standard.rules p.core caller input cut left right k = true := by
  unfold lower at emitted
  split at emitted
  · assumption
  · cases emitted

private def site (p : Model.Scheduler.Checked) (parent : Nat) : Except String
    (Proc Standard.Ctx Standard.Op Standard.Cut × Standard.Ctx × Standard.Cut) := do
  let some caller := p.core[parent]? | throw "unknown parent"
  let anchors := caller.blocks.filterMap fun (state, ins) => match ins with
    | .fork cut .. => some (state, cut) | _ => none
  let [anchor] := anchors | throw "expected one fork site in the parent"
  return (caller, anchor)

/-- Apply the same source-level privacy and nominal-frame checks as ordinary calls.
    The heap-only filter restricts the lab to its nonblocking fork adapter. -/
def emit (program : Vive.Core.Checked) (p : Model.Scheduler.Checked) (parent left right : Nat) (k : Targets) (fullTable : Bool) : Except String String := do
  unless heapOnly p do throw "prototype supports only the heap primitive library"
  let (caller, input, cut) ← site p parent
  let some source := p.symbols[parent]? | throw "unknown source procedure"
  let check := fun (id : Nat) (slots : List Nat) => do
    let some target := p.symbols[id]? | throw "unknown procedure"
    if target.isPrivate && source.origin != target.origin then
      throw s!"private procedure '{target.name}' is defined in {target.origin}"
    Core.Check.checkFrameArgs (.ofProc source) target target [] (slots.map (·,none)) target.args
  let slots := List.range source.args.length
  check left (slots.take cut.1.1)
  check right (slots.drop cut.1.1)
  for target in k.table do check target slots
  lower program p caller input cut left right k fullTable

private abbrev World := Standard.Shared 3
private def rt := Standard.runtime 1 Standard.ticket

/-- The fixture is heap-only and acyclic. Use ordinary Core instructions for
    the workers and destination, carrying the world through either serial order. -/
private def runProc (p : Model.Scheduler.Checked) (id : Nat) (x : Standard.Local) (g : World) := do
  let turn : Turn Standard.Event := ⟨[], true, (true, true), 1, ⟨some ⟨true, true⟩, false⟩⟩
  let (result, g') ← Language.run rt p.image (.active id 0 x) g (List.replicate 64 turn)
  return (← result.result?, g')

private def reference (p : Model.Scheduler.Checked) (cut : Standard.Cut) (left right : Nat) (k : Targets)
    (l r reverse : Bool) : Option Lean.Json := do
  let flags := fun bank (v : Bool) => { System.Row.empty bank with
    val := .word v.toNat.toUInt64, saved := if bank == 3 then [83] else [] }
  let rows := [← (System.Row.empty 0).alloc? 1, flags 1 l, ← (System.Row.empty 2).alloc? 1, flags 3 r]
  let grants : Vive.Runtime.Service.Grants := ⟨4, {}, false, false⟩
  let x : Standard.Local := ((rows, {owned := {}}), none, none)
  let (xl, xr) ← rt.split cut x
  let (a, b, g) ← if reverse then do
    let (b, g) ← runProc p right xr grants.shared
    let (a, g) ← runProc p left xl g
    pure (a, b, g)
  else do
    let (a, g) ← runProc p left xl grants.shared
    let (b, g) ← runProc p right xr g
    pure (a, b, g)
  let joined ← rt.join cut a.2 b.2
  let ((ok, exit), _) ← runProc p (k.select a.1 b.1) joined g
  let data ← exit.1.1.mapM fun row => do
    guard (row.val == .vacant)
    return Lean.Json.mkObj [("bank", Lean.toJson row.bank), ("next", Lean.toJson row.next),
      ("word", .null), ("saved", Lean.toJson (row.saved.map UInt64.toNat)), ("receipts", Lean.toJson row.receipts)]
  return Lean.Json.mkObj [("status", .str (if ok then "ok" else "err")), ("rows", .arr data.toArray)]

inductive Mode where
  | code | reference | table
  deriving BEq

private abbrev Plan := Mode → String → String → String → List String → Except String String

private def process (program : Vive.Core.Checked) (p : Model.Scheduler.Checked)
    (names : Source.FileNames) : Plan := fun mode parent left right targets => do
  let find := fun name => Frontend.nameIndex "procedure" (names.symbol name) p.names
  let [ff, ft, tf, tt] ← targets.mapM find | throw "expected four continuations in ff ft tf tt order"
  let parent ← find parent
  let left ← find left
  let right ← find right
  let k : Targets := ⟨ff, ft, tf, tt⟩
  let code ← emit program p parent left right k (mode == .table)
  if mode != .reference then return code
  let (_, _, cut) ← site p parent
  let mut rows := #[]
  for l in [false, true] do for r in [false, true] do for reverse in [false, true] do
    let some result := reference p cut left right k l r reverse | throw "reference worker or continuation failed"
    rows := rows.push (Lean.Json.mkObj [("left", Lean.toJson l), ("right", Lean.toJson r),
      ("rightFirst", Lean.toJson reverse), ("result", result)])
  return (Lean.Json.arr rows).compress

private def load (source : String) : IO Plan := do
  let path ← IO.FS.realPath source
  let files ← Source.load path
  let modules ← IO.ofExcept files.modules
  let program ← IO.ofExcept (Compiler.check modules)
  let some model := Compiler.Scheduler.certify program | throw (IO.userError "outside the heap scheduler model")
  return process program model (files.names.getD path.toString {})

def compile (mode : Mode) (source parent left right : String) (targets : List String) : IO String := do
  IO.ofExcept <| (← load source) mode parent left right targets

def batch (source requests : String) : IO Unit := do
  let plan ← load source
  for line in (← IO.FS.readFile requests).splitOn "\n" do
    if line.isEmpty then continue
    let parent :: left :: right :: targets := line.splitOn " " | throw (IO.userError "bad request")
    IO.println (if (plan .code parent left right targets).isOk then "ok" else "refused")

end Vive.ForkPlan

def main (args : List String) : IO Unit := do
  if let ["batch", source, requests] := args then return ← Vive.ForkPlan.batch source requests
  let (mode, rest) := match args with
    | "reference" :: xs => (Vive.ForkPlan.Mode.reference, xs)
    | "table" :: xs => (.table, xs)
    | xs => (.code, xs)
  let source :: parent :: left :: right :: targets := rest |
    throw (IO.userError "expected [table|reference] FILE PARENT LEFT RIGHT FF FT TF TT")
  IO.print (← Vive.ForkPlan.compile mode source parent left right targets)
