import Vive.C.Word
import Vive.C.TranslationUnit
import Vive.LowLevel
import Vive.BufferExport
import Vive.NativeViews
import Vive.Optimize.Copy
import Vive.Optimize.Descriptors
import Vive.Optimize.RangeVersion
import Vive.Optimize.Plan
import Vive.Optimize.ScalarFrame
import Vive.Optimize.SilentReturns
import Vive.Optimize.Scratch
import Vive.Std.Native

/-! Linux LP64 C lowering for the common low-level language. The checker supplies
    each block's input kinds. The renderer uses those facts for cleanup, so
    native slots have no runtime ownership tag. Frames have separate contiguous arrays
    for scalar words and ownership rows.
    A callee gets a prefix, a fork gets two disjoint pieces, and returned rows
    are already in the caller's storage. The observations include the ghost
    allocation ledger used to compare this backend with the independent machine. -/
namespace Vive.Native

open Vive Language System

private abbrev Code := List String

private abbrev Body := List C.Statement

open Vive.C (go mark)

/-- Even when both successors coincide the operation can have side effects. -/
private def decideEdge (condition : String) (yes no : Nat) : Body :=
  [C.branch condition yes no]

/-- This is the static plan consumed by the emitter for a cleanup block. -/
def releases (ctx : Ctx) : List Bool := ctx.map (· == Kind.owner)

/-- Semantics of the statically selected release instructions. A scalar's value
    becomes unobservable at this edge. Scratch belongs to the bank in either case. -/
private def dispose : List Bool → State → Option State
  | [], [] => some []
  | release :: plan, row :: rest => do
    let out ← if release then row.close? else some { row with val := .vacant }
    return { out with saved := [] } :: (← dispose plan rest)
  | _, _ => none

theorem static_cleanup_correct (rows : State) :
    dispose (releases (shape rows)) rows = some (rows.map Row.kill) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    cases h : row.val <;>
      simp [shape, releases, dispose, Row.kill, Row.close?, Val.kind, Val.liveEpochs, h] at ih ⊢ <;>
      simp_all

private structure Layout where
  shared : Nat
  saved : Nat → Bool
  descriptors : List Nat

private def Layout.register (layout : Layout) (i : Nat) : String :=
  if i < layout.shared then s!"w[{i}]" else s!"s{i}"

private def systemOp (layout : Layout) (bounded : Bool) (ctx : Ctx) (yes no : Nat) (op : Op) : Body :=
  let reg := layout.register
  let word := C.word reg
  let cells := Optimize.Descriptors.cells layout.descriptors
  let length := Optimize.Descriptors.length layout.descriptors
  let guard := fun slot index =>
    if bounded then [] else [s!"if ({word index} >= {length slot}) " ++ go no]
  match op with
  | .set dst v => [s!"{reg dst} = {word v};", go yes]
  | .ctz dst a => [s!"{reg dst} = vive_ctz({word a});", go yes]
  | .bin f dst a b => [s!"{reg dst} = {C.binary f (word a) (word b)};", go yes]
  | .test cmp a b => decideEdge (C.compare cmp (word a) (word b)) yes no
  | .grow slot n => decideEdge s!"vive_grow(&r[{slot}], {word n})" yes no
  | .allocate dst length => decideEdge s!"vive_allocate(&r[{dst}], {word length})" yes no
  | .load dst src i =>
    guard src i ++ [C.Statement.text s!"{reg dst} = {cells src}[{word i}];", go yes]
  | .store dst i v =>
    guard dst i ++ [C.Statement.text s!"{cells dst}[{word i}] = {word v};", go yes]
  | .copy dst d src s n =>
    decideEdge s!"vive_copy(&r[{dst}], {word d}, &r[{src}], {word s}, {word n}, {Optimize.Copy.disjoint dst d src s n})" yes no
  | .move src dst =>
    (if ctx[src]? == some .word then [C.Statement.text s!"{reg dst} = {reg src};"] else []) ++
    [C.Statement.text "{", s!"    struct vive_row from = r[{src}];", s!"    r[{src}] = r[{dst}];",
      s!"    r[{dst}] = from;", "}", go yes]
  | .release src => [s!"vive_release(&r[{src}]);", go yes]
  | .clear _ => [go yes]
  | .cleanup =>
    (releases ctx).zipIdx.flatMap (fun (release, i) =>
      (if release then [C.Statement.text s!"vive_release(&r[{i}]);"] else []) ++
      (if layout.saved i then [C.Statement.text s!"vive_forget_saved(&r[{i}]);"] else [])) ++ [go yes]
  | .save slot v => [s!"vive_save(&r[{slot}], {word v});", go yes]
  | .restore dst slot => decideEdge s!"vive_restore(&r[{slot}], &{reg dst})" yes no
  | .views slot body => NativeViews.emit slot yes no body

/-- A procedure may keep the suffix it never passes to a callee in C locals.
Calls borrow a prefix, while a fork or cross-procedure tail shares the full
frame. A self tail jumps back to block zero with the current values. -/
private def sharedPrefix (id : Nat) (f : Proc Standard.Ctx Standard.Op Standard.Cut) : Nat :=
  f.blocks.foldl (init := 0) fun shared (_, ins) => match ins with
    | .call cut .. => max shared cut.1.1
    | .fork .. => f.entry.1.1.length
    | .tail callee => if callee == id then shared else f.entry.1.1.length
    | _ => shared

/-- A certified silent return touches neither the child's frame nor shared state.
The FIFO join keeps the right child's observations, so only an active left
child needs the ordinary call's save/restore. Both children run even on error. -/
private def forkCode (libs : Std.Native.Libraries) (entryReturns : Array (Option Bool))
    (cut left right yes no : Nat) : Body :=
  let single (call : String) (siblingOK : Bool) :=
    if siblingOK then decideEdge call yes no else [call ++ ";", go no]
  match entryReturns[left]!, entryReturns[right]! with
  | some l, some r => [go (if l && r then yes else no)]
  | none, some r => single (libs.call s!"procedure_{left}" "r, w") r
  | some l, none => single s!"procedure_{right}(r + {cut}, w + {cut})" l
  | none, none => decideEdge s!"{libs.fork}(procedure_{left}, procedure_{right}, r, w, {cut})" yes no

private def instruction (libs : Std.Native.Libraries) (entryReturns : Array (Option Bool))
    (proc : Nat) (layout : Layout) (bounded : Bool) (ctx : Standard.Ctx) :
    Instr Standard.Op Standard.Cut → Frontend.Result Body
  | .prim op yes no => do
    match ← Std.Native.lower op layout.register with
    | .system op => return systemOp layout bounded ctx.1.1 yes no op
    | .test expr => return decideEdge expr yes no
    | .step code ok => return code.map C.Statement.text ++ [go (if ok then yes else no)]
  | .jump target => return [go target]
  | .branch yes no => return decideEdge "vive_branch" yes no
  | .ret ok =>
    return ((ctx.1.1.zipIdx.drop layout.shared).filterMap fun (kind, i) =>
      if kind == .word then some (C.Statement.text s!"w[{i}] = s{i};") else none) ++ [C.Statement.text s!"return {ok};"]
  | .call _ callee yes no => return decideEdge (libs.call s!"procedure_{callee}" "r, w") yes no
  | .tail callee =>
    return [if callee == proc then go 0
      else s!"__attribute__((musttail)) return procedure_{callee}(r, w);"]
  | .fork cut left right yes no =>
    return forkCode libs entryReturns cut.1.1 left right yes no

private inductive Gate where
  | iteration (guard : Optimize.LoopVersion.Guard)
  | entry (guard : Optimize.RangeVersion.Guard)

private structure Version where
  header : Nat
  body : Optimize.LoopVersion.Region
  gate : Gate
  captures : List Nat
  elides : Nat → Optimize.Constants.Statement → Bool

private def versionFor (p : Optimize.Reach.Procedure) (owners : List Nat) : Option Version :=
  (Optimize.LoopVersion.select p).map (fun v => ⟨v.header,v.body,.iteration v.guard,v.captures owners,v.elides⟩) <|>
  (Optimize.RangeVersion.select p).map (fun v => ⟨v.region.first,v.region,.entry v.guard,[],v.elides⟩)

private def blockBody (libs : Std.Native.Libraries) (returns : Array (Option Bool)) (layout : Layout)
    (proc : Optimize.Reach.Procedure) (version : Option Version) (entryGate hot : Bool) :
    Frontend.Result Body := do
  let blocks ← proc.source.blocks.zipIdx.mapM fun ((ctx, _), pc) => do
    if hot && !version.any (·.body.contains pc) then return []
    let some stmt := proc.code[pc]! | return []
    let bounded := proc.bounded[pc]?.getD false || (hot && version.any (·.elides pc stmt))
    let stmt := version.elim stmt fun p => IR.Instruction.retarget (p.body.target p.header proc.source.blocks.length entryGate hot pc) stmt
    let label := if hot then proc.source.blocks.length + pc else pc
    let body ← instruction libs returns proc.id layout bounded ctx stmt
    return (mark label ++ ";") :: body.map ("    " ++ ·)
  return blocks.flatten

private def header (layout : Layout) (offset : Nat) (p : Version) : Body :=
  match p.gate with
  | .entry g =>
    let index := layout.register g.index
    let limit := C.word layout.register g.limit
    let length := Optimize.Descriptors.length layout.descriptors g.owner
    [mark (2 * offset + p.header) ++ ";", s!"    if ({index} <= {limit} && {limit} < {length}) " ++ go (offset + p.header),
      "    " ++ go p.header]
  | .iteration g =>
    let index := layout.register g.index
    let limit := C.word layout.register g.limit
    let lengths := g.owners.map fun s => s!"{index} < {Optimize.Descriptors.length layout.descriptors s}"
    let test := String.intercalate " && " (s!"{index} < {limit}" :: lengths)
    let separate := match g.owners with
      | [s,t] => if s != t then
          let cells := Optimize.Descriptors.cells layout.descriptors
          ["#ifdef __has_builtin", "#if __has_builtin(__builtin_assume_separate_storage)",
           s!"        __builtin_assume_separate_storage({cells s}, {cells t});", "#endif", "#endif"]
        else []
      | _ => []
    [mark (offset + p.header) ++ ";", s!"    if ({test}) " ++ "{"] ++ separate ++
      ["        " ++ go (offset + p.body.first), "    }", "    " ++ go p.header]

private def procedure (libs : Std.Native.Libraries) (entryReturns : Array (Option Bool))
    (scratch : Optimize.Scratch.Plan) (promote : Bool) (proc : Optimize.Reach.Procedure) : Frontend.Result String := do
  let id := proc.id
  let f := proc.source
  let shared := if promote then sharedPrefix id f else f.entry.1.1.length
  let layout : Layout := ⟨shared, scratch.mayHold id, Optimize.Descriptors.analyze f⟩
  let locals := (f.entry.1.1.zipIdx.drop shared).map fun (kind, i) =>
    if kind == .word then s!"    uint64_t s{i} = w[{i}];" else s!"    uint64_t s{i};"
  let plan := versionFor proc layout.descriptors
  let extra := plan.elim [] (·.captures)
  let entryGate := !extra.isEmpty || plan.any (fun p => match p.gate with | .entry _ => true | _ => false)
  let original ← blockBody libs entryReturns layout proc plan entryGate false
  let blocks ← match plan with
    | none => pure original
    | some p => do
      let offset := f.blocks.length
      let first := (if entryGate then 2 else 1) * offset + p.header
      let entry := if p.header == 0 then ["    " ++ go first] else []
      let hotLayout := {layout with descriptors := layout.descriptors ++ extra}
      let fast ← blockBody libs entryReturns hotLayout proc plan entryGate true
      let region := header hotLayout offset p ++ fast
      let region := if !extra.isEmpty then
        [mark first ++ ";", "    {"] ++ (Optimize.Descriptors.declarations extra).map (fun line => C.Statement.text ("    " ++ line)) ++ region ++ [C.Statement.text "    }"]
        else region
      pure (entry ++ original ++ region)
  return C.function s!"static bool procedure_{id}(struct vive_row *r, uint64_t *restrict w)"
    (locals.map C.Statement.text ++ (Optimize.Descriptors.declarations layout.descriptors).map (fun line => C.Statement.text ("    " ++ line)) ++ blocks)

private def wordMask (ctx : Ctx) : String :=
  if ctx.isEmpty then "0" else String.intercalate ", " (ctx.map fun k => if k == .word then "1" else "0")

private def declarations (p : LowLevel.Checked) (procedures : List Optimize.Reach.Procedure) : Code :=
  procedures.map fun proc =>
    let i := proc.id
    let attr := if p.cold[i]?.getD false then "__attribute__((cold, noinline)) " else ""
    s!"static {attr}bool procedure_{i}(struct vive_row *r, uint64_t *restrict w);"

/-- Emit heap procedures with arbitrary typed incoming rows, including their saved words.
    Each new entry contributes reachable callees. Only procedure-local optimization applies. -/
def emitOpenHeap (p : LowLevel.Checked) (roots : List Nat) : Frontend.Result String := do
  let core := p.core
  let groups ← roots.eraseDups.mapM (Optimize.Reach.plan core)
  let entries := groups.flatten.foldl (fun table f => table.insert f.id f)
    ({} : _root_.Std.HashMap Nat Optimize.Reach.Procedure)
  let procedures := (List.range core.length).filterMap entries.get?
  let libs := Std.Native.link ⟨0, {}, false, false⟩ (procedures.flatMap Optimize.Reach.Procedure.ops)
  unless libs.linked.isEmpty do throw "open heap entries cannot use library operations"
  let unknown := Array.replicate core.length none
  let bodies ← procedures.mapM (procedure libs unknown .all false)
  return (C.TranslationUnit.mk (["#include \"runtime.h\""] ++ declarations p procedures) bodies).render

private def translationUnit (p : LowLevel.Checked) (id : Nat) (grants : LowLevel.Grants)
    (host : Std.Native.Libraries → Code → Frontend.Result Code) : Frontend.Result C.TranslationUnit := do
  let entryReturns := Optimize.SilentReturns.entries p.image
  let (procedures, scratch) ← Optimize.nativePlan p.core id entryReturns
  let ops := procedures.flatMap Optimize.Reach.Procedure.ops
  let libs := Std.Native.link grants ops
  let forget := (List.range grants.slots).filterMap fun i =>
    if scratch.mayHold id i then some s!"    vive_forget_saved(&rows[{i}]);" else none
  let wrapper ← host libs forget
  let includes := (["#include \"runtime.h\""] ++ libs.linked.map (fun lib => s!"#include \"{lib.name}.h\""))
  let product := ops.any fun | .inl (.system (.bin .mulHi ..)) => true | _ => false
  let shifts := ops.filterMap fun | .inl (.system (.bin (.ashr width) ..)) => some width | _ => none
  let includes := includes ++ (if product then ["#include \"values.h\""] else []) ++ shifts.eraseDups.map (C.signedHelper "")
  let promoted := Optimize.ScalarFrame.analyze procedures scratch entryReturns
  let definitions ← procedures.mapM fun proc =>
    procedure libs entryReturns scratch (promoted.contains proc.id) proc
  return ⟨includes ++ declarations p procedures, definitions ++ [String.intercalate "\n" wrapper]⟩

def observation (libs : Std.Native.Libraries) (count : Nat) : List String :=
  if libs.reported.isEmpty then [s!"    vive_report(ok, rows, {count}, mask);"] else
    [s!"    vive_report_rows(ok, rows, {count}, mask);"] ++
    libs.reported.map (fun lib => s!"    vive_{lib.name}_report();") ++ ["    puts(\"}\");"]

/-- Both the executable boundary and the instructions below come from the
    admitted core program. C source printing and the C toolchain remain trusted. -/
def lowerExecutable (p : LowLevel.Checked) (entry : LowLevel.Executable p) : Frontend.Result C.TranslationUnit :=
  translationUnit p entry.mainId entry.grants fun libs forget => do
    let count := entry.grants.slots
    let report := observation libs count
    return ["int main(int argc, char **argv) {",
      "    if (!vive_config(argc, argv)) return 2;",
      s!"    struct vive_row rows[{max 1 count}]" ++ " = {0};",
      s!"    uint64_t words[{max 1 count}];",
      s!"    vive_init(rows, {count});"] ++ (libs.init entry.grants).map ("    " ++ ·) ++
      [s!"    bool ok = procedure_{entry.mainId}(rows, words);",
       "#if VIVE_OBSERVE",
       "    static const unsigned char yes[] = {" ++ wordMask entry.decl.exits.1.1.1 ++ "};",
       "    static const unsigned char no[] = {" ++ wordMask entry.decl.exits.2.1.1 ++ "};",
       "    const unsigned char *mask = ok ? yes : no;",
       s!"    for (size_t i = 0; i < {count}; ++i) if (mask[i]) rows[i].v.word = words[i];"] ++
      report ++ ["    return 0;", "#else"] ++ forget ++ ["    return ok ? 0 : 1;",
        "#endif", "}", ""]

def emit (p : LowLevel.Checked) (entry : LowLevel.Executable p) : Frontend.Result String :=
  C.TranslationUnit.render <$> lowerExecutable p entry

private def checkExportSymbol (symbol : String) : Frontend.Result Unit := do
  let suffix := symbol.drop 5
  unless symbol.startsWith "vive_" && !suffix.isEmpty && suffix.toList.all (fun c => c.isAlphanum || c == '_') do
    throw "export symbol must be an ASCII C identifier beginning with 'vive_'"
  let runtime := ["procedure", "ctz", "copy", "init", "dispose", "allocate", "grow", "release", "forget_saved",
    "save", "restore", "init_private", "issue", "retire", "heap_enabled", "allocation_allowed",
    "swap_banks", "copy_cells", "record_receipt", "collect_receipts", "fork", "blocking_fork", "parallel", "branch", "cancel", "ack", "delivered",
    "channel_io_ok", "config", "report_rows", "report"]
  if runtime.contains suffix then throw s!"export symbol '{symbol}' is reserved by the native runtime"

/-- Export an owned copy of a host word slice to a checked procedure. On both
    exits the admitted signature returns the owner, so the wrapper can release
    it even if the procedure replaced or resized the original allocation. -/
def lowerExport (p : LowLevel.Checked) (entry : BufferExport.Entry p) (symbol : String) : Frontend.Result C.TranslationUnit := do
  checkExportSymbol symbol
  translationUnit p entry.procId (.ofEntry entry.decl.entry) fun libs forget => do
    unless libs.linked.isEmpty do
      throw s!"word-buffer export cannot call library operations ({String.intercalate ", " (libs.linked.map (·.name))})"
    return [s!"bool {symbol}(const uint64_t *words, size_t word_count, uint64_t *result)" ++ " {",
      "    if (!result || (word_count && !words)) return false;",
      s!"    struct vive_row rows[{entry.slots}];",
      s!"    uint64_t frame[{entry.slots}];",
      s!"    vive_init(rows, {entry.slots});",
      "    if (!vive_allocate(&rows[0], word_count)) return false;",
      "    if (word_count) memcpy(rows[0].v.owner.cells, words, word_count * sizeof *words);",
      s!"    bool ok = procedure_{entry.procId}(rows, frame);",
      "    vive_release(&rows[0]);", "#if VIVE_OBSERVE",
      s!"    vive_dispose(rows, {entry.slots});", "#else"] ++ forget ++ ["#endif",
      "    if (ok) *result = frame[1];",
      "    return ok;", "}", ""]

def emitExport (p : LowLevel.Checked) (entry : BufferExport.Entry p) (symbol : String) : Frontend.Result String :=
  C.TranslationUnit.render <$> lowerExport p entry symbol

def compile (source : String) : Except String String := do
  let p ← LowLevel.compile source
  emit p (← LowLevel.checkExecutable p)

end Vive.Native
