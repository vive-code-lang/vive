import Vive.LowLevel
import Vive.BufferExport
import Vive.NativeViews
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

private def word : Arg → String
  | .lit v => s!"UINT64_C({v})"
  | .reg i => s!"w[{i}]"

private def binExpr (a b : String) : Bin → String
  | .add => s!"{a} + {b}"
  | .sub => s!"{a} - {b}"
  | .mul => s!"{a} * {b}"
  | .band => s!"{a} & {b}"
  | .bxor => s!"{a} ^ {b}"
  | .shl => s!"{a} << ({b} & 63)"
  | .shr => s!"{a} >> ({b} & 63)"

private def cmpOp : Cmp → String
  | .eq => "=="
  | .lt => "<"
  | .le => "<="

private def jump (to : Nat) := s!"goto b{to};"

/-- Even when both successors coincide the operation can have side effects. -/
private def decideEdge (condition : String) (yes no : Nat) : Code :=
  ["if (" ++ condition ++ ") " ++ jump yes, jump no]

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

private def systemOp (ctx : Ctx) (yes no : Nat) : Op → Code
  | .set dst v => [s!"w[{dst}] = {word v};", jump yes]
  | .ctz dst a => [s!"w[{dst}] = vive_ctz({word a});", jump yes]
  | .bin f dst a b => [s!"w[{dst}] = {binExpr (word a) (word b) f};", jump yes]
  | .test cmp a b => decideEdge s!"{word a} {cmpOp cmp} {word b}" yes no
  | .grow slot n => decideEdge s!"vive_grow(&r[{slot}], {word n})" yes no
  | .allocate dst length => decideEdge s!"vive_allocate(&r[{dst}], {word length})" yes no
  | .load dst src i =>
    [s!"if ({word i} >= r[{src}].v.owner.length) {jump no}",
            s!"w[{dst}] = r[{src}].v.owner.cells[{word i}];", jump yes]
  | .store dst i v =>
    [s!"if ({word i} >= r[{dst}].v.owner.length) {jump no}",
            s!"r[{dst}].v.owner.cells[{word i}] = {word v};", jump yes]
  | .copy dst d src s n =>
    decideEdge s!"vive_copy(&r[{dst}], {word d}, &r[{src}], {word s}, {word n})" yes no
  | .move src dst =>
    (if ctx[src]? == some .word then [s!"w[{dst}] = w[{src}];"] else []) ++
    ["{", s!"    struct vive_row from = r[{src}];", s!"    r[{src}] = r[{dst}];",
      s!"    r[{dst}] = from;", "}", jump yes]
  | .release src => [s!"vive_release(&r[{src}]);", jump yes]
  | .clear _ => [jump yes]
  | .cleanup =>
    (releases ctx).zipIdx.flatMap (fun (release, i) =>
      (if release then [s!"vive_release(&r[{i}]);"] else []) ++
      [s!"vive_forget_saved(&r[{i}]);"]) ++ [jump yes]
  | .save slot v => [s!"vive_save(&r[{slot}], {word v});", jump yes]
  | .restore dst slot => decideEdge s!"vive_restore(&r[{slot}], &w[{dst}])" yes no
  | .views slot body => NativeViews.emit slot yes no body

/-- An immediate return touches neither the child's frame nor shared state.
The FIFO join keeps the right child's observations, so only an active left
child needs the ordinary call's save/restore. Both children run even on error. -/
private def forkCode (libs : Std.Native.Libraries) (entryReturns : Array (Option Bool))
    (cut left right yes no : Nat) : Code :=
  let single (call : String) (siblingOK : Bool) :=
    if siblingOK then decideEdge call yes no else [call ++ ";", jump no]
  match entryReturns[left]!, entryReturns[right]! with
  | some l, some r => [jump (if l && r then yes else no)]
  | none, some r => single (libs.call s!"procedure_{left}" "r, w") r
  | some l, none => single s!"procedure_{right}(r + {cut}, w + {cut})" l
  | none, none => decideEdge s!"{libs.fork}(procedure_{left}, procedure_{right}, r, w, {cut})" yes no

private def instruction (libs : Std.Native.Libraries) (entryReturns : Array (Option Bool))
    (proc : Nat) (ctx : Standard.Ctx) :
    Instr Standard.Op Standard.Cut → Frontend.Result Code
  | .prim op yes no => do
    match ← Std.Native.lower op with
    | .system op => return systemOp ctx.1.1 yes no op
    | .test expr => return decideEdge expr yes no
    | .step code ok => return code ++ [jump (if ok then yes else no)]
  | .jump target => return [jump target]
  | .branch yes no => return decideEdge "vive_branch" yes no
  | .ret true => return ["return true;"]
  | .ret false => return ["return false;"]
  | .call _ callee yes no => return decideEdge (libs.call s!"procedure_{callee}" "r, w") yes no
  | .tail callee =>
    return [if callee == proc then jump 0
      else s!"__attribute__((musttail)) return procedure_{callee}(r, w);"]
  | .fork cut left right yes no =>
    return forkCode libs entryReturns cut.1.1 left right yes no

private def procedure (libs : Std.Native.Libraries) (entryReturns : Array (Option Bool))
    (id : Nat) (f : Proc Standard.Ctx Standard.Op Standard.Cut) : Frontend.Result Code := do
  let blocks ← f.blocks.zipIdx.mapM fun ((ctx, stmt), pc) => do
    let code ← instruction libs entryReturns id ctx stmt
    return s!"b{pc}:;" :: code.map ("    " ++ ·)
  return [s!"static bool procedure_{id}(struct vive_row *r, uint64_t *restrict w)" ++ " {"] ++
    blocks.flatten ++ ["}", ""]

private def wordMask (ctx : Ctx) : String :=
  if ctx.isEmpty then "0" else String.intercalate ", " (ctx.map fun k => if k == .word then "1" else "0")

private def callees : Instr α β → List Nat
  | .call _ id .. | .tail id => [id]
  | .fork _ left right .. => [left, right]
  | _ => []

/-- Each procedure enters the worklist once. Dispatch already consists of
    ordinary calls or tails, so their targets are visible here too. -/
private def reachable (p : Language.Program Standard.Ctx Standard.Op Standard.Cut) (main : Nat) :=
  Id.run do
    let blocks := p.toArray.map (·.blocks)
    let mut seen : _root_.Std.HashSet Nat := {main}
    let mut pending := [main]
    for _ in [:blocks.size] do
      let id :: rest := pending | break
      pending := rest
      for (_, stmt) in blocks[id]! do
        for callee in callees stmt do
          unless seen.contains callee do
            seen := seen.insert callee
            pending := callee :: pending
    return p.zipIdx.filter fun (_, id) => seen.contains id

private def translationUnit (p : LowLevel.Checked) (id : Nat) (grants : LowLevel.Grants)
    (host : Std.Native.Libraries → Frontend.Result Code) : Frontend.Result String := do
  let procedures := reachable p.core id
  let ops := procedures.flatMap fun (proc, _) => proc.blocks.filterMap fun (_, ins) =>
    match ins with
    | .prim op .. => some op
    | _ => none
  let libs := Std.Native.link grants ops
  let wrapper ← host libs
  let includes := (["#include \"runtime.h\""] ++ libs.linked.map (fun lib => s!"#include \"{lib.name}.h\"")) ++ [""]
  let declarations := procedures.map fun (_, i) =>
    let attr := if p.cold[i]?.getD false then "__attribute__((cold, noinline)) " else ""
    s!"static {attr}bool procedure_{i}(struct vive_row *r, uint64_t *restrict w);"
  let entryReturns := p.image.toArray.map fun blocks => match blocks.head? with
    | some (.ret ok) => some ok
    | _ => none
  let definitions ← procedures.mapM fun (proc, i) => procedure libs entryReturns i proc
  return String.intercalate "\n" (includes ++ declarations ++ [""] ++ definitions.flatten ++ wrapper)

/-- Both the executable boundary and the instructions below come from the
    admitted core program. C source printing and the C toolchain remain trusted. -/
def emit (p : LowLevel.Checked) (entry : LowLevel.Executable p) : Frontend.Result String :=
  translationUnit p entry.mainId entry.grants fun libs => do
    let count := entry.grants.slots
    let report := if libs.reported.isEmpty then [s!"    vive_report(ok, rows, {count}, mask);"] else
      [s!"    vive_report_rows(ok, rows, {count}, mask);"] ++
      libs.reported.map (fun lib => s!"    vive_{lib.name}_report();") ++ ["    puts(\"}\");"]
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
      report ++ ["    return 0;", "#else", s!"    vive_dispose(rows, {count});", "    return ok ? 0 : 1;",
        "#endif", "}", ""]

private def checkExportSymbol (symbol : String) : Frontend.Result Unit := do
  let suffix := symbol.drop 5
  unless symbol.startsWith "vive_" && !suffix.isEmpty && suffix.toList.all (fun c => c.isAlphanum || c == '_') do
    throw "export symbol must be an ASCII C identifier beginning with 'vive_'"
  let runtime := ["procedure", "ctz", "copy", "init", "dispose", "allocate", "grow", "release", "forget_saved",
    "save", "restore", "fork", "blocking_fork", "parallel", "branch", "cancel", "ack", "delivered",
    "channel_io_ok", "config", "report_rows", "report"]
  if runtime.contains suffix then throw s!"export symbol '{symbol}' is reserved by the native runtime"

/-- Export an owned copy of a host word slice to a checked procedure. On both
    exits the admitted signature returns the owner, so the wrapper can release
    it even if the procedure replaced or resized the original allocation. -/
def emitExport (p : LowLevel.Checked) (entry : BufferExport.Entry p) (symbol : String) : Frontend.Result String := do
  checkExportSymbol symbol
  translationUnit p entry.procId (.ofEntry entry.decl.entry) fun libs => do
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
      "    vive_release(&rows[0]);",
      s!"    vive_dispose(rows, {entry.slots});",
      "    if (ok) *result = frame[1];",
      "    return ok;", "}", ""]

def compile (source : String) : Except String String := do
  let p ← LowLevel.compile source
  emit p (← LowLevel.checkExecutable p)

end Vive.Native
