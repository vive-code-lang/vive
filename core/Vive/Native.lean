import Vive.LowLevel
import Vive.NativeViews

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

private def channelOp (yes no : Nat) : Channel.Op → Frontend.Result Code
  | .send wait (.word v) =>
    return decideEdge s!"vive_channel_send({wait}, UINT64_C({v}))" yes no
  | .recv wait .word => return decideEdge s!"vive_channel_recv({wait}, NULL)" yes no
  | .send _ (.bit _) | .recv _ .bit => throw "the native FIFO carries words"
  | .close side => return [s!"vive_channel_close({side == .tx});", jump yes]
  | .matches (.word v) => return decideEdge s!"vive_channel_matches(UINT64_C({v}))" yes no
  | .matches (.bit _) => return [jump no] -- Every packet in the word FIFO has kind word.
  | .wasClosed => return decideEdge "vive_channel_peer_closed()" yes no

private def primitive (ctx : Standard.Ctx) (yes no : Nat) : Standard.Op → Frontend.Result Code
  | .inl (.system op) => return systemOp ctx.1.1 yes no op
  | .inl (.channel op) => channelOp yes no op
  | .inl (.sendWord wait i) => return decideEdge s!"vive_channel_send({wait}, w[{i}])" yes no
  | .inl (.recvWord wait i) => return decideEdge s!"vive_channel_recv({wait}, &w[{i}])" yes no
  | .inr (.inl (.publish v)) => return decideEdge s!"vive_publish(\"{v}\")" yes no
  | .inr (.inl .poll) => return decideEdge "vive_acquire_publication()" yes no
  | .inr (.inl .read) => return ["vive_read_published();", jump yes]
  | .inr (.inr .poll) => return decideEdge "vive_txn_poll()" yes no
  | .inr (.inr (.invoke action)) =>
    let call := match action with
      | .submit => "vive_txn_submit()"
      | .reconcile => "vive_txn_reconcile()"
      | .abandon => "vive_txn_abandon()"
    return decideEdge call yes no
  | .inr (.inr (.finish outcome)) =>
    return [s!"vive_txn_finish({outcome == .applied});", jump yes]

private def opLibrary : Standard.Op → Option Frontend.Library
  | .inl (.system _) => none
  | .inl _ => some .channel
  | .inr (.inl _) => some .publication
  | .inr (.inr _) => some .transaction

private def granted (a : LowLevel.Grants) : Frontend.Library → Bool
  | .channel => a.ends.tx || a.ends.rx
  | .publication => a.publication
  | .transaction => a.transaction

private def instruction (linked : List Frontend.Library) (proc : Nat) (ctx : Standard.Ctx) :
    Instr Standard.Op Standard.Cut → Frontend.Result Code
  | .prim op yes no => primitive ctx yes no op
  | .jump target => return [jump target]
  | .branch yes no => return decideEdge "vive_branch" yes no
  | .ret true => return ["return true;"]
  | .ret false => return ["return false;"]
  | .call _ callee yes no =>
    let call := if linked.contains .channel then s!"vive_channel_call(procedure_{callee}, r, w)"
      else s!"procedure_{callee}(r, w)"
    return decideEdge call yes no
  | .tail callee =>
    return [if callee == proc then jump 0
      else s!"__attribute__((musttail)) return procedure_{callee}(r, w);"]
  | .fork cut left right yes no =>
    let fork := if linked.contains .channel then "vive_channel_fork"
      else if linked.contains .publication then "vive_blocking_fork" else "vive_fork"
    return decideEdge s!"{fork}(procedure_{left}, procedure_{right}, r, w, {cut.1.1})" yes no

private def procedure (linked : List Frontend.Library) (id : Nat) (f : Proc Standard.Ctx Standard.Op Standard.Cut) :
    Frontend.Result Code := do
  let blocks ← f.blocks.zipIdx.mapM fun ((ctx, stmt), pc) => do
    let code ← instruction linked id ctx stmt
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
    let mut seen : Std.HashSet Nat := {main}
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

/-- Both the executable boundary and the instructions below come from the
    admitted core program. C source printing and the C toolchain remain trusted. -/
def emit (p : StandardFrontend.Checked) (entry : LowLevel.Executable p) : Frontend.Result String := do
  let procedures := reachable p.core entry.mainId
  let libraries : List Frontend.Library := [.channel, .publication, .transaction]
  let required := libraries.filter (granted entry.grants)
  let used := libraries.filter fun lib => required.contains lib || procedures.any fun (proc, _) =>
    proc.blocks.any fun (_, ins) => match ins with
      | .prim op .. => opLibrary op == some lib
      | _ => false
  let includes := (["#include \"runtime.h\""] ++ used.map (fun lib => s!"#include \"{lib.name}.h\"")) ++ [""]
  let declarations := procedures.map fun (_, i) =>
    let attr := if p.cold[i]?.getD false then "__attribute__((cold, noinline)) " else ""
    s!"static {attr}bool procedure_{i}(struct vive_row *r, uint64_t *restrict w);"
  let definitions ← procedures.mapM fun (proc, i) => procedure used i proc
  let count := entry.grants.slots
  let initChannel := if used.contains .channel then
    [s!"    vive_channel_init({entry.grants.ends.tx}, {entry.grants.ends.rx});"] else []
  let report := if required.isEmpty then [s!"    vive_report(ok, rows, {count}, mask);"] else
    [s!"    vive_report_rows(ok, rows, {count}, mask);"] ++
    required.map (fun lib => s!"    vive_{lib.name}_report();") ++ ["    puts(\"}\");"]
  let main := ["int main(int argc, char **argv) {",
    "    if (!vive_config(argc, argv)) return 2;",
    s!"    struct vive_row rows[{max 1 count}]" ++ " = {0};",
    s!"    uint64_t words[{max 1 count}];",
    "    static const unsigned char yes[] = {" ++ wordMask entry.decl.exits.1.1.1 ++ "};",
    "    static const unsigned char no[] = {" ++ wordMask entry.decl.exits.2.1.1 ++ "};",
    s!"    vive_init(rows, {count});"] ++ initChannel ++
    [s!"    bool ok = procedure_{entry.mainId}(rows, words);",
     "    const unsigned char *mask = ok ? yes : no;",
     s!"    for (size_t i = 0; i < {count}; ++i) if (mask[i]) rows[i].v.word = words[i];"] ++
    report ++ ["    return 0;", "}", ""]
  return String.intercalate "\n" (includes ++ declarations ++ [""] ++ definitions.flatten ++ main)

def compile (source : String) : Except String String := do
  let p ← LowLevel.compile source
  emit p (← LowLevel.checkExecutable p)

end Vive.Native
