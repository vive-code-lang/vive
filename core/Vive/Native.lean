import Vive.Frontend
import Vive.NativeViews

/-! Linux LP64 C probe of ordinary System procedures. The checker supplies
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

private def primitive (ctx : Ctx) (yes no : Nat) : Op → Code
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

private def instruction (proc : Nat) (ctx : Ctx) : Instr Op Nat → Code
  | .prim op yes no => primitive ctx yes no op
  | .jump target => [jump target]
  | .branch yes no => decideEdge "vive_branch" yes no
  | .ret true => ["return true;"]
  | .ret false => ["return false;"]
  | .call _ callee yes no => decideEdge s!"procedure_{callee}(r, w)" yes no
  | .tail callee =>
    [if callee == proc then jump 0
      else s!"__attribute__((musttail)) return procedure_{callee}(r, w);"]
  | .fork cut left right yes no =>
    decideEdge s!"vive_fork(procedure_{left}, procedure_{right}, r, w, {cut})" yes no

private def procedure (id : Nat) (f : Proc Ctx Op Nat) : Code :=
  let blocks := f.blocks.zipIdx.flatMap fun ((ctx, stmt), pc) =>
    s!"b{pc}:;" :: (instruction id ctx stmt).map ("    " ++ ·)
  [s!"static bool procedure_{id}(struct vive_row *r, uint64_t *restrict w)" ++ " {"] ++ blocks ++ ["}", ""]

private def wordMask (ctx : Ctx) : String :=
  if ctx.isEmpty then "0" else String.intercalate ", " (ctx.map fun k => if k == .word then "1" else "0")

/-- Both the executable boundary and the instructions below come from the
    admitted core program. C source printing and the C toolchain remain trusted. -/
def emit (p : Frontend.Checked) (entry : Frontend.Executable p) : String :=
  let declarations := (List.range p.core.length).map fun i =>
    let attr := if p.cold[i]?.getD false then "__attribute__((cold, noinline)) " else ""
    s!"static {attr}bool procedure_{i}(struct vive_row *r, uint64_t *restrict w);"
  let definitions := p.core.zipIdx.flatMap fun (proc, i) => procedure i proc
  let count := entry.decl.entry.length
  let main := ["int main(int argc, char **argv) {",
    "    if (!vive_config(argc, argv)) return 2;",
    s!"    struct vive_row rows[{max 1 count}]" ++ " = {0};",
    s!"    uint64_t words[{max 1 count}];",
    "    static const unsigned char yes[] = {" ++ wordMask entry.decl.exits.1 ++ "};",
    "    static const unsigned char no[] = {" ++ wordMask entry.decl.exits.2 ++ "};",
    s!"    vive_init(rows, {count});",
    s!"    bool ok = procedure_{entry.mainId}(rows, words);",
    "    const unsigned char *mask = ok ? yes : no;",
    s!"    for (size_t i = 0; i < {count}; ++i) if (mask[i]) rows[i].v.word = words[i];",
    s!"    vive_report(ok, rows, {count}, mask);", "    return 0;", "}", ""]
  String.intercalate "\n" (["#include \"runtime.h\"", ""] ++ declarations ++ [""] ++
    definitions ++ main)

def compile (source : String) : Except String String := do
  let doc ← Frontend.parse source
  unless doc.language == "system" do
    throw s!"no native lowering for the '{doc.language}' library dialect"
  let p ← Frontend.compileWith Frontend.systemDialect doc
  return emit p (← Frontend.checkExecutable p)

end Vive.Native
