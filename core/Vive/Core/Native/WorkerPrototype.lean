import Vive.Core.Native.CSignatures
import Vive.Core.Native.Operands
import Vive.Core.Native.Target
import Vive.Core.Native.WorkerSelection
import Vive.Core.Optimize.CallPlacement

/-! C worker prototypes and the target-specific inlining conditions used in them. -/
namespace Vive.Core.Native

open HostABI (cParameters)
open Target (clangRelocationSpeed gccX86Speed)

def WorkerPlan.prototype (w : WorkerPlan) (v : WorkerVariant := .ordinary)
    (suffix : String := "") (outlined : Bool := false)
    (inlineRoot : Bool := false) (outlineTargets : List String := []) : String :=
  let e := v.frame w.toEmitter
  let binder := e.proc.decl.foreignSymbol.elim "a" foreignLocalPrefix
  let params := e.proc.decl.args.zipIdx.map fun (s,i) =>
    let ty := e.layout.ctype s.ty
    let readOnly := s.live && s.ty.isBorrowed && (!s.ty.isHostBorrow || e.valueInputs.contains i)
    let qualified := if !readOnly then ty else if ty.endsWith "*" then ty ++ " const" else "const " ++ ty
    let name := binder ++ toString i
    qualified ++ (if e.valueInputs.contains i then " " else if s.ty.isByteView then " *" else " *restrict ") ++ name
  let qualifier := if e.proc.decl.cold then "static __attribute__((cold, noinline)) "
    else if outlined then "static __attribute__((noinline)) "
    else if w.bodies.any (fun f => f.variant == v && f.uses .strip) then "static\n#if " ++ gccX86Speed ++ "\n__attribute__((noinline,optimize(\"tree-loop-vectorize\",\"vect-cost-model=very-cheap\")))\n#else\ninline\n#endif\n"
    else if inlineRoot then "static inline\n#if (defined(__GNUC__) || defined(__clang__)) && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)\n__attribute__((always_inline))\n#endif\n"
    else if !outlineTargets.isEmpty then "static\n#if " ++ String.intercalate " || " outlineTargets ++
      "\n__attribute__((noinline))\n#else\ninline\n#endif\n"
    else "static inline "
  qualifier ++ (if e.faulty.contains e.proc.decl.name then "int " else "bool ") ++ e.toModule.symbol e.proc.decl.name ++ suffix ++ "(" ++
    cParameters ((if e.banked then ["struct vive_row *const *banks"] else []) ++ params) ++ ")"

private def WorkerPlan.callQuote (w : WorkerPlan) (calls : Nat) : CallPlacement.Quote :=
  let results := (w.proc.decl.args.filter fun s => s.ty.isScalar && !s.live &&
    (w.proc.decl.liveOnExit true s || w.proc.decl.liveOnExit false s)).length
  let carried := w.loops.info.regions.foldl (fun m r =>
    max m (w.proc.graph.parameters.filter fun v => match v.value with
      | .param pc _ => pc == r.header | _ => false).size) 0
  CallPlacement.quote w.proc calls results carried w.bitDemand.branches.size

def workerPrototypes (graph : Checked) (workers : List WorkerPlan) (inlineRoot : Option String) :
    List (WorkerPlan × String) :=
  -- A large block handler runs only after the destination fills. Keeping it
  -- separate avoids carrying its register pressure into a GCC x86 copy loop.
  let boundaries : List String := workers.flatMap fun e => e.loops.boundedCopies.filterMap fun site =>
    if !e.uses .copy site.head then none else
    match (e.proc.code[site.loop.writeExit]? : Option Instr) with
    | some (.step (.call name _ _ _) _ _) => some name
    | _ => none
  let incoming := CallPlacement.uses graph
  workers.map fun e =>
    let name := e.proc.decl.name
    let calls := incoming.getD name 0
    let price := e.callQuote calls
    let inlineEntry := calls == 0 && e.proc.decl.foreignSymbol.isNone &&
      (inlineRoot == some name || price.derivesBenefit)
    let copyBoundary := boundaries.contains e.proc.decl.name && BoundedCopy.outlineBoundary e.proc
    let targets := (if CallPlacement.relocation e.proc then [clangRelocationSpeed] else []) ++
      (if copyBoundary then [gccX86Speed] else [])
    (e, e.prototype (inlineRoot := inlineEntry)
      (outlineTargets := targets))

end Vive.Core.Native
