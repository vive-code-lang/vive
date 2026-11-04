import Vive.Core.Native.CSignatures
import Vive.Core.Native.Operands
import Vive.Core.Native.Target
import Vive.Core.Native.WorkerSelection

/-! C worker prototypes and the target-specific inlining conditions used in them. -/
namespace Vive.Core.Native

open HostABI (cParameters)
open Target (gccX86Speed)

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

def workerPrototypes (workers : List WorkerPlan) (inlineRoot : Option String) :
    List (WorkerPlan × String) :=
  -- A large block handler runs only after the destination fills. Keeping it
  -- separate avoids carrying its register pressure into a GCC x86 copy loop.
  let boundaries : List String := workers.flatMap fun e => e.loops.boundedCopies.filterMap fun site =>
    if !e.uses .copy site.head then none else
    match (e.proc.code[site.loop.writeExit]? : Option Instr) with
    | some (.step (.call name _ _ _) _ _) => some name
    | _ => none
  let inlineRoot := inlineRoot.filter fun root => !workers.any fun w =>
    w.proc.code.any fun | .step (.call name ..) .. => name == root | _ => false
  workers.map fun e =>
    let name := e.proc.decl.name
    let inlineEntry := inlineRoot == some name && e.proc.decl.foreignSymbol.isNone
    let copyBoundary := boundaries.contains e.proc.decl.name && BoundedCopy.outlineBoundary e.proc
    let targets := if copyBoundary then [gccX86Speed] else []
    (e, e.prototype (outlined := CallPlacement.relocation e.proc) (inlineRoot := inlineEntry)
      (outlineTargets := targets))

end Vive.Core.Native
