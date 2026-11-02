import Vive.Core.Native.CSignatures
import Vive.Core.Native.Operands
import Vive.Core.Native.Target

/-! C worker prototypes and the target-specific inlining conditions used in them. -/
namespace Vive.Core.Native

open HostABI (cParameters)
open Target (clangX86Speed gccX86Speed)

def Emitter.prototype (e : Emitter) (suffix : String := "") (outlined : Bool := false)
    (inlineRoot : Bool := false) (outlineTargets : List String := []) : String :=
  let binder := e.proc.decl.foreignSymbol.elim "a" foreignLocalPrefix
  let params := e.proc.decl.args.zipIdx.map fun (s,i) =>
    let ty := e.layout.ctype s.ty
    let readOnly := s.live && s.ty.isBorrowed && (!s.ty.isHostBorrow || e.valueInputs.contains i)
    let qualified := if !readOnly then ty else if ty.endsWith "*" then ty ++ " const" else "const " ++ ty
    let name := binder ++ toString i
    qualified ++ (if e.valueInputs.contains i then " " else if s.ty.isByteView then " *" else " *restrict ") ++ name
  let qualifier := if e.proc.decl.cold then "static __attribute__((cold, noinline)) "
    else if outlined then "static __attribute__((noinline)) "
    else if !e.strips.isEmpty then "static\n#if " ++ gccX86Speed ++ "\n__attribute__((noinline,optimize(\"tree-loop-vectorize\",\"vect-cost-model=very-cheap\")))\n#else\ninline\n#endif\n"
    else if inlineRoot then "static inline\n#if (defined(__GNUC__) || defined(__clang__)) && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)\n__attribute__((always_inline))\n#endif\n"
    else if !outlineTargets.isEmpty then "static\n#if " ++ String.intercalate " || " outlineTargets ++
      "\n__attribute__((noinline))\n#else\ninline\n#endif\n"
    else "static inline "
  qualifier ++ (if e.faulty.contains e.proc.decl.name then "int " else "bool ") ++ procName e.layout.namePrefix e.names e.proc.decl.name ++ suffix ++ "(" ++
    cParameters ((if e.banked then ["struct vive_row *const *banks"] else []) ++ params) ++ ")"

/-- Keep the capacity test inline when a worker can succeed without reserving. -/
private def Emitter.relocatesStorage (e : Emitter) : Bool := Id.run do
  let some (.step (.reserve store _) _ _) := (e.proc.code[0]? : Option Instr) | return false
  let some arg := e.proc.decl.args[store]? | return false
  return arg.live && (arg.ty matches .buf _ | .slots _) && e.proc.code.any fun
    | .step (.copyWithin dst ..) .. | .step (.smoveWithin dst ..) .. => dst == store
    | .step (.smove src _ dst _) .. => src == store && dst == store
    | _ => false

def workerPrototypes (p : Checked) (emitters : List Emitter) (inlineRoot : Option String) :
    List (Emitter × String) :=
  -- A large block handler runs only after the destination fills. Keeping it
  -- separate avoids carrying its register pressure into a GCC x86 copy loop.
  let boundaries : List String := emitters.flatMap fun (e : Emitter) => e.boundedCopies.filterMap fun site =>
    match (e.proc.code[site.loop.writeExit]? : Option Instr) with
    | some (.step (.call name _ _ _) _ _) => some name
    | _ => none
  -- The specialization contains only this root and its dependencies. A call back
  -- to the root could recurse, which GCC cannot promise to inline.
  let selected := inlineRoot.filter fun root => !p.procs.any fun proc => proc.code.any fun
    | .step (.call name ..) .. => name == root
    | _ => false
  emitters.map fun e =>
    let copyBoundary := boundaries.contains e.proc.decl.name && BoundedCopy.outlineBoundary e.proc
    let targets := (if e.relocatesStorage then [clangX86Speed] else []) ++
      (if copyBoundary then [gccX86Speed] else [])
    (e, e.prototype (inlineRoot := selected == some e.proc.decl.name && e.proc.decl.foreignSymbol.isNone)
      (outlineTargets := targets))

end Vive.Core.Native
