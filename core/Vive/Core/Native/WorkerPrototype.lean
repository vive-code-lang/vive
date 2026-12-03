import Vive.Core.Native.CSignatures
import Vive.Core.Native.Operands
import Vive.Core.Native.Target
import Vive.Core.Native.WorkerSelection

/-! C worker prototypes. -/
namespace Vive.Core.Native

open HostABI (cParameters)
open Optimizer.Workers (WorkerVariant)

def Emitter.signature (e : Emitter) (suffix := "") : String :=
  let binder := e.proc.decl.foreignSymbol.elim "a" foreignLocalPrefix
  let params := e.proc.decl.args.zipIdx.map fun (s,i) =>
    let ty := e.layout.ctype s.ty
    let readOnly := s.live && s.ty.isBorrowed && (!s.ty.isHostBorrow || e.valueInputs.contains i)
    let qualified := if !readOnly then ty else if ty.endsWith "*" then ty ++ " const" else "const " ++ ty
    let name := e.slotName binder i
    let pointer := if e.layout.separate then " *VV_RESTRICT " else " *restrict "
    qualified ++ (if e.valueInputs.contains i then " " else if s.ty.isByteView then " *" else pointer) ++ name
  (if e.faulty.contains e.proc.decl.name then "int " else "bool ") ++ e.toModule.symbol e.proc.decl.name ++ suffix ++ "(" ++
    cParameters ((if e.banked then ["struct vive_row *const *banks"] else []) ++ params) ++ ")"

structure InlineRoot where
  name : String
  clonesOnly : Bool

def WorkerPlan.prototype (w : WorkerPlan) (v : WorkerVariant := .ordinary)
    (suffix : String := "") (outlined : Bool := false)
    (inlineRoot : Option InlineRoot := none) : String :=
  let e := variantFrame v w.toEmitter
  let qualifier := if e.proc.decl.cold then "static __attribute__((cold, noinline)) "
    else if outlined || e.debugInfo.any (·.stepping) then "static __attribute__((noinline)) "
    else if let some root := inlineRoot then
      -- Each target clone needs the root body, even when it exceeds the inlining budget.
      let clones := if root.clonesOnly then " && defined(VIVE_TARGET_CLONES) && !defined(VIVE_DISABLE_ASM)" else ""
      "static inline\n#if (defined(__GNUC__) || defined(__clang__)) && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)" ++
        clones ++ "\n__attribute__((always_inline))\n#endif\n"
    else "static inline "
  qualifier ++ e.signature suffix

def workerPrototypes (workers : List WorkerPlan) (inlineRoot : Option InlineRoot) :
    List (WorkerPlan × String) :=
  let inlineRoot := inlineRoot.filter fun root => !workers.any fun w =>
    w.proc.code.any fun | .step (.call name ..) .. => name == root.name | _ => false
  workers.map fun e =>
    let name := e.proc.decl.name
    let inlineEntry := inlineRoot.filter fun root =>
      root.name == name && e.proc.decl.nativeLeaf.isNone &&
        (!root.clonesOnly || (!e.banked && !e.frames.privateBanks.contains name))
    (e, e.prototype (outlined := CallPlacement.relocation e.proc) (inlineRoot := inlineEntry))

end Vive.Core.Native
