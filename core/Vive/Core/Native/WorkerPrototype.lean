import Vive.Core.Native.CSignatures
import Vive.Core.Native.Operands
import Vive.Core.Native.Target
import Vive.Core.Native.WorkerSelection

/-! C worker prototypes. -/
namespace Vive.Core.Native

open HostABI (cParameters)
open Optimizer.Workers (WorkerVariant)

def Emitter.signature (e : Emitter) (suffix := "") (reserved := false) : String :=
  let binder := e.proc.decl.foreignSymbol.elim "a" foreignLocalPrefix
  let params := e.proc.decl.args.zipIdx.map fun (s,i) =>
    let ty := e.layout.ctype s.ty
    let readOnly := s.live && s.ty.isBorrowed && (!s.ty.isHostBorrow || e.valueInputs.contains i)
    let qualified := if !readOnly then ty else if ty.endsWith "*" then ty ++ " const" else "const " ++ ty
    let name := e.slotName binder i
    let pointer := if e.layout.separate then " *VV_RESTRICT " else " *restrict "
    qualified ++ (if e.valueInputs.contains i then " " else if s.ty.isByteView then " *" else pointer) ++ name
  (if e.faulty.contains e.proc.decl.name then "int " else "bool ") ++ e.toModule.symbol e.proc.decl.name ++ suffix ++ "(" ++
    cParameters ((if reserved then ["uint64_t first"] else []) ++
      (if e.banked then ["struct vive_row *const *banks"] else []) ++ params) ++ ")"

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
      -- Target clones need to see this body even when it exceeds the inlining budget.
      let clones := if root.clonesOnly then " && defined(VIVE_TARGET_CLONES) && !defined(VIVE_DISABLE_ASM)" else ""
      "static inline\n#if (defined(__GNUC__) || defined(__clang__)) && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)" ++
        clones ++ "\n__attribute__((always_inline))\n#endif\n"
    else "static inline "
  qualifier ++ e.signature suffix

private def WorkerPlan.canSpecialize (w : WorkerPlan) : Bool :=
  let d := w.proc.decl
  d.nativeLeaf.isNone && !d.cold && !w.banked && !w.frames.privateBanks.contains d.name &&
    !Parallel.hasGate w.proc && !CallPlacement.relocation w.proc && w.bodies.all (·.variant == .ordinary)

/-- Single-use private callees can inherit a target or a fixed view extent
    without duplicating a body. Expose a fixed extent before the native
    compiler simplifies loop exits, even in a build without target clones. -/
private def inlineChildren (workers : List WorkerPlan) (root : InlineRoot) :
    Std.HashMap String InlineRoot := Id.run do
  if workers.tail.isEmpty then return {}
  let mut edges : Std.HashMap String (List Nat × List (String × Array Bool)) := {}
  let mut seen : Std.HashSet String := {}
  let mut shared : Std.HashSet String := {}
  for w in workers do
    let d := w.proc.decl
    let mut calls := []
    let mut lengths := []
    let mut places : Std.HashSet Nat := {}
    for ins in w.proc.code do
      match ins with
      | .step (.len _ src) .. => lengths := src :: lengths
      | .step (.object (.lend dst _ extent _)) .. =>
        if extent matches .fixed .. | .place _ then places := places.insert dst
      | .step (.call name _ args windows) .. =>
        let fixed := if places.isEmpty || !windows.isEmpty then #[] else args.toArray.map places.contains
        if seen.contains name then shared := shared.insert name
        seen := seen.insert name
        calls := (name,fixed) :: calls
      | _ => pure ()
    if let some (name,_) := d.callback then shared := shared.insert name
    if let some spec := d.byteMap then shared := shared.insert spec.mapper
    if (d.name == root.name || d.isPrivate) && w.canSpecialize then
      -- Loop versions can repeat one checked call at several native sites.
      edges := edges.insert d.name (lengths,if w.loops.offers.isEmpty then calls else [])
  if let some w := workers.head? then
    for (name,edit) in w.graph.residentEdits do shared := (shared.insert name).insert edit.target
  let mut chosen : Std.HashMap String InlineRoot := {}
  let mut pending := [(root.name,#[])]
  while true do
    let (name,fixed) :: rest := pending | break
    pending := rest
    if shared.contains name || chosen.contains name then continue
    if let some (lengths,calls) := edges[name]? then
      let specialized := !fixed.isEmpty && lengths.any fun i => fixed[i]?.getD false
      chosen := chosen.insert name ⟨name, !specialized⟩
      pending := calls ++ pending
  return chosen

def workerPrototypes (workers : List WorkerPlan) (inlineRoot : Option InlineRoot) :
    List (WorkerPlan × String) :=
  let inlineRoot := inlineRoot.filter fun root => !workers.any fun w =>
    w.proc.code.any fun | .step (.call name ..) .. => name == root.name | _ => false
  let children := match inlineRoot with
    | some root => inlineChildren workers root
    | none => {}
  workers.map fun e =>
    let name := e.proc.decl.name
    let inlineEntry := inlineRoot.bind fun root =>
      if root.name == name then
        if e.proc.decl.nativeLeaf.isNone &&
            (!root.clonesOnly || (!e.banked && !e.frames.privateBanks.contains name)) then some root else none
      else children[name]?.filter fun child => root.clonesOnly || !child.clonesOnly
    let signature := e.prototype (outlined := CallPlacement.relocation e.proc) (inlineRoot := inlineEntry)
    -- A loop worker outside the inlined chain can survive as a baseline-only
    -- function. Give its typed entry the same targets requested by the driver.
    let dispatch := inlineRoot.any (·.clonesOnly) && inlineEntry.isNone &&
      !e.loops.offers.isEmpty && e.canSpecialize && !e.debugInfo.any (·.stepping)
    (e, if dispatch then HostABI.specialize signature else signature)

end Vive.Core.Native
