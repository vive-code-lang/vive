import Vive.Core.IR.ExitMasks
import Vive.Core.Optimize.Entries
import Vive.Core.Native.Arguments
import Vive.Core.Native.CSignatures
import Vive.Core.Native.HostABI.Adapters
import Vive.Core.Native.Operands
import Vive.Core.Native.Target
import Vive.Core.Native.WorkerSelection

/-! C worker prototypes. -/
namespace Vive.Core.Native

open HostABI (cParameters)
open Optimizer.Workers (WorkerVariant)

/-- Workers in one source build agree on which inputs they retain.
    Pass those scalars and references directly. Addresses of records
    and writable places keep each unit's private type names local. -/
structure DirectWorker extends HostABI.Prototype where
  operands : List String

def DirectWorker.prototype (w : DirectWorker) := w.toPrototype.declare false

def directWorker (w : LinkedWorker) (l : Layout) (slots : List Slot)
    (localInputs : List Nat) (caller : Bool) (binder := "a")
    (operand : Nat → String := fun i => s!"a{i}") : DirectWorker := Id.run do
  let retained := Std.HashSet.ofList w.retained
  let localValues := Std.HashSet.ofList localInputs
  let param := HostABI.Parameter.single
  let mut params := if w.banks then #[param "struct vive_row *const *" "banks"] else #[]
  let mut args := if w.banks then #["banks"] else #[]
  for (s,i) in slots.zipIdx do
    let name := s!"{binder}{i}"
    let a := operand i
    let t := l.ctype s.ty
    let value := localValues.contains i
    if rawValue (retained.contains i) s then
      params := params.push (param (if s.ty.isScalar then t ++ " " else "const void *") name)
      let cast := "(" ++ t ++ ")" ++ a
      let arg := if caller then (if value then a else "*" ++ a)
        else if value then cast else "&(" ++ t ++ "){" ++ cast ++ "}"
      args := args.push arg
    else
      params := params.push (param "void *" name)
      args := args.push (if caller then (if value then "(void *)&" else "(void *)") ++ a
        else (if value then "*" else "") ++ "((" ++ t ++ " *)" ++ a ++ ")")
  let symbol := "vv_direct_" ++ w.symbol
  return { symbol, result := if w.mayFault then "int" else "bool", parameters := params.toList, operands := args.toList }

def Emitter.parameters (e : Emitter) : List String :=
  let binder := e.proc.decl.foreignSymbol.elim "a" (providerBinder e.proc.decl)
  let host := Thunk.mk fun _ => (e.effects.summary e.proc.decl.name).during.external
  e.proc.decl.args.zipIdx.map fun (s,i) =>
    let ty := e.layout.ctype s.ty
    let value := e.supplied.val.contains i
    let readOnly := s.live && s.ty.isBorrowed && (!s.ty.isHostBorrow || value)
    let qualified := if !readOnly then ty else if ty.endsWith "*" then ty ++ " const" else "const " ++ ty
    let name := e.slotName binder i
    -- A prepared adapter receives a second route to the same storage
    -- through the frame, including slots the adapter itself may update.
    -- An external call can re-enter through the host's resident owner.
    -- The effect follows ordinary and separately linked callees.
    let passing := if value then " "
      else if s.ty.isByteView || e.bound.forwarding?.isSome || (s.live && host.get) then " *"
      else if e.layout.separate then " *VV_RESTRICT " else " *restrict "
    qualified ++ passing ++ name

def Emitter.signature (e : Emitter) (suffix := "") (reserved := false) : String :=
  let extra := e.bound.forwarding?.map fun tag => "const struct " ++ tag ++ " *bound"
  (if e.faulty.contains e.proc.decl.name then "int " else "bool ") ++ e.toModule.symbol e.proc.decl.name ++
    (if extra.isSome then "_bound" else "") ++ suffix ++ "(" ++
    cParameters (extra.toList ++ (if reserved then ["uint64_t first"] else []) ++
      (if e.banked then ["struct vive_row *const *banks"] else []) ++ e.parameters) ++ ")"

inductive InlinePolicy where
  | always | clones | host | program | resident
  deriving BEq

structure InlineRoot where
  name : String
  policy : InlinePolicy

def InlineRoot.requestsClones (root : InlineRoot) := root.policy matches .clones | .host

/-- A complete table runs its source instructions only at build time.
    They contribute neither calls nor loops to native specialization. -/
private def WorkerPlan.runsBody (w : WorkerPlan) :=
  !(w.rowImage? w.proc.decl.name).any (·.complete)

def WorkerPlan.prototype (w : WorkerPlan) (v : WorkerVariant := .ordinary)
    (suffix : String := "") (outlined : Bool := false)
    (inlineRoot : Option InlineRoot := none) : String :=
  let e := variantFrame v w.toEmitter
  let qualifier := if e.proc.decl.cold then "static __attribute__((cold, noinline)) "
    else if outlined || e.debugInfo.any (·.stepping) then "static __attribute__((noinline)) "
    else if let some root := inlineRoot then
      -- Expose a forwarding frame even when host entry checks make the call look cold.
      let forward := root.policy == .host && CallPlacement.forwardsFrame e.proc
      let clones := if root.requestsClones && !forward then " && defined(VIVE_TARGET_CLONES) && !defined(VIVE_DISABLE_ASM)" else ""
      let size := if root.policy == .resident then "" else " && !defined(__OPTIMIZE_SIZE__)"
      "static inline\n#if (defined(__GNUC__) || defined(__clang__)) && defined(__OPTIMIZE__)" ++ size ++
        clones ++ "\n__attribute__((always_inline))\n#endif\n"
    else "static inline "
  qualifier ++ e.signature suffix

private def WorkerPlan.canSpecialize (w : WorkerPlan) : Bool :=
  let d := w.proc.decl
  d.nativeLeaf.isNone && !d.cold && !w.banked && !w.frames.privateBanks.contains d.name &&
    !Parallel.hasGate w.proc && !CallPlacement.relocation w.proc && w.bodies.all (·.variant == .ordinary)

/-- Follow a source request out through checked indexed edits and their
    frame adapters. Stop at ordinary callers and at any ineligible body. -/
def SelectedWorkers.requestedInlines (ws : SelectedWorkers) (names : Std.HashSet String) :
    Std.HashSet String := Id.run do
  if names.isEmpty then return names
  let some root := ws.workers.head? | return {}
  let plans := Std.HashMap.ofList (ws.workers.map fun w => (w.proc.decl.name,w))
  let edits := Std.HashMap.ofList root.graph.residentEdits
  let targets := Std.HashSet.ofList (root.graph.residentEdits.map (·.2.target))
  return root.effects.foldAcyclic (fun picked p =>
    let name := p.decl.name
    let requested := names.contains name || (match edits[name]? with
      | some edit => picked.contains edit.target
      | none => targets.contains name && (CallPlacement.forwardTarget? p true).any picked.contains)
    if requested && (plans[name]?).any (·.canSpecialize) then picked.insert name else picked) {}

private structure InlineCall where
  name : String
  args : List Nat
  fixed : Array Bool

/-- Single-use callees can inherit a target or a fixed view extent
    without duplicating a body. Expose a fixed extent before the native
    compiler simplifies loop exits, even in a build without target clones. -/
private def inlineChildren (workers : List WorkerPlan) (roots : List String) (isEntry : String → Bool)
    (program : Bool) :
    Std.HashMap String InlineRoot := Id.run do
  if workers.tail.isEmpty then return {}
  let mut edges : Std.HashMap String (List Nat × List InlineCall) := {}
  let mut seen : Std.HashSet String := {}
  let mut shared : Std.HashSet String := {}
  let mut adapters : Std.HashMap String (Array Bool) := {}
  let edits := workers.head?.elim [] (·.graph.residentEdits)
  let residents := Std.HashMap.ofList edits
  let mut indexed : Std.HashSet String := {}
  for w in workers do
    if !w.runsBody then continue
    let d := w.proc.decl
    let mut calls : List InlineCall := []
    let mut lengths := []
    let mut selected : Std.HashSet Nat := {}
    let mut places : Std.HashSet Nat := {}
    for pc in [:w.proc.code.size] do
      match w.proc.code[pc]! with
      | .step (.borrowCell _ src _) .. =>
        if !residents.isEmpty then selected := selected.insert src
      | .step (.len _ src) .. => lengths := src :: lengths
      | .step (.lend dst _ extent _) .. =>
        if extent matches .fixed .. | .place _ then places := places.insert dst
      | .step (.call name _ args windows) yes no =>
        if let some edit := residents[name]? then
          if args[edit.root]?.any selected.contains then
            indexed := indexed.insert name
        if calls.isEmpty && !d.locals.isEmpty && windows.isEmpty && w.loops.offers.isEmpty &&
            CallPlacement.propagates w.proc yes no && (CallPlacement.forwardTarget? w.proc true).isSome &&
            w.canSpecialize then
          let copies := args.toArray.map fun i => i >= w.argumentCount && w.slots[i]!.ty.isScalar &&
            !w.fieldHomes.contains i && (w.sharedInput? i).isNone
          if copies.contains true then adapters := adapters.insert name copies
        let fixed := if places.isEmpty || (!program && !windows.isEmpty) then #[] else args.toArray.map places.contains
        if seen.contains name then shared := shared.insert name
        seen := seen.insert name
        -- A selected loop can repeat calls in its body. Other program calls
        -- still have one site and can pass on a fixed view extent.
        if w.loops.offers.isEmpty || (program && !w.bodies.any fun f => f.targets.any (fun t => t.2.covered pc)) then
          calls := ⟨name,args,fixed⟩ :: calls
      | _ => pure ()
    if let some (name,_) := d.callback then shared := shared.insert name
    if let some spec := d.byteMap then shared := shared.insert spec.mapper
    if (program || isEntry d.name || d.isPrivate) && w.canSpecialize then
      edges := edges.insert d.name (lengths,calls)
  let mut chosen : Std.HashMap String InlineRoot := {}
  for (_,edit) in edits do shared := shared.insert edit.target
  for (name,_) in edits do
    -- Let the host compiler reuse a prior selection from this storage.
    if indexed.contains name && edges.contains name && !shared.contains name then
      chosen := chosen.insert name ⟨name,.resident⟩
    shared := shared.insert name
  let mut pending : List InlineCall := roots.map fun n => ⟨n,[],#[]⟩
  while true do
    let ⟨name,_,fixed⟩ :: rest := pending | break
    pending := rest
    if shared.contains name || chosen.contains name then continue
    if let some (lengths,calls) := edges[name]? then
      -- A program has one entry. Expose its fixed backing storage through
      -- public library calls too, even if the worker delegates the length query.
      let specialized := !fixed.isEmpty && (if program then fixed.contains true
        else lengths.any fun i => fixed[i]?.getD false)
      chosen := chosen.insert name ⟨name, if specialized then .always else .clones⟩
      let calls := if program && specialized then
        calls.map fun c =>
          let actuals := c.args.toArray.mapIdx fun j i => c.fixed[j]?.getD false || fixed[i]?.getD false
          {c with fixed := actuals}
        else calls
      pending := calls ++ pending
  -- Keep a scalar-consuming worker with its sole forwarding adapter. A private
  -- stack argument is dead when either exit returns. Inlining preserves its
  -- actual address and lets the C compiler eliminate any unused writeback.
  if !adapters.isEmpty then
    for w in workers do
      let d := w.proc.decl
      let some copies := adapters[d.name]? | continue
      if shared.contains d.name || isEntry d.name || !w.loops.offers.isEmpty || !w.canSpecialize then continue
      let consumes := d.withExitMask true copies.size fun kept =>
        d.args.zipIdx.any fun (s,j) => copies[j]?.getD false && s.live && !kept s.name
      if consumes then chosen := chosen.insert d.name ⟨d.name,.always⟩
  return chosen

def workerPrototypes (workers : List WorkerPlan) (inlineRoot : Option InlineRoot)
    (inlineWorkers : Std.HashSet String := {}) : List (WorkerPlan × String) :=
  let graph := workers.head?.elim default (·.graph)
  let isEntry := (graph.entryIndex (inlineRoot.elim "" (·.name))).contains
  let inlineRoot := inlineRoot.filter fun _ => !workers.any fun w =>
    w.runsBody && w.proc.code.any fun | .step (.call name ..) .. => isEntry name | _ => false
  let children := match inlineRoot with
    | some root => inlineChildren workers (graph.unitEntries root.name) isEntry (root.policy == InlinePolicy.program)
    | none => {}
  workers.map fun e =>
    let name := e.proc.decl.name
    -- Expose the selected call to the same host optimization as a direct invocation.
    let forward := e.callContext.any (fun c => c.source != name) && (CallPlacement.directForwardTarget? e.proc).isSome
    let inlineEntry := if forward || (!inlineWorkers.isEmpty && inlineWorkers.contains name) then
      some {name, policy := .always}
    else inlineRoot.bind fun root =>
      if isEntry name then
        if root.policy != .program && e.proc.decl.nativeLeaf.isNone &&
            (!root.requestsClones || (!e.banked && !e.frames.privateBanks.contains name)) then some root else none
      else children[name]?.filter fun child => root.requestsClones || !child.requestsClones
    let signature := e.prototype (outlined := CallPlacement.relocation e.proc) (inlineRoot := inlineEntry)
    -- A loop worker outside the inlined chain can survive as a baseline-only
    -- function. Give its typed entry the same targets requested by the driver.
    let dispatch := inlineRoot.any (·.requestsClones) && inlineEntry.isNone &&
      !e.loops.offers.isEmpty && e.runsBody && e.canSpecialize && !e.debugInfo.any (·.stepping)
    (e, if dispatch then HostABI.specialize signature else signature)

end Vive.Core.Native
