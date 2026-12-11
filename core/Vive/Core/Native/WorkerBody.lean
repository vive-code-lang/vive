-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Statement.Render
import Vive.Core.BufferRepeat
import Vive.Core.Native.Assembly
import Vive.Core.Native.BoundWorker
import Vive.Core.Native.ForeignWorker
import Vive.Core.Native.LinkedChoice
import Vive.Core.Native.Region.Emit
import Vive.Core.Native.Tabulation
import Vive.Core.Native.WorkerBlocks
import Vive.Core.Native.WorkerSelection
import Vive.Core.SlotUse.DiscardedDivResults

/-! Lay out each selected C worker and its translation-unit helpers. -/
namespace Vive.Core.Native
open Vive.C (Statement go)
open Optimizer.Workers (SelectedFrame)

def Emitter.emitBody (e : Emitter) (tableWords : TableReader) (code : List (Instr × Nat))
    (sites : List Parallel.Site) (plans : List (List Nat)) (frame : SelectedFrame e.proc e.storedWords)
    (declaration : String) (entry : List String := []) :
    Result String := do
  let storage := e.wordStorage
  let body ← e.mergedCode code sites plans frame storage
  let entry := entry.map Statement.text
  let entry := (e.finiteCaller.map e.finitePrelude).toList ++ entry
  let entry := match e.bytePrefix with
    | none => entry
    | some fields =>
      let test := match byteExtent? fields.fields.need with
        | some extent => "if (" ++ e.place fields.source ++ ".len < UINT64_C(" ++ toString extent ++ ")) "
        | none => ""
      entry ++ ["  " ++ test ++ go fields.failure]
  let exits ← e.faultExits plans
  let locals := e.proc.decl.locals.zipIdx.filterMap fun (s,j) => do
    let i := e.argumentCount + j
    if let some (.literal b) := s.byteSource then some (e.byteLiteralDecl i b)
    else if s.byteSource.isSome then none
    else if e.borrowedRows.get.contains i then
      some ("  const " ++ e.layout.ctype s.ty ++ " *" ++ e.rowName i ++ ";")
    else if e.fieldHomes.contains i || e.discardedDivResults.contains i then none else
      let table := if s.ty == .slice .bytes then e.tableSize? i else none
      let ty := if let some size := table then ByteTable.localType size
        else if storage.contains i then "uint32_t" else e.layout.ctype s.ty
      some ("  " ++ ty ++ " " ++ e.place i ++ ";")
  let staged := e.placeResults.map fun i => "  " ++ e.layout.ctype e.proc.decl.args[i]!.ty ++ " " ++ e.place i ++ ";"
  let tables := code.filterMap fun (instr,pc) => match instr with
    | .step (.host (.table dst _ rows)) .. =>
      if (e.tableSize? dst).isSome then none else some s!"  vv_bytes {byteTableName pc}[{max 1 rows.length}];"
    | _ => none
  let prelude := (e.bound.parameters ++ (← e.tabulation tableWords) ++ staged ++ locals ++ tables ++ e.storagePrelude ++
    e.bound.locals).map Statement.text
  let present := fun (s : Statement) => match s with | .text "" => [] | _ => [s]
  let prelude := prelude ++ present body.declarations ++ entry ++ ["  " ++ body.first]
  return e.sourceFunction declaration prelude (body.blocks ++ present body.auxiliary) exits

-- Floating scalars are integer encodings. Inspect only initialized fields,
-- never padding, and let the checked worker handle other representations.
private partial def zeroProduct? (l : Layout) (g : Checked) (t : Ty) (field : String) : Option String := do
  if t.isScalar then return field ++ " == 0"
  let .named name args := t | none
  let r ← g.records.find? (·.name == name)
  guard (!r.isHostOwned && !r.isHostView && r.cases.isEmpty && r.vtable.isEmpty)
  let fields ← (r.fieldsAt args).zipIdx.mapM fun (f,i) =>
    zeroProduct? l g f.ty (field ++ "." ++ l.field t i)
  guard (!fields.isEmpty)
  return String.intercalate " && " fields

private def Emitter.zeroRepeat? (e : Emitter) : Option String := do
  let elem ← BufferRepeat.element? e.proc.decl
  guard (!e.banked && !e.layout.layoutAllocator elem && !e.debugInfo.any (·.stepping))
  let zero ← zeroProduct? e.layout e.graph elem (e.place 2)
  return "  if (" ++ zero ++ ") return vv_buffer_zeroed(&" ++ e.place 0 ++ ", " ++
    e.place 1 ++ e.layout.storeArgs elem ++ ");"

def WorkerPlan.emitWorker (w : WorkerPlan) (read : TableReader)
    (prototype : String) (code : List (Instr × Nat))
    (sites : List Parallel.Site) (region : Option Region.Emission) : Result String := do
  let e := w.toEmitter
  let plans ← e.cleanups code
  let call := fun (suffix : String) (values : List Nat) =>
    let args := (List.range e.argumentCount).map fun i =>
      (if values.contains i && !e.valueInputs.contains i then "*" else "") ++ e.formal i
    e.toModule.symbol e.proc.decl.name ++ suffix ++ "(" ++ String.intercalate ", " ((if e.banked then ["banks"] else []) ++ args) ++ ")"
  let dispatch := if w.bodies.any (fun f => f.variant == .range) then
      let gate := String.intercalate " && " <| e.ranges.guards.map fun (owner,n) =>
        e.place n ++ " <= " ++ e.place owner ++ ".len"
      ["  if (" ++ gate ++ ") return " ++ call "_range" [] ++ ";"]
    else []
  let mut definitions := (region.map fun r => e.sourceHelper r.definitions).toArray
  for body in w.bodies do
    let frame := variantFrame body.variant e
    let signature := match body.variant with
      | .ordinary => prototype
      | .range =>
        -- Native vectorization of an ordered loop uses the dispatcher's target.
        let root := if body.uses .ordered then some ⟨e.proc.decl.name,InlinePolicy.clones⟩ else none
        w.prototype .range "_range" (inlineRoot := root)
      | .checked => w.prototype .checked "_checked" true
      | .full => w.prototype .full "_full"
      | .finite => w.prototype .finite "_finite"
    let entry := frame.zeroRepeat?.toList ++ region.toList.flatMap (fun r => r.dispatch frame) ++
      (if body.variant == .ordinary then dispatch else [])
    let text ← frame.emitBody read code sites plans body signature entry
    definitions := definitions.push (if body.variant == .finite then
        "#if " ++ Target.finiteFma ++ "\n" ++ text ++ "\n#endif"
      else text)
    if body.variant == .checked then
      let wrapper := [prototype ++ " {"] ++ dispatch ++
        ["  return " ++ call "_checked" (e.checkedInputs.getD []) ++ ";", "}"]
      definitions := definitions.push (e.sourceHelper (String.intercalate "\n" wrapper))
  return String.intercalate "\n\n" definitions.toList

/-- The callback settles its row and all extra arguments on a fault.
    Reconstruct just the owner's hole, then use its normal disposer. -/
private def Layout.residentUnwind (l : Layout) (store : Ty) (root index : String) : Option String :=
  match store with
  | .array count elem =>
    -- The checked prefix holds the last element in the selected slot.
    -- The direct call left it at the end, so visit it at the same turn.
    let last := count - 1
    let pos := s!"j == {index} ? {last} : j"
    let drop := l.drop elem (l.typedCell elem root pos)
    some (s!"for (size_t j = {last}; j-- > 0;) " ++ "{ " ++ drop ++ " }")
  | .cell elem => some (l.cellFree elem (root ++ ".data"))
  | .slots elem =>
    some (l.slotFunction elem "vacate" ++ s!"(&{root}, {index}); " ++ l.drop store root)
  | .buf elem =>
    some ("vv_compact rest = {" ++ root ++ ", " ++ index ++ ", (" ++ index ++ ") + 1}; " ++
      l.drop (.compact elem) "rest")
  | _ => none

/-- The owner is parked while its selected row is lent out. Both ordinary
    exits retain the row. Only a fault requires settling the rest of the owner. -/
def Emitter.residentBody? (e : Emitter) (prototype : String) :
    Result (Option String) := do
  if e.banked then return none
  let some edit := e.graph.residentEdits.lookup e.proc.decl.name | return none
  let store ← e.typeAt edit.root
  let root := e.place edit.root
  let index := e.place edit.index
  let (invalid,offset,elem) ← match store, edit.window with
    | .array count elem, none =>
      pure (index ++ " >= " ++ toString count, index, elem)
    | .cell elem, none => pure (index ++ " != 0", "0", elem)
    | .slots elem, none =>
      pure ("!" ++ e.layout.slotFunction elem "has" ++ "(&" ++ root ++ ", " ++ index ++ ")", index, elem)
    | .buf elem, none =>
      pure (index ++ " >= " ++ root ++ ".len", index, elem)
    | .buf elem, some (start,size) =>
      let first := e.place start
      let count := e.place size
      pure (first ++ " > " ++ root ++ ".len || " ++ count ++
        " > " ++ root ++ ".len - " ++ first ++ " || " ++ index ++ " >= " ++ count,
        first ++ " + " ++ index, elem)
    | _, _ => throw "invalid resident edit owner"
  let values := e.inputs[edit.target]?.getD []
  let actual := fun pos value => (if values.contains pos then "" else "&") ++ value
  let cell := e.layout.typedCell elem root offset
  let arguments := actual 0 cell :: edit.stateArgs.zipIdx.map (fun (i,j) => actual (j+1) (e.place i))
  let (suffix,arguments) := if e.bound.forwarding?.isSome then ("_bound","bound" :: arguments) else ("",arguments)
  let call := e.toModule.symbol edit.target ++ suffix ++ "(" ++ String.intercalate ", " arguments ++ ")"
  let kept := e.proc.decl.exitNames false
  let cleanup := edit.stateArgs.reverse.filterMap fun i =>
    let s := e.slots[i]!
    if s.live && !kept.contains s.name then some (e.disposeValue s.ty (e.place i)) else none
  let refusal := if cleanup.isEmpty then "return false;" else
    "{ " ++ String.intercalate " " cleanup ++ " return false; }"
  let intro := prototype ++ " {\n  if (" ++ invalid ++ ") " ++ refusal ++ "\n  "
  -- The callee unwinds its arguments on a fault. A forgettable owner,
  -- such as an inline array of copyable values, has no cleanup left.
  if !e.faulty.contains e.proc.decl.name || e.slots[edit.root]!.canForget then
    return some (intro ++ "return " ++ call ++ ";\n}")
  let some unwind := e.layout.residentUnwind store root offset | return none
  return some (intro ++ "int status = " ++ call ++ ";\n  if (status < 0) { " ++ e.protectDrop store unwind ++ " }\n  return status;\n}")

private def Emitter.reserved? (e : Emitter) : Option String :=
  let name := e.proc.decl.name
  if e.frames.reserves name then
    some ("static inline " ++ e.signature "_reserved" true)
  else none

/-- Private banks are owned by this activation. The body borrows their
    addresses, so ordinary returns and fault returns use the same disposal. -/
private def Emitter.activation (e : Emitter) (prototype body : String) (count : Nat) : String :=
  let reserved := e.reserved?
  let args := List.range e.argumentCount
  let rows := args.map e.bank ++ (List.range count).map (fun i => s!"&locals[{i}]")
  let target := e.toModule.symbol e.proc.decl.name
  let params := args.map e.formal
  let call := target ++ "_body(" ++ String.intercalate ", " ("frame" :: params) ++ ")"
  let cleanup := e.frames.dispose e.proc.decl.name "locals" e.argumentCount count
  let init := if reserved.isSome then s!"  vive_init_private_at(locals, {count}, first);"
    else s!"  vive_init_private(locals, {count});"
  let lines := [
    s!"  struct vive_row locals[{count}]" ++ " = {0};", init,
    "  struct vive_row *frame[] = {" ++ String.intercalate ", " rows ++ "};",
    s!"  int status = {call};"] ++ cleanup ++ ["  return status;"]
  let activation := e.sourceHelper (C.function (reserved.getD prototype) (lines.map Statement.text))
  let ordinary := if reserved.isNone then [] else
    let actuals := String.intercalate ", " (s!"vive_reserve_private({count})" :: "banks" :: params)
    [e.sourceHelper (C.function prototype [.text s!"  return {target}_reserved({actuals});"])]
  body ++ "\n\n" ++ String.intercalate "\n\n" (activation :: ordinary)

def WorkerPlan.emit (w : WorkerPlan) (read : TableReader)
    (prototype : String) (sites : List Parallel.Site) (direct : String → Bool := fun _ => false) :
    Result String := do
  let e := w.toEmitter
  if let some (.linked w) := e.proc.decl.nativeLeaf then
    let worker := workerLink w.toLinkedWorker e.fpEnvironment
    if direct e.proc.decl.name then
      if e.bound.forwarding?.isSome then return BoundWorker.invoke e worker prototype e.bound.fixed
      let link := directWorker worker e.layout e.proc.decl.args e.valueInputs true
      return "extern " ++ link.prototype ++ ";\n" ++ C.function prototype
        [.text ("  return " ++ link.symbol ++ "(" ++ String.intercalate ", " link.operands ++ ");")]
    let slots := List.range e.proc.decl.args.length
    let args := slots.map fun i => (if e.valueInputs.contains i then "(void *)&a" else "(void *)a") ++ toString i
    let args := (if worker.banks then "banks" else "NULL") :: args
    let (decl,target) := match e.layout.imports? with
      | some impl => ("", impl.symbol ++ ".call_" ++ worker.symbol)
      | none => (s!"struct vive_row;\nextern int {worker.symbol}({workerParams slots.length});\n",worker.symbol)
    return decl ++ C.function prototype [.text ("  return " ++ target ++ "(" ++ String.intercalate ", " args ++ ");")]
  if let some (.ambient op) := e.proc.decl.nativeLeaf then
    return ← ambientBody e.admittedFP op (e.toModule.symbol e.proc.decl.name) prototype
      (fun i => if e.valueInputs.contains i then s!"a{i}" else s!"(*a{i})")
  if let some (.assembly variants) := e.proc.decl.nativeLeaf then
    return e.assemblyBody prototype variants
  if let some (.region address extent) := e.proc.decl.nativeLeaf then
    return ← e.regionBody prototype address extent
  if let some symbol := e.proc.decl.foreignSymbol then
    return e.foreignBody prototype symbol e.graph.records
  if !e.debugInfo.any (·.stepping) then
    if let some body ← e.residentBody? prototype then return e.sourceHelper body
    if let some body := e.linkedChoice? prototype direct then return body
  let w := {w with discardedDivResults := SlotUse.discardedDivResults e.proc}
  let code ← e.proc.reachable
  let privateBanks := e.frames.privateBanks[e.proc.decl.name]?
  let region := w.arithmetic.plan?.map (Region.emit e)
  let body ← w.emitWorker read (if privateBanks.isSome then w.prototype .ordinary "_body" else prototype)
    code sites region
  return privateBanks.elim body (e.activation prototype body)

private def WorkerPlan.declarations (w : WorkerPlan) (prototype : String) : List String :=
  let ordinary := (prototype :: w.toEmitter.reserved?.toList).map (· ++ ";")
  let full := if w.bodies.any (·.variant == .full) then [w.prototype .full "_full" ++ ";"] else []
  let finite := if w.finiteRow.isSome then
      ["#if " ++ Target.finiteFma ++ "\n" ++ w.prototype .finite "_finite" ++ ";\n#endif"]
    else []
  ordinary ++ full ++ finite

/-- Shared data and kernels are emitted before any worker that uses them. -/
private structure Helpers where
  locations : Std.HashMap String (String × Nat) := {}
  literals : Array String := #[]
  scans : List Scan.Kernel := []
  transposes : Array String := #[]
  copySymbol? : Option String := none
  strict : Bool
  inlineFP : Bool := false

private def Helpers.literal (h : Helpers) (w : WorkerPlan) (reads : TableReads)
    (name : String) (words : Array UInt64) : Helpers :=
  if w.debugInfo.isSome || h.locations.contains name then h else
    let (symbol,count,data) := match reads.literal? name with
      | some t => (t.symbol name,t.count,t.declaration name)
      | none =>
        let symbol := w.toModule.helperSymbols s!"literal_bytes_{h.literals.size}"
        (symbol,words.size,"static " ++ tableDeclaration words .u8 (some symbol))
    {h with locations := h.locations.insert name (symbol,count), literals := h.literals.push data}

private def Helpers.worker (reads : TableReads) (prior : Helpers) (w : WorkerPlan) : Helpers := Id.run do
  let mut h := prior
  let name := w.proc.decl.name
  if let some (.ambient op) := w.proc.decl.nativeLeaf then
    h := if op.driverInline then {h with inlineFP := true} else {h with strict := true}
  if let some image := (w.rowImage? name).filter (!·.internal) then
    let decl := image.declaration name (image.ctype w.layout w.proc.decl)
    h := {h with literals := h.literals.push decl}
  if w.libraryScans then
    if w.finiteCaller.isSome then h := {h with scans := .finite :: h.scans}
    for ins in w.proc.code do
      if let .step (.octetFind _ _ _ reverse) .. := ins then
        h := {h with scans := (if reverse then .rfind else .find) :: h.scans}
  -- A transpose belongs to its worker and is shared across target variants.
  let mut seen : Std.HashSet Nat := {}
  for frame in w.bodies do
    for (_,selection) in frame.targets do
      for offer in selection.chosen do
        match offer.implementation with
        | .scan (.literal c) => h := h.literal w reads c.scan.accessor c.table.words
        | .scan scan => if w.libraryScans then
            if let some k := Scan.kernel? scan then h := {h with scans := k :: h.scans}
        | .copy _ => if h.copySymbol?.isNone then h := {h with copySymbol? := some w.copySymbol}
        | .affine p =>
          if seen.contains p.entry then continue
          let some copy := p.transposeCopy? | continue
          let body := w.toEmitter.sourceHelper (w.toEmitter.packedTranspose p.entry copy) (some p.entry)
          h := {h with transposes := h.transposes.push body}
          seen := seen.insert p.entry
        | _ => pure ()
  return h

private def Helpers.prelude (h : Helpers) (kernels declarations : List String) : String :=
  let headers := (if h.strict || h.inlineFP then ["#include \"ieee.h\""] else []) ++
    (if h.strict then ["VV_IEEE_STRICT_BEGIN"] else [])
  let packed := if h.transposes.isEmpty then [] else
    ["#if VV_HAS_BUILTIN(__builtin_shufflevector)"] ++ h.transposes.toList ++ ["#endif"]
  let copy := h.copySymbol?.toList.map boundedCopyHelper
  String.intercalate "\n" (headers ++ kernels ++ h.literals.toList ++ packed ++ declarations ++ copy)

def WorkerBody.render (plan : SelectedWorkers) (inlineRoot : Option InlineRoot)
    (scanDefinitions : List Scan.Kernel → Result (List String)) (wrappers : List String := [])
    (direct : String → Bool := fun _ => false)
    (inlineWorkers : Std.HashSet String := {}) (tableReads : TableReads := {})
    (providers : List LinkedWorker := []) (frames : BoundWorker.Frames := {}) : Result (List String) := do
  let ⟨read,workers,fpEnvironment,extra⟩ := plan
  let base := workerPrototypes workers inlineRoot inlineWorkers
  let bound := BoundWorker.select base direct providers frames
  let signatures := bound.entries ++ workerPrototypes extra inlineRoot inlineWorkers
  let declarations := signatures.flatMap fun (w,sig) => w.declarations sig
  -- The host still admits the FP environment when all workers live in other units.
  let helpers := workers.foldl (Helpers.worker tableReads) {strict := fpEnvironment}
  let definitions ← signatures.mapM fun (e, prototype) => do
    let sites ← (Parallel.gates e.proc).mapM (Parallel.site e.proc)
    let name := e.proc.decl.name
    let body ← if let some image := (tableReads.image? name).filter (·.complete) then
      let fast := e.toEmitter.tablePrefix (image.target e.toEmitter) (image.symbol name) image.count true
      pure (C.function prototype ((e.bound.parameters ++ [fast]).map Statement.text))
    else match tableReads.literal? name with
      | some shape =>
        let decl := if helpers.locations.contains name then "" else shape.declaration name ++ "\n"
        pure (decl ++ shape.getter e.toEmitter name prototype)
      | none =>
        let addresses := if e.debugInfo.isSome then e.literalBytes else fun n => helpers.locations[n]?
        let worker := {e with literalBytes := addresses}
        worker.emit read prototype sites direct
    let body := if e.proc.decl.nativeLeaf.isSome then e.toEmitter.sourceHelper body else body
    if helpers.strict then
      if let some (.ambient op) := e.proc.decl.nativeLeaf then
        if op.driverInline then return "VV_IEEE_NATIVE_BEGIN\n" ++ body ++ "\nVV_IEEE_NATIVE_END"
    if sites.isEmpty then return body
    let joins ← sites.mapM fun s => do
      return e.toEmitter.sourceHelper (← e.toEmitter.joinTrampoline s) (some s.gate)
    return String.intercalate "\n\n" (joins ++ [body])
  let kernels ← scanDefinitions helpers.scans.eraseDups
  let prelude := helpers.prelude kernels (bound.declarations ++ declarations)
  let closing := if helpers.strict then ["VV_IEEE_STRICT_END"] else []
  return prelude :: definitions ++ bound.wrappers ++ wrappers ++ closing

end Vive.Core.Native
