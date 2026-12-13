-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.Core.IR.ExitMasks
import Vive.Core.Native.HostABI.Interface
import Vive.Core.Native.HostABI.Publication
import Vive.Core.Native.HostABI.Snapshot
import Vive.Core.Native.HostABI.State

/-! Plan the parameters, carriers and admission checks of a host frame. -/
namespace Vive.Core.Native.HostABI

/-- Input position to the positions of results it can lend. A C++ range
    lender needs stable storage. A Rust input outlives each listed result. -/
abbrev Lenders := Std.HashMap Nat (List Nat)

def checkLenders (records : List Record) (d : Proc)
    (owned : Std.HashSet Ty) (safeRust := false) : Result Lenders := do
  let loans := Analysis.Indexed.filterMap d.args fun k s =>
    if !s.live && s.ty.isLoan then some (s,k) else none
  if loans.isEmpty then return {}
  let lenders := d.withExitMask true d.args.length fun live =>
    Std.HashMap.ofList <| Analysis.Indexed.filterMap d.args fun i s =>
      if s.live && live s.name then some (s.name, (s,i)) else none
  let mut origins : Lenders := {}
  for (s,k) in loans do
    if isState s.ty then throw "a native loan result needs a C object element"
    if let .view writable elem := s.ty then
      let typed := s.roots.all fun root => lenders[root]?.any fun (parent,_) =>
        parent.ty == s.ty || parent.ty == .view true elem
      unless typed do
        unless (← ObjectShape.allBitsValid records elem) do
          throw s!"borrowed result '{s.name}' requires unrestricted elements"
        -- Assigning a Rust product can leave padding uninitialized in the backing bytes.
        if safeRust && writable then
          unless (← ObjectShape.byteLayoutOf records elem).2 do
            throw "a mutable Rust result requires elements without padding"
    let missing := s!"borrowed result '{s.name}' needs a retained host lender"
    if s.roots.isEmpty then throw missing
    for root in s.roots do
      let some (parent,i) := lenders[root]? | throw missing
      unless parent.ty matches .slice _ | .ref _ do
        if s.ty.isWindow then
          unless parent.ty.isWindow || (parent.hostEdit && owned.contains parent.ty && (parent.ty matches .named ..)) do throw missing
        else unless parent.ty matches .slots _ | .buf _ do throw missing
      origins := origins.insert i (k :: origins.getD i [])
  return origins

def Input.ofSlot (s : Slot) (i : Nat) : Input :=
  if let .host kind := s.ty then .host i kind
  else if s.ty == .span || s.ty == .owner then .span i
  else if s.ty.isByteView then .bytes i s.ty.isExclusiveView
  else if isState s.ty then .object i s.ty
  else if let some (ty, writable) := Object.address? s then .address i ty writable
  else .object i s.ty

def Input.direct (arg : Input) (layout : Layout) (windows : Lenders := {}) : Parameter := match arg with
  | .host i (.record name) => .single (layout.ctype (.host (.record name))) s!"x{i}"
  | .host i .text => .range "const uint8_t" i true
  | .host i (.slice elem) =>
    .range ("const " ++ HostView.C.elementType layout.namePrefix elem layout.viewABI.cBinding?) i
  | .address i e w => .pointer ((if w then "" else "const ") ++ layout.ctype e ++ " *") s!"x{i}"
  | .object i (.view w e) => .range ((if w then "" else "const ") ++ layout.ctype e) i false (windows.contains i)
  | .object i (.slice e) => .range ("const " ++ layout.ctype e) i false (windows.contains i)
  | .object i ty => .single (layout.ctype ty ++ " ") s!"x{i}"
  | .span i => .range "const uint64_t" i
  | .bytes i w => .range (if w then "uint8_t" else "const uint8_t") i true (windows.contains i)

private def Input.parameter (layout : Layout) (hidden owned : Std.HashSet Ty) (windows : Lenders)
    (arg : Input) : Parameter := Id.run do
  if let .address i e w := arg then
    unless layout.isPublicObject e do return Snapshot.parameter e (owned.contains e) (!w) s!"x{i}"
  if let .object i ty := arg then
    if isState ty then return stateParameter hidden ty i
    if (ty matches .named .. | .array ..) && !layout.isPublicObject ty then
      return .consumed (Snapshot.carrier ty (owned.contains ty) ++ " *") ("vv_val_" ++ Snapshot.label ty) s!"x{i}"
  return arg.direct layout windows

private def Lane.window (layout : Layout) (lane : Lane) (elem : Ty) : Parameter :=
  let name := if lane.carrier.isExclusiveView then "mutview" else "view"
  .wrapped (layout.ctype lane.carrier ++ " *") s!"::vive::borrowed::{name}<{layout.ctype elem}>" lane.name

/-- The public header names the pointee without the worker's local typedef. -/
def resultCarrier (l : Layout) : Ty → String
  | .ref elem => "const " ++ l.ctype elem ++ " *"
  | ty => l.ctype ty

private def Lane.parameter (layout : Layout) (owned : Std.HashSet Ty) (lane : Lane) : Parameter :=
  match lane.carrier with
  | .view _ elem => lane.window layout elem
  | .bytes | .mutbytes | .packedBytes .. => lane.window layout .octet
  | .slice elem => .wrapped "vv_slice *" s!"::vive::borrowed::slice<{layout.ctype elem}>" lane.name
  | .ref elem =>
    if owned.contains elem then
      .wrapped (Snapshot.reader elem ++ " *") ("vv_ref_" ++ Snapshot.label elem) lane.name
    else .pointer (resultCarrier layout lane.carrier ++ "*") lane.name
  | ty =>
    if layout.isPublicObject ty then .pointer (layout.ctype ty ++ " *") lane.name
    else Snapshot.parameter ty (owned.contains ty) false lane.name

def hasDescriptor (ty : Ty) : Bool :=
  ty.isMemoryView || ty matches .view .. | .slice _ | .host .text | .host (.slice _)

/-- The linker supplies positions common to the declaration and its worker.
    A table of byte rows also depends on the addresses inside it. -/
private def scopedInputs (args : List (Slot × Nat)) (layout : Layout) (hidden owned : Std.HashSet Ty)
    (indices : List Nat) : Result (Std.HashSet String) := do
  -- A binding can remember a carrier address, but each handoff is a new call.
  let mut loans := Std.HashSet.ofList (args.filterMap fun (s,i) =>
    if Snapshot.privateInput layout s then some s!"x{i}" else none)
  if indices.isEmpty then return loans
  let slots := args.toArray
  for i in indices do
    let some (slot,_) := slots[i]? | throw s!"unknown reborrow position {i}"
    unless slot.live do throw s!"cannot reborrow output '{slot.name}'"
    let arg := (Input.ofSlot slot i).parameter layout hidden owned {}
    if (arg matches .single ..) || slot.ty == .slice .bytes then
      throw s!"reborrow position {i} requires a flat borrowed input"
    loans := loans.insert arg.field
  return loans

/-- The same slot order governs the public ABI, caller storage checks
    and arguments forwarded by a prepared frame. -/
structure Arguments where
  inputs : List Input
  parameters : List Parameter
  destinations : List Parameter
  views : List (Slot × Nat)
  loans : Std.HashSet String
  owned : Std.HashSet Ty
  snapshots : List Ty
  objects : List Object.Declaration
  rustObjects : RustObjects
  needsHostTypes : Bool
  refinements : List String
  dispatchInputs : Std.HashSet String

/-- Check lenders and opaque storage before projecting the host signature. -/
def Arguments.prepare (graph : Checked) (layout : Layout) (entry : Proc)
    (publication : Publication) (form : Form) (reborrow : List Nat) : Result Arguments := do
  let args := entry.args.zipIdx
  let byValue := publication.resultType.isSome
  let states := stateSlots entry
  for (s,_) in states do checkState graph entry s byValue
  let residents := states.filterMap fun (s,_) => match s.ty.referent with
    | .buf elem => some elem
    | _ => none
  let opaqueElems := residents.eraseDups.filter (!ObjectShape.plainElement graph.records ·)
  let hidden := Std.HashSet.ofList (opaqueElems.map Ty.buf)
  let exposed := if hidden.isEmpty then args else args.filter fun (s,_) => !hidden.contains s.ty.referent
  let snaps := (exposed.filterMap fun (s,_) => Snapshot.type? layout s).eraseDups
  let owned := Std.HashSet.ofList (snaps.filter (!Foreign.admitsSnapshot graph.records ·))
  let windows ← checkLenders graph.records entry owned
  let (objects,rustObjects) ← Snapshot.objects graph layout entry owned byValue snaps exposed
  let objects := objects ++ opaqueDeclarations layout opaqueElems
  -- The caller lends a snapshot while the worker receives an independent value.
  let supplied := if snaps.isEmpty then args else args.map fun (s,i) =>
    if Snapshot.privateInput layout s && Snapshot.copies entry s i then ({s with ty := .ref s.ty},i)
    else (s,i)
  let inputs := supplied.filterMap fun (s,i) => if s.live then some (Input.ofSlot s i) else none
  let views := supplied.filter fun (s,_) =>
    s.live && (s.ty.isMemoryView || s.ty.isHostBorrow || Object.isView s.ty || s.hostEdit ||
      Snapshot.privateInput layout s || isState s.ty)
  let loans ← scopedInputs supplied layout hidden owned reborrow
  let parameters := inputs.map (Input.parameter layout hidden owned windows)
  let destinations := publication.pointers.map (Lane.parameter layout owned)
  let reject := "return " ++ publication.decline ++ ";"
  let check := fun ((s,i) : Slot × Nat) => do
    if !s.live || isState s.ty then return []
    if let some t := Snapshot.type? layout s then
      if Snapshot.reads owned s then
        return [s!"  if ({Snapshot.wrongDomain layout t s!"x{i}"}) {reject}"]
      if owned.contains t then return [s!"  if (x{i}->drop != {layout.dropName t}) {reject}"]
      return s!"  if (!x{i}->ready) {reject}" :: (← Object.checks layout graph t s!"x{i}->value" reject)
    let checks ← Object.inputChecks layout graph s i reject false
    if form.prepared && !checks.isEmpty && !loans.contains s!"x{i}" then
      if let .slice elem := s.ty then
        let ty := layout.ctype elem
        return [s!"  const {ty} *p{i} = (const {ty} *)frame->x{i}.data;",
                s!"  size_t n{i} = frame->x{i}.len;"] ++ checks
    return checks
  let checksBySlot := (args.mapM check).run' {}
  let vacancies := publication.pointers.filterMap fun lane =>
    if owned.contains lane.carrier then some s!"  if ({lane.name}->drop) {reject}" else none
  -- The dispatch half loads only the frame fields needed to check the call.
  let dispatchInputs := if form == .bound .dispatch then
      Std.HashSet.ofList <| (args.zip checksBySlot).filterMap fun ((s,i),checks) =>
        if isState s.ty || !checks.isEmpty then some s!"x{i}" else none
    else {}
  let needsHostTypes := !states.isEmpty || !windows.isEmpty ||
    inputs.any (· matches .host .. | .object _ (.slice .bytes))
  return { inputs, parameters, destinations, views, loans, owned, snapshots := snaps,
           objects, rustObjects, needsHostTypes, refinements := checksBySlot.flatten ++ vacancies, dispatchInputs }

def Arguments.snapshotStates (a : Arguments) (layout : Layout) :=
  String.join (a.snapshots.map fun t => Snapshot.state layout t (a.owned.contains t))

/-- Bound inputs keep a descriptor in the frame. A reborrowed input
    gets its descriptor from the current invocation instead. -/
def descriptor (layout : Layout) (ty : Ty) (i : Nat) : String :=
  let cast := match ty with
    | .view true _ => "(uint8_t *)"
    | .view false _ => "(const uint8_t *)"
    | .owner => "(uint64_t *)"
    | _ => ""
  "  " ++ layout.ctype ty ++ s!" x{i} = " ++ "{ " ++ s!"{cast}p{i}, n{i}" ++ " };"

def Arguments.descriptors (a : Arguments) (layout : Layout) (reborrowed : Bool) : List String :=
  a.views.filterMap fun (s,i) => do
    guard (hasDescriptor s.ty && (a.loans.contains s!"x{i}" == reborrowed))
    return descriptor layout s.ty i

end Vive.Core.Native.HostABI
