-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.ObjectCopies
import Vive.Core.Native.ObjectC.Machine.Literals
import Vive.Compiler.Rendered.BufferFactories
import Vive.Compiler.Rendered.ObjectArguments
import Vive.Compiler.Rendered.ObjectStorage.Indexed
import Vive.Compiler.ProofReport.Claims

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

inductive ObjectProfile where
  | plain | motion | copy
  deriving BEq

/-- Transfers can be checked from the two workers alone. Otherwise
    compare the complete catalog, reusing the parsed speed profile. -/
def ObjectProfile.compare (check : ∀ {rel}, Rendered.ObjectProfiles.Reader rel → ObjectProfile → Result Value) :
    Result Value :=
  check Rendered.ObjectCopies.read .copy <|> check Rendered.ObjectProfiles.readMotion .motion

def copyMethods (names : List String) :=
  (names ++ ["header","linked_gate","linked_prefix","paintShortcut"]).map ("ViveProofs.Renderer.Objects.Bulk." ++ ·)

def ObjectProfile.assumptions (mode : ObjectProfile) (inputs : Native.ObjectC.Machine.Requirements) :=
  let readers := if inputs.references.isEmpty then "slice" else "slice or immutable reference"
  let slices := if inputs.borrowed.isEmpty then [] else
    ["Each incoming " ++ readers ++ " occupies its own immutable allocation, indexed by its parameter position, starting at offset zero. Its initialized elements have their declared representations. Other views use separate allocations"]
  if mode == .copy then
    slices ++ ["The active range copy helper implements the checked runtime header. Nonempty views have non-null pointers, and storage and fill values have the modeled bytes"]
  else slices

private def ordinaryMembers (rs : List Record) (q : CheckedProc) :=
  !rs.isEmpty && q.decl.slots.any fun s => match s.ty with
    | .named name _ => (rs.find? (·.name == name)).any (!·.reprC)
    | _ => false

private def workerReport (c : Rendered.ObjectWorkers.Certificate p l root u) (mode : ObjectProfile) :=
  let members := c.link.image.all
  let inputs := c.link.image.requirements
  let allPointers := c.link.image.allPointers
  let claim (ns name : String) :=
    if !allPointers && name == "referent" then "ViveProofs.Renderer.Objects.Group.Current.referent"
    else ns ++ name
  let methods := if mode == .copy then
      "Vive.Compiler.Rendered.ObjectCopies.inspect" :: copyMethods ["prefixes","defined","faults","returns"]
    else if mode == .motion then
      "Vive.Compiler.Rendered.ObjectProfiles.verifyWorkers" ::
      ["configured","activations","referent","defined","faults","returns"].map (claim "ViveProofs.Renderer.Objects.Profile.")
    else
      "Vive.Compiler.Rendered.ObjectWorkers.verify" ::
      ["definition","activations","referent","execution","location","defined","source_to_c","c_to_source","faults","returns"].map
        (claim "ViveProofs.Renderer.Objects.")
  let extra := if mode == .motion then
    ["Both speed settings execute the C labels selected by the incoming macro definitions. Cached words match their expressions through the inner loop and its worker calls"]
    else []
  let full := members.all fun f => (f.proc.decl.slots.drop f.worker.worker.vars.length).all (·.placeHome.isSome)
  let prefixes := if mode == .copy then
    ["Both speed settings have defined operations at every finite prefix. The allocation table and all cells match a reached scalar prefix"]
    else
    [s!"Every finite prefix has defined operations in the model. At its fuel limit the location, stack, {if full then "live" else "retained"} values and entire allocation table agree with the optimized reference continuation",
     "Each live source slot has its value in a declared C cell or in the corresponding member bytes of a partitioned inline object" ++
       (if full then "" else ", except for discarded word results of division"),
     "A source fault propagates through signed C handlers to a negative worker result with precisely the final source bytes. The emitted destructor chains on these paths terminate without changing the bytes",
     "Window calls preserve the parent allocation and pass the exact subrange. Both implementations of a packed transfer read and write the same bytes, and the reachable invocation justifies any omitted bounds or size check",
     if allPointers then "At every block the object pointers in the active function resolve to initialized bytes in their own activation, a suspended caller or an immutable input allocation. Selecting a field yields its declared value"
     else "At every block, the verified pointer slots still address their original storage. A discarded pointer can retain an outdated snapshot. Each access requires a valid snapshot"]
  let slices := members.any (fun f => f.proc.code.any (fun ins => ins matches .step (.openSlice ..) ..))
  let sliceProofs := if slices then
    ["ViveProofs.Renderer.Objects.Arrays.linked","Vive.Core.Native.ObjectC.Arrays.backing"] ++
    (if inputs.borrowed.isEmpty then [] else
      ["ViveProofs.Renderer.Objects.Arrays.linkedDescriptor","Vive.Core.Native.ObjectC.Arrays.incomingWindow"])
    else []
  let sliceClaim := if slices then ["When the active header passes Vive.C.Objects.Arrays.Helper.checked, its vv_slice_open constructs the exact element interval. Empty slices have a null pointer. Each other slice still addresses the original allocation and represents every selected element, including through nested calls"] else []
  let ordered := members.any fun f => ordinaryMembers l.graph.records f.proc
  let body := proved (methods ++ sliceProofs) (extra ++ sliceClaim ++ prefixes ++
    ["Each reached C worker parses from its named definition in the emitted translation unit. " ++
       (if ordered then "Ordinary structs match the declared sequence of uint64_t members. Member transfers use field names and assume no struct byte offsets"
        else "The declaration table determines the object layouts"),
     "The original selected source and the emitted worker have identical return statuses, public tuples and final allocation contents in both directions, including earlier writes on a path that refuses"])
    (mode.assumptions inputs ++ ["Initially present values have the declared types, occupancy and physical representations. Each descriptor refers to its full element extent in a live allocation",
     "Region lengths fit size_t, addresses do not wrap, and region bases support the alignments of typed window openings in the worker",
     "LP64 little-endian C ABI, valid distinct argument slots and restrict pointers, active C layout assertions, integer macros, arithmetic signed right shift, GCC/Clang overflow builtins and headers",
     "The native C frontend, compilation, ABI realization and machine execution are trusted"])
  let blocks := (members.map fun f => (Native.ObjectC.Group.positions f.proc).length).sum
  let entries := [("workers",encode members.length),("blocks",encode blocks),("optimized",encode true)]
  counted body (if mode != .plain then ("profiles",encode (2 : Nat)) :: entries else entries)

def factoryReport (public_ : Bool) :=
  let methods := ["Vive.Compiler.Rendered.BufferFactories.verifyWorker","ViveProofs.Renderer.Objects.Buffers.worker",
    "ViveProofs.Renderer.Objects.Buffers.response","Vive.Core.Native.ObjectC.Buffers.returned",
    "Vive.C.Resources.Growth.complete"]
  let wrapper := if public_ then ["Vive.Compiler.Rendered.BufferFactories.verify",
    "ViveProofs.Renderer.Objects.Buffers.publicCall","ViveProofs.Renderer.Objects.Buffers.issued"] else []
  let output := if public_ then ["The parsed public wrapper publishes the capacity through its output pointer exactly when the worker accepts. Every other scalar in the caller's store keeps its value"] else []
  proved (methods ++ wrapper) (output ++
    ["The named workers and the linked container destructor parse from the emitted translation unit. The original selected reference graph and the C call terminate through the same byte-view guards and reservation",
     "Every allocator response has a corresponding source policy. For a fixed policy the return flags and capacities agree under the stated allocator contract",
     "A rejected guard bypasses the reservation. A reached nonzero representable request asks for exactly the element count times its actual C size in bytes. A size overflow refuses before the hook",
     "Success returns the requested capacity and frees the delivered pointer exactly once, including a null release for a zero count. Refusal skips the release. The source restores all credits and counts each reached nonzero reservation"])
    ["The active header satisfies the parsed growth and container-free contracts. The payload reserve and allocation-result hooks supply the modeled pointer or null",
     "For a prescribed source policy, approved counts fit size_t in bytes and the nonempty representable hook returns a pointer exactly when the policy permits the reservation",
     "LP64 C, valid caller-owned writable scalar, valid allocation and release hooks, active layout assertions and integer macros. The C frontend, native compilation and machine execution are trusted"]

def incomingReport (public_ : Bool) :=
  let methods := ["Vive.Compiler.Rendered.ObjectInputs.verify","ViveProofs.Renderer.Objects.Incoming.helper"] ++
    ["execution","defined","prefix_","source_to_c","c_to_source","returns"].map ("ViveProofs.Renderer.Objects.Incoming." ++ ·)
  let wrapper := if public_ then ["Vive.Compiler.Rendered.ObjectArguments.verify"] ++
    ["preflight","entered","defined","completed","returns"].map ("ViveProofs.Renderer.Objects.Incoming.Public." ++ ·) else []
  let output := if public_ then
    ["The parsed C wrapper checks representable sizes, alignment of nonempty spans and disjointness of all ranges involving a writer. Preflight refusal returns before the worker with all original bytes. Each admitted worker gets the actual pointer/count pairs and scalar inputs",
     "Preflight proves separation between every incoming slice and every writer. Only bytes within the caller's mutable spans can change, even when an admitted worker refuses"] else []
  let contract_ := if public_ then [] else ["The initial protected byte set contains each immutable slice and is disjoint from every writable input"]
  proved (methods ++ wrapper) (output ++
    ["The named C worker parses from the emitted unit. At every finite instruction count it is defined and its label, live values and allocation bytes agree with the optimized reference execution",
     "Each live slice and borrowed element pointer represents its logical value at the actual address in the current heap. Its full protected byte interval persists through every write, including for disjoint ranges of the same allocation",
     "A checked vv_slice_open returns the requested element interval, using a null pointer for an empty range. A borrowed element load reads the current heap at its declared member offset",
     "A source return exists exactly when a C return exists with the same status and final allocation table. Every live public slot represents its returned value from the selected source, including after a partial edit and refusal"])
    (contract_ ++ ["Admitted arguments have their declared types and occupancy. The supplied live allocations represent the selected logical elements in their C layouts",
     "Allocation sizes and addresses fit size_t and uintptr_t. LP64 little-endian C ABI, aligned typed pointers, checked header helpers, restrict contracts and active C layout assertions",
     "The C frontend, native compilation and machine execution are trusted"])

private def requestsStorage (q : CheckedProc) :=
  q.code.any fun
    | .step op .. => (Native.ObjectC.Managed.Source.reservation op).isSome
    | _ => false

def closedStorage (p : Checked) (q : CheckedProc) :=
  decide (Rendered.ObjectStorage.accepts q 0) && p.procs.any requestsStorage

def indexedStorage (p : Checked) (q : CheckedProc) :=
  decide (Rendered.ObjectStorage.accepts q 1) && p.procs.any requestsStorage

private def managedReport (paths : List (C.Objects.Managed.Tree C.Objects.Managed.Output)) (indexed public_ : Bool) :=
  let prefix_ := "Vive.Compiler.Rendered.ObjectStorage." ++ (if indexed then "Indexed." else "")
  let methods := [prefix_ ++ "verifyWorker","Vive.C.Storage.array_access"] ++
    ["worker","provider","terminals","decisions"].map ("ViveProofs.Renderer.Objects.Managed." ++ ·)
  let wrappers := if public_ then [prefix_ ++ "verify",
    "ViveProofs.Renderer.Objects.Managed.publicCall","ViveProofs.Renderer.Objects.Managed.publicProvider"] else []
  let publication := if public_ then
    ["The parsed public caller invokes the worker with a staging slot. Success writes the exact scalar to the designated pointer. On refusal the caller's store is retained"] else []
  let scope := ["The managed invocation begins with its single result slot vacant and the source's literal regions initialized",
    "The allocation hook supplies its permit/refuse decision on each nonempty request and valid aligned storage when successful. Runtime helpers implement the modeled allocations, occupancy tests and release semantics",
    "The native C frontend, compiler, ABI realization and machine execution are trusted, with valid writable output storage and the ordinary little-endian LP64 profile"]
  let claims := ["At every allocator budget and denial ordinal the selected reference machine and the parsed C worker terminate with the same status, result, attempt count and retained credits. Each possible native provider response also has such a source policy",
    "The entire ordered trace of nonempty dense or sparse requests agrees, including counts, decisions and already held capacity. The final physical heap carries the exact members, array elements and initialized buffer contents of the logical result. Each surviving allocation belongs to that result exactly once",
    "The result holds for all modeled ordinary optimization and word-order profiles. Every terminal state persists at every larger source and C budget"]
  let inputs := if indexed then
    ["For every unsigned 64-bit input, the allocation and output guarantees hold at the supplied value"] else []
  let lemmas := if indexed then ["Vive.Core.Native.ObjectC.Managed.Partition.get",
    "Vive.Core.Native.ObjectC.Managed.Symbolic.runs","Vive.C.Objects.Managed.Symbolic.Range.runs",
    "ViveProofs.Renderer.Objects.Managed.allIndices"] ++
      (if public_ then ["ViveProofs.Renderer.Objects.Managed.publicIndices"] else []) else []
  let stats := if indexed then [("inputClasses",encode paths.length)] else []
  let count := paths.foldl (fun n t => n+t.count) 0
  counted (proved (methods ++ wrappers ++ lemmas) (inputs ++ publication ++ claims) scope)
    (stats ++ [("allocationPaths",encode count),("profiles",encode ((C.Service.Profile.all.filter (!·.observe)).length))])

def storageReport (c : Rendered.ObjectStorage.Certificate p root u symbol []) (public_ : Bool) :=
  managedReport [c.primary.results] false public_

def indexReport (family : Rendered.ObjectStorage.Indexed.Family p root u sym) (public_ : Bool) :=
  managedReport family.trees true public_

def borrowedInput (q : CheckedProc) :=
  q.decl.args.any fun s => s.ty.isLoanDescriptor || (s.live && (s.ty matches .ref ..))

/-- The protected-input certificate covers one lowered worker. Calls
    between workers use the group proof. -/
def sliceLeaf (q : CheckedProc) (l : Native.Lowering) :=
  q.decl.args.any (fun a => a.ty matches .slice ..) &&
    !(l.graph.findProc? q.decl.name).any Native.ScalarC.Workers.hasCalls

/-- A local loan can span calls. To check its frame, the reader
    needs the C layout of any product stored there. -/
def objectWork (g : Checked) (root : CheckedProc) :=
  closedStorage g root || indexedStorage g root || g.procs.any fun q =>
    q.decl.args.any (·.ty.isTypedView) || q.decl.locals.any (fun s => s.ty matches .array .. | .view ..) ||
    (q.decl.locals.any (fun s => s.ty matches .ref ..) && q.decl.locals.all (fun s =>
      match s.ty with
      | .named name _ => g.records.any fun r => r.name == name && r.isCProduct
      | _ => true)) ||
    q.code.any fun ins =>
      match ins with
      | .fault | .step (.object _) .. | .step (.equalViews ..) .. => true
      | .step (.openWindow w) .. => w.series?.isNone
      | _ => false

private def plainWorker? (g : Checked) (l : Native.Lowering) (root : String)
    (unit : C.TranslationUnit) : Option Value := do
  let cert ← (Rendered.ObjectWorkers.inspect g l root unit).toOption
  return workerReport cert .plain

/-- The protected-input reader follows returned intervals at their
    actual addresses. Group workers reserve regions for incoming slices. -/
def renderedDescriptorWorker? (g : Checked) (l : Native.Lowering) (root : String)
    (product : Thunk (Result (Rendered.Emitted l))) : Option Value := do
  let q ← g.findProc? root
  guard (borrowedInput q && !(objectWork g q))
  let code ← product.get.toOption
  guard (!C.Preprocessor.Projection.sensitive code.unit)
  if q.decl.args.any (fun s => !s.live && (s.ty matches .slice .. | .ref ..)) then
    if sliceLeaf q l && (Rendered.ObjectInputs.inspect g l root code.unit).isOk then return incomingReport false
    guard (q.decl.args.any (·.ty.isByteView))
  plainWorker? g l root code.unit

def renderedObjectWorker? (g : Checked) (l : Native.Lowering) (root : String)
    (product : Thunk (Result (Rendered.Emitted l))) : Option Value := do
  let q ← g.findProc? root
  let objects := objectWork g q
  let initialized := q.decl.locals.any (·.byteLiteral.isSome)
  guard (objects || initialized)
  let emitted ← product.get.toOption
  if initialized && !C.Preprocessor.Projection.sensitive emitted.unit then
    if let some im := Native.ObjectC.Machine.Literals.inspect g root (l.toModule.symbol root) emitted.unit then
      return counted (proved ["ViveProofs.Renderer.Objects.Literals.worker", "ViveProofs.Renderer.Objects.Outcome.defined"]
        ["The named worker starts with the parsed byte literals at their checked pool positions. Each finite execution prefix agrees with the selected Reference worker on control, status, live values and the complete byte heap",
         "This certificate covers the worker. Public pointer checks and result publication require separate evidence"]
        ["Arguments have the declared representations and live backing in the external regions that follow the immutable program bytes",
         "LP64 C ABI, valid typed pointers and standard memcmp equality. The C compiler and machine execution are trusted"])
        [("blocks", encode im.proc.code.size), ("optimized", encode false)]
  guard objects
  if closedStorage g q then
    if let .ok cert := Rendered.ObjectStorage.inspect g root emitted.unit (l.toModule.symbol root) [] then
      return storageReport cert false
  if indexedStorage g q then
    if let .ok cert := Rendered.ObjectStorage.Indexed.inspect g root emitted.unit (l.toModule.symbol root) then
      return indexReport cert false
  if C.Preprocessor.Projection.sensitive emitted.unit then
    let t ← (Rendered.ObjectProfiles.prepare g l root emitted.unit).toOption
    let report ← (ObjectProfile.compare fun read mode => do
      let cert ← t.inspect read
      return workerReport cert.baseline mode).toOption
    return report
  let plain := Thunk.mk fun _ => plainWorker? g l root emitted.unit
  if sliceLeaf q l then
    if ordinaryMembers g.records q then
      if let some report := plain.get then return report
    if (Rendered.ObjectInputs.inspect g l root emitted.unit).isOk then return incomingReport false
  if (Rendered.BufferFactories.inspect g root (l.toModule.symbol root) emitted.unit).isSome then
    return factoryReport false
  plain.get

end Vive.Compiler.Coverage
