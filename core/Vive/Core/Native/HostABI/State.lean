-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CLayout.Types
import Vive.Core.IR.Object
import Vive.Core.Native.HostABI.Adapters

/-! A checked package owns one disposer per storage type. A shared
    handle observes that identity without binding or retiring the owner. -/
namespace Vive.Core.Native.HostABI

def isState (ty : Ty) := ty.referent matches .slots _ | .buf _

def stateSlots (d : Proc) :=
  d.args.zipIdx.filter fun (s,_) => s.live && isState s.ty

def stateCarrier (ty : Ty) :=
  if ty.referent matches .buf _ then "vv_buffer_state" else "vv_slot_state"

/-- Only unrestricted C objects may be edited through a host span.
    All other buffer residents stay behind the typed storage handle. -/
def exposedElement (records : List Record) (elem : Ty) : Bool :=
  (ObjectShape.ofType records elem).toOption.any ObjectShape.plain

private def bufferLabel (elem : Ty) := Naming.exposed (Naming.typeLabel elem)

def opaqueDeclarations (elements : List Ty) : List String :=
  if elements.isEmpty then [] else
  let aliases := elements.map fun e =>
    let tag := bufferLabel e
    s!"using vv_buf_{tag} = ::vive::opaque_buffer<struct vv_resident_{tag}>;"
  ["#if defined(VIVE_CPP_SPANS) && defined(__cplusplus) && __cplusplus >= 202002L\n" ++
   "extern \"C++\" {\n#include \"vive_borrowed.h\"\n" ++ String.intercalate "\n" aliases ++ "\n}\n#endif"]

def stateParameter (l : Layout) (hidden : Std.HashSet Ty) (ty : Ty) (i : Nat) : Parameter :=
  let cv := if ty matches .ref _ then "const " else ""
  let c := cv ++ stateCarrier ty ++ " *"
  match ty.referent with
  | .buf elem =>
    let owner := if hidden.contains (.buf elem) then "vv_buf_" ++ bufferLabel elem
      else s!"::vive::buffer<{l.ctype elem}>"
    .wrapped c (cv ++ owner) s!"x{i}"
  | _ => .pointer c s!"x{i}"

def checkState (graph : Checked) (entry : Proc) (s : Slot) (byValue : Bool) : Result Unit := do
  if byValue then throw "a state export requires the status ABI"
  let storage := s.ty.referent
  unless entry.liveOnExit true s && entry.liveOnExit false s && (storage.dropParams graph.records).isSome do
    throw "a state export must return its disposable storage on both ordinary exits"
  if (← reachableTypes graph [storage]).any Ty.isBorrowed then
    throw "persistent state cannot contain a call-scoped borrow"

private def storageAddress (ty : Ty) (i : Nat) : String :=
  s!"&x{i}->" ++ if ty.referent matches .buf _ then "buffer" else "slots"

def stateArgument (ty : Ty) (i : Nat) (byValue : Bool) : String :=
  if (ty matches .ref _) && !byValue then s!"&r{i}" else storageAddress ty i

/-- Reject the whole call before changing a binding. On a worker fault
    unwinding has already released each live owner. -/
structure StateBinding where
  prepare : List String := []
  retire : List String := []

def stateBinding (l : Layout) (states : List (Slot × Nat)) (values : List Nat)
    (mayFault : Bool) (part := BoundPart.whole) : StateBinding := Id.run do
  let mut checks := #[]
  let mut bind := #[]
  let mut invalid := #[]
  let mut changed := #[]
  for (s,i) in states do
    let shared := s.ty matches .ref _
    if part != .execute then
      let drop := l.dropName s.ty.referent
      let wrong := s!"x{i}->drop != {drop}"
      let refused := s!"x{i}->failed || (x{i}->drop && {wrong})"
      checks := checks.push s!"  if ({refused}) return false;"
      if part == .dispatch then
        changed := changed.push (if shared then refused else s!"x{i}->failed || {wrong}")
      unless shared do bind := bind.push s!"  x{i}->drop = {drop};"
    if part != .dispatch then
      if shared && !values.contains i then
        bind := bind.push s!"  {l.ctype s.ty} r{i} = {storageAddress s.ty i};"
      if !shared && mayFault then
        let empty := if s.ty matches .slots _ then "{NULL, NULL, 0, 0}" else "{NULL, 0, 0}"
        invalid := invalid.push (s!"    *x{i} = VV_LITERAL({stateCarrier s.ty})" ++ "{" ++ empty ++ ", NULL, true};")
  let init := checks.toList ++ bind.toList
  -- Live handles can change between calls. Only skip the stores if all
  -- edited handles already have the right disposer and every handle is valid.
  if !bind.isEmpty && part == .dispatch then
    let test := String.intercalate " || " changed.toList
    return ⟨["  if (" ++ test ++ ") {"] ++ init.map ("  " ++ ·) ++ ["  }"], []⟩
  if invalid.isEmpty then return ⟨init,[]⟩
  return ⟨"  int state_status;" :: init, ["  if (state_status < 0) {"] ++ invalid.toList ++ ["  }"]⟩

end Vive.Core.Native.HostABI
