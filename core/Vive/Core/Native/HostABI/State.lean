-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.HostABI.Adapters
import Vive.Core.IR.ExitMasks
import Vive.Analysis.Unique

/-! A checked package owns one disposer per storage type. A shared
    handle observes that identity without binding or retiring the owner. -/
namespace Vive.Core.Native.HostABI

def stateSlots (d : Proc) :=
  d.args.zipIdx.filter fun (s,_) => s.live && isState s.ty

/-- Count a store type once per host, even if several formals use it. -/
def storeTypes (d : Proc) : List Ty :=
  Analysis.unique ((stateSlots d).map (·.1.ty.referent))

/-- Name public buffer elements in inline headers and opaque handles otherwise. -/
def bufferElements (records : List Record) (stores : List Ty) (exposed : Bool) :=
  let elements := Analysis.unique (stores.filterMap fun | .buf elem => some elem | _ => none)
  let plain := ObjectShape.plainQuery records elements
  elements.filter fun t => plain.val t == exposed

def opaqueDeclarations (l : Layout) (elements : List Ty) : List Object.Declaration :=
  elements.map fun t => .named ("vv_buf_" ++ bufferLabel t) (wrappedDeclarations [opaqueAlias l t])

def stateParameter (hidden : Std.HashSet Ty) (ty : Ty) (i : Nat) : Parameter :=
  let cv := if ty matches .ref _ then "const " else ""
  let c := cv ++ stateCarrier ty ++ " *"
  match ty.referent with
  | .buf elem =>
    let owner := bufferOwner elem (!hidden.contains (.buf elem))
    .wrapped c (cv ++ owner) s!"x{i}"
  | _ => .pointer c s!"x{i}"

/-- Stores often share their resident types. Walk each dependency once
    on success. Diagnose a refusal in formal order. -/
def checkStates (graph : Checked) (entry : Proc) (states : List (Slot × Nat)) (byValue : Bool) : Result Unit :=
  if !states.tail.isEmpty && (group states).isOk then .ok ()
  else states.forM fun s => group [s]
where
  group (slots : List (Slot × Nat)) : Result Unit := do
    if byValue then throw "a state export requires the status ABI"
    let retained := entry.withExitMasks slots.length fun yes no =>
      slots.all fun (s,_) => yes s.name && no s.name
    let roots := slots.map (·.1.ty.referent)
    let dispose := ParamStep.children (Ty.dropStep graph.records)
    unless retained && (Analysis.Reachable.extendFromRoots roots dispose {}).isOk do
      throw "a state export must return its disposable storage on both ordinary exits"
    if (← reachableTypes graph roots).any Ty.isBorrowed then
      throw "persistent state cannot contain a call-scoped borrow"

def storageAddress (ty : Ty) (name : String) : String :=
  "&" ++ name ++ "->" ++ if ty.referent matches .buf _ then "buffer" else "slots"

def refusedState (l : Layout) (ty : Ty) (name : String) :=
  s!"{name}->failed || ({name}->drop && {name}->drop != {l.dropName ty.referent})"

def stateArgument (ty : Ty) (i : Nat) (byValue : Bool) : String :=
  if (ty matches .ref _) && !byValue then s!"&r{i}" else storageAddress ty s!"x{i}"

/-- Reject the whole call before changing a binding. On a worker fault
    unwinding has already released each live owner. -/
structure StateBinding where
  prepare : List String := []
  take : List String := []
  retire : List String := []

def stateBinding (l : Layout) (states : List (Slot × Nat)) (values : List Nat)
    (mayFault : Bool) (part := BoundPart.whole) (retired : Array String := #[]) : StateBinding := Id.run do
  let mut checks := #[]
  let mut bind := #[]
  let mut invalid := retired
  let mut changed := #[]
  for (s,i) in states do
    let shared := s.ty matches .ref _
    if part != .execute then
      let drop := l.dropName s.ty.referent
      let wrong := s!"x{i}->drop != {drop}"
      let refused := refusedState l s.ty s!"x{i}"
      checks := checks.push s!"  if ({refused}) return false;"
      if part == .dispatch then
        changed := changed.push (if shared then refused else s!"x{i}->failed || {wrong}")
      unless shared do bind := bind.push s!"  x{i}->drop = {drop};"
    if part != .dispatch then
      if shared && !values.contains i then
        let address := storageAddress s.ty s!"x{i}"
        bind := bind.push s!"  {l.ctype s.ty} r{i} = {address};"
      if !shared && mayFault then
        let empty := if s.ty matches .slots _ then "{NULL, NULL, 0, 0}" else "{NULL, 0, 0}"
        invalid := invalid.push (s!"    *x{i} = VV_LITERAL({stateCarrier s.ty})" ++ "{" ++ empty ++ ", NULL, true};")
  let init := checks.toList ++ bind.toList
  -- Live handles can change between calls. Only skip the stores if all
  -- edited handles already have the right disposer and every handle is valid.
  if !bind.isEmpty && part == .dispatch then
    let test := String.intercalate " || " changed.toList
    return { prepare := ["  if (" ++ test ++ ") {"] ++ init.map ("  " ++ ·) ++ ["  }"] }
  if invalid.isEmpty then return { prepare := init }
  return { prepare := init, retire := ["  if (state_status < 0) {"] ++ invalid.toList ++ ["  }"] }

end Vive.Core.Native.HostABI
