-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.Aggregate
import Vive.Compiler.Correspondence.Marked.Body.Operand

/-!
# Constructing and opening owning aggregates

Before construction, each operand remains a separate duty while its
siblings are evaluated. The constructor transfers its owning operands
together into one nominal place. Opening that place installs each
active owning field before the first scalar guard. Each field refers
to its actual position in the received carrier.
-/
namespace Vive.Compiler.Correspondence.Marked.Body
open Surface (Ty TypeEnv Token Site)

private def held (key : Key) : Action Obligation := do
  let some o := (← current).pending.lookup key | missing "owner is already transferred"
  return o

/-- Guard the copyable fields before taking the group of live owners
into the product. The physical order follows the field declaration. -/
private def gather (c : Expression.Source) (site : Site) (fields : List Ty) (values : List Datum) : Action (List Atom) := do
  unless fields.length == values.length do missing "mismatched constructor fields"
  let mut moved := []
  for (ty,v) in fields.zip values do
    if physical c.types ty then
      moved := (← prepare 0 ty .take v) :: moved
    else inspect c.types site ty v
  unless (← current).canPass moved do missing "invalid owner group in constructor"
  let parts ← (fields.zip values).mapM fun (ty,v) => do
    if physical c.types ty then return [← give ty v]
    lanes c.types ty v
  return parts.flatten

def makeRecord (c : Expression.Source) (site : Site) (ty : Ty) (values : List Datum) : Action Datum := do
  if !physical c.types ty then return ← record c.types ty values
  let names := (c.types.fields ty).toList.map Prod.snd
  let fields ← gather c site names values
  receive c site.key ty (.product fields)

def makeVariant (c : Expression.Source) (site : Site) (ty : Ty) (tag : Nat) (values : List Datum) : Action Datum := do
  if !physical c.types ty then return ← variant c.types ty tag values
  let some (name,decl) := (c.types.alternatives ty)[tag]? | missing "missing case declaration"
  let pos ← readResult (ordinal c.types (← current).records ty name)
  let fields ← gather c site decl.toList values
  receive c site.key ty (.injected pos fields)

private def copies (types : TypeEnv) (raw : Atom) (offset : Nat) (ty : Ty) : Action Datum := do
  decode types ty ((List.range' offset (← width types ty)).map (raw.member ·))

def State.installFields (s : State) (xs : List (Token × Obligation)) :=
  xs.foldl (fun state (name,v) =>
    let id := name.toSite.key
    { state.bind name (.owner id) with pending := (id,v) :: state.pending }) s

/-- Immediately after opening an aggregate, the live stack starts with
all its owning fields in reverse declaration order, including when the
first copyable field fails its guard. -/
theorem State.installed (s : State) (xs : List (Token × Obligation)) :
    (s.installFields xs).pending = (xs.map (fun (n,v) => (n.toSite.key,v))).reverse ++ s.pending := by
  induction xs generalizing s with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨n,v⟩ := pair
    change (State.installFields _ tail).pending = _
    rw [ih]
    simp

private def openFields (c : Expression.Source) (names : Array Token) (raw : Atom) (base : Nat)
    (fields : List Ty) : Action Unit := do
  unless names.size == fields.length do missing "mismatched binding arity"
  let bindings := names.toList.zip (locations c.types base fields)
  let state ← current
  let owners := bindings.filterMap fun (name,slot,ty) =>
    if physical c.types ty then some (name,obligation c state.records ty (raw.member slot)) else none
  if owners.any (fun (n,_) => n.text == "_") then missing "a wildcard discards an owner"
  let keys := owners.map fun (n,_) => n.toSite.key
  unless decide keys.Nodup && keys.all (fun k => (state.pending.lookup k).isNone) do missing "duplicate acquisition"
  changeState (·.installFields owners)
  for (name,slot,ty) in bindings do
    unless physical c.types ty do
      let v ← copies c.types raw slot ty
      inspect c.types name.toSite ty v
      if name.text != "_" then bindName name v

def unpackRecord (c : Expression.Source) (names : Array Token) (value : Datum) : Action Unit := do
  if let .packed ty xs := value then
    let fields := (c.types.fields ty).toList.map Prod.snd
    unless c.types.isRecord ty && names.size == fields.length do missing "mismatched binding arity"
    let values ← unpack c.types fields xs
    for (name,v) in names.toList.zip values do
      if name.text != "_" then bindName name v
    return
  let .owner key := value | missing "requires a live owning record"
  let ty := (← held key).ty
  unless c.types.isRecord ty do missing "requires a nominal record"
  openFields c names (← give ty value) 0 ((c.types.fields ty).toList.map Prod.snd)

def matchOwner (c : Expression.Source) (name : String) (args : Array Token) (key : Key) : Action Bool := do
  let o ← held key
  let pos ← readResult (ordinal c.types (← current).records o.ty name)
  unless ← test (Test.tag o.owner pos) do return false
  let some (_,fields) := (c.types.alternatives o.ty).find? (·.1 == name) | missing s!"unknown case '{name}'"
  openFields c args (← give o.ty (.owner key)) 1 fields.toList
  return true

/-- Opening the active case consumes a stored sum on either path.
    An ignored payload still goes through the ordinary field checks. -/
def refutableOwner (c : Expression.Source) (tag : Token) (names : Array Token) (key : Key) : Action Bool := do
  for (name,fields) in c.types.alternatives (← held key).ty do
    let selected := name == tag.tagName
    let bindings := if selected then names else Array.replicate fields.size {tag with text := "_"}
    if ← matchOwner c name bindings key then return selected
  missing "missing owning alternative"

/-- Propagation opens a represented helper Result at its use site.
The owning payload is received before any subsequent computation. -/
def active (c : Expression.Source) (site : Site) (cause : Cause) (v : Datum) : Action Datum := do
  let .owner key := v | return ← activeCopy c site cause v
  let o ← held key
  let .result good bad := o.ty | missing "expected a nominal Result"
  let tag ← readResult (ordinal c.types (← current).records o.ty "Ok")
  let ok ← test (Test.tag o.owner tag)
  if !ok then
    let err ← readResult (ordinal c.types (← current).records o.ty "Err")
    unless ← test (Test.tag o.owner err) do missing "unknown Result tag"
  let ty := if ok then good else bad
  let raw ← give o.ty v
  let result ← if physical c.types ty then receive c site.key ty (raw.member 1) else do
    let payload ← copies c.types raw 1 ty
    inspect c.types site ty payload
    pure payload
  activeResult c site cause (.result ok result)

def member (types : TypeEnv) (name : Token) (value : Datum) : Action Datum := do
  let .owner key := value | return ← field types name.text value
  let o ← held key
  let fields := (types.fields o.ty).toList
  let slots := (fields.map Prod.fst).zip (locations types 0 (fields.map Prod.snd))
  let some (offset,ty) := slots.lookup name.text | missing s!"missing field '{name.text}'"
  if physical types ty then missing "use unpack for an owning field"
  let v ← copies types o.owner offset ty
  let fields := (List.range' offset (← width types ty)).map fun i => Atom.reference (o.owner.member i)
  retire (fields ++ [.reference o.owner])
  inspect types name.toSite ty v
  return v

end Vive.Compiler.Correspondence.Marked.Body
