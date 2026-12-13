-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Core.IR.FieldLookup
import Vive.Core.IR.Operands

namespace Vive.Core.Effects

def Identity.project : Identity → List Nat → Identity
  | source, [] => source
  | .input n fields, more => .input n (fields ++ more)
  | _, _ => .unknown

def one (s : Identity) : Value := if s == .unknown then [] else [([],s)]

/-- A sparse overlay on a record. The most specific written field takes
    precedence over a containing value, including when its identity was lost. -/
def atPath (v : Value) (path : List Nat) : Identity := Id.run do
  if let [([],src)] := v then return src.project path
  let mut best := 0
  let mut source := Identity.unknown
  for (key,id) in v do
    if key.length ≥ best && key.isPrefixOf path then
      best := key.length
      source := id.project (path.drop best)
  return source

def select (v : Value) (path : List Nat) : Value :=
  if path.isEmpty then v else
    let more := v.filterMap fun (key,id) =>
      if key != path && path.isPrefixOf key then some (key.drop path.length,id) else none
    one (atPath v path) ++ more

def replace (v : Value) (path : List Nat) (replacement : Value) : Value :=
  if path.isEmpty then replacement else
    let prior := v.filter (!path.isPrefixOf ·.1)
    let root := atPath replacement []
    let changed := if root == atPath prior path then prior else (path,root) :: prior
    changed ++ (replacement.filterMap fun (field,id) => if field.isEmpty then none else some (path++field,id))

def common (a b : Value) : Value := Id.run do
  if a == b then return a
  -- Neither an unknown value nor two unequal whole origins can retain a known field.
  match a,b with
  | [],_ | _,[] | [([],_)],[([],_)] => return []
  | _,_ => pure ()
  let keys := ((a++b).map Prod.fst).eraseDups.mergeSort (fun x y =>
    x.length < y.length || (x.length == y.length && compare x y != .gt))
  let mut result := []
  for path in keys do
    let l := atPath a path
    let agreed := if l == atPath b path then l else Identity.unknown
    if agreed != atPath result path then result := (path,agreed) :: result
  return result

def Identity.actual (args : Array Value) (pc : Nat) : Identity → Identity
  | .input i path => atPath args[i]! path
  | .fresh sites => .fresh (pc :: sites)
  | other => other

def applyValue (args : Array Value) (pc : Nat) (v : Value) : Value :=
  let resolve (id : Identity) := match id with
    | .input i fields => select args[i]! fields
    | _ => one (id.actual args pc)
  match v with
  | [([],id)] => resolve id
  | _ =>
    let fields := v.mergeSort (fun x y => x.1.length ≤ y.1.length)
    fields.foldl (fun actual (path,id) => replace actual path (resolve id)) []

def Event.actual (args : Array Value) (pc : Nat) (e : Event) : Event :=
  {e with resource := e.resource.actual args pc, mode := e.mode.actual args pc}

def Node.rename (event : Event → Event) (pc : Nat → Nat) : Node → Node
  | .next js => .next (js.map pc)
  | .ret ok => .ret ok
  | .act e y n => .act (event e) (pc y) (pc n)
  | .call body y n => .call (pc body) (pc y) (pc n)
  | .join l r exits => .join (pc l) (pc r) (exits.map pc)

abbrev State := Array Value
abbrev Addresses := Array (Nat × List Nat)

def getPlace (addresses : Addresses) (state : State) (slot : Nat) : Value :=
  let (root,path) := addresses[slot]!
  select state[root]! path

def setPlace (addresses : Addresses) (state : State) (slot : Nat) (value : Value) : State :=
  let (root,path) := addresses[slot]!
  state.modify root fun old => replace old path value

/-- Unknown writes lose identity. Only representation-preserving operations
    establish a name for a later provider event. -/
def transfer (addresses : Addresses) (state : State) (op : Op) : State :=
  let read := getPlace addresses state
  let put := setPlace addresses
  let clear (s : State) (role : IR.Role) slot :=
    if role matches .write | .take | .clear | .update then put s slot [] else s
  let forget (op : Op) := op.foldOperands state clear fun s _ => s
  match op with
  | .set dst (.lit n) => put state dst (one (.literal n.toNat))
  | .set dst (.reg src) | .scalar dst (.copy src) => put state dst (read src)
  | .scalar dst (.project src p) | .borrow dst src p =>
    put state dst (select (read src) p.fieldsRev.reverse)
  | .move src dst => put (forget op) dst (read src)
  | .pack dst fields =>
    let value := fields.zipIdx.flatMap fun (src,i) => (read src).map fun (path,id) => (i::path,id)
    put (forget op) dst value
  | .unpack src fields =>
    fields.zipIdx.foldl (fun s (dst,i) => put s dst (select (read src) [i])) (forget op)
  | _ => forget op

def Provider.fresh (c : Provider) := c.wait == .newLock || c.wait == .open

def Provider.payload (q : Proc) (types : List Ty) (c : Provider) :=
  if ["channel.select","channel.offer"].contains c.effect then "choice" else
    (q.args.findSome? fun slot => match slot.ty.subst (q.params.zip types) with
      | .buf t => some t.spelling | _ => none).getD "word"

/-- The provider's own interaction, after accounting for any callbacks.
    A fresh resource is named on success, never by the vacant input. -/
def Provider.event (q : Proc) (types : List Ty) (c : Provider) (input : State) : Option Event :=
  c.slot.map fun i =>
    let resource := if c.fresh then Identity.fresh [] else atPath input[i]! []
    let mode := c.mode.elim (.literal 1) fun j => atPath input[j]! []
    ⟨c.effect,resource,c.wait,mode,c.payload q types⟩

def fieldNames (records : List Record) (root : Ty) (path : List Nat) : List String := Id.run do
  let mut fields := []
  let mut ty := root
  for index in path do
    let .named n ts := ty.referent | break
    let some r := records.find? (·.name == n) | break
    let some field := (r.fieldsAt ts)[index]? | break
    fields := field.name :: fields
    ty := field.ty
  return fields.reverse

def resolve (records : List Record) (args : List Slot) (permit : Permit) :
    Result (String × Nat × List Nat) := do
  let some slot := args[permit.slot]? | throw s!"no resource input in '{permit.spelling}'"
  unless slot.live do throw s!"'{permit.spelling}' must designate an incoming resource"
  let mut ty := slot.ty
  let mut fields := []
  for member in permit.fields do
    let .named name params := ty.referent | throw s!"invalid resource path '{permit.spelling}'"
    let some r := records.find? (·.name == name) | throw s!"unknown resource type '{name}'"
    let some (i,child) := r.fieldType? params member | throw s!"unknown resource field '{member}'"
    fields := i :: fields
    ty := child
  return (permit.effect,permit.slot,fields.reverse)

end Vive.Core.Effects
