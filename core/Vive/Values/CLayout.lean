import Vive.Values.IR

namespace Vive.Values.Native

def concreteFields (p : Checked) (t : Ty) : Result (List Field) := do
  let .named name args := t | throw "expected a concrete record instance"
  let some r := p.records.find? (·.name == name) | throw ("unknown value record: " ++ name)
  if r.isHostOwned then throw s!"opaque host type '{name}' has no concrete fields"
  return r.fieldsAt args

private def typeDependencies (p : Checked) (t : Ty) : Result (List Ty) := do
  match t with
  | .word | .fp _ | .owner | .span | .bytes | .mutbytes => return []
  | .var n => throw ("unresolved native type parameter: " ++ n)
  | .buf e | .slots e | .compact e | .ref e | .slice e => return [e]
  | .named name args =>
    let some record := p.records.find? (·.name == name) | throw s!"unknown record '{name}'"
    if record.isHostOwned then
      unless record.hostBinding.isSome do throw s!"opaque host type '{name}' needs an explicit host grant"
      return []
    let fields := record.fieldsAt args
    if fields.any (fun f => f.ty.embedsHostOwned p.records) then
      throw s!"{t.spelling}: first host profile rejects inline opaque record fields"
    return fields.map (·.ty)

private structure TypeOrder where
  types : List Ty := []
  cyclic : Bool := false

/-- Postorder preserves the layout numbers of acyclic programs. An active type
    already has a visit in progress and will be emitted once by that visit. -/
private partial def visitType (dependencies : Ty → Result (List Ty)) (active : List Ty)
    (order : TypeOrder) (t : Ty) : Result TypeOrder := do
  if order.types.contains t then return order
  if active.contains t then return { order with cyclic := true }
  let order ← (← dependencies t).foldlM (visitType dependencies (t :: active)) order
  return { order with types := order.types ++ [t] }

structure Layout where
  types : List Ty
  hosts : List (Ty × HostOwnedBinding) := []
  namePrefix : String := "vv_"
  recursiveDrops : Bool := false

def Layout.make (p : Checked) (roots : List Ty) : Result Layout := do
  let order ← roots.foldlM (visitType (typeDependencies p) []) {}
  let mut types := order.types
  if order.cyclic then
    -- Store descriptors have a fixed C type. A record's inline fields and
    -- a typed reference's C typedef still have to precede their user.
    let declarations ← types.foldlM (visitType (fun t => match t with
      | .named .. | .ref _ => typeDependencies p t
      | _ => pure []) []) {}
    if declarations.cyclic then throw "recursive inline native layout"
    types := declarations.types
  let hosts := types.filterMap fun t => (t.hostOwnedBinding p.records).map fun binding => (t, binding)
  return { types, hosts, recursiveDrops := order.cyclic }

def Layout.hostBinding (l : Layout) (t : Ty) : Option HostOwnedBinding :=
  (l.hosts.find? fun pair => pair.1 == t).map Prod.snd

def Layout.ctype (l : Layout) : Ty → String
  | .fp .binary32 => "uint32_t"
  | .word | .fp .binary64 => "uint64_t"
  | .owner => "vv_owner"
  | .span => "vv_span"
  | .slice _ => "vv_slice"
  | .bytes => "vv_bytes"
  | .mutbytes => "vv_mutbytes"
  | .buf _ => "vv_buffer"
  | .compact _ => "vv_compact"
  | .slots _ => "vv_slots"
  | t@(.ref _) => l.namePrefix ++ "ref_" ++ toString (l.types.idxOf t)
  | t => l.namePrefix ++ "type_" ++ toString (l.types.idxOf t)

def Layout.typedCell (l : Layout) (elem : Ty) (store index : String) (readOnly : Bool := false) : String :=
  "((" ++ (if readOnly then "const " else "") ++ l.ctype elem ++ " *)" ++ store ++ ".data)[" ++ index ++ "]"

/-- Only opaque values need a byte transfer. Source/destination vacancy is
    already checked; this operation never interprets T's possibly uninitialized padding. -/
def Layout.transfer (l : Layout) (t : Ty) (dst src : String) : String :=
  if (l.hostBinding t).isSome then
    "memcpy(&(" ++ dst ++ "), &(" ++ src ++ "), sizeof(" ++ l.ctype t ++ "));"
  else dst ++ " = " ++ src ++ ";"

def Layout.storeArgs (l : Layout) (elem : Ty) : String :=
  ", sizeof(" ++ l.ctype elem ++ ")" ++
    (if (l.hostBinding elem).isSome then ", _Alignof(" ++ l.ctype elem ++ ")" else "")

def Layout.storeFunction (l : Layout) (elem : Ty) (operation : String) : String :=
  (if (l.hostBinding elem).isSome then "vv_host_" else "vv_") ++ operation

def Layout.storeFree (l : Layout) (elem : Ty) (indexed : Bool) (place : String) : String :=
  l.storeFunction elem (if indexed then "slots_free" else "buffer_free") ++ "(" ++ place ++
    (if (l.hostBinding elem).isSome then l.storeArgs elem else "") ++ ");"

/-- Exchange record fields individually so a large temporary aggregate does not
    force a memory round trip. This lowers one checked transfer, not a loop. -/
partial def Layout.exchange (l : Layout) (p : Checked) (t : Ty) (left right : String) : Result String := do
  if (l.hostBinding t).isSome then
    return "if (&(" ++ left ++ ") != &(" ++ right ++ ")) { " ++ l.ctype t ++ " old; " ++
      l.transfer t "old" left ++ " " ++ l.transfer t left right ++ " " ++ l.transfer t right "old" ++ " }"
  let scalar := fun ty x y =>
    "{ " ++ ty ++ " old = " ++ x ++ "; " ++ x ++ " = " ++ y ++ "; " ++ y ++ " = old; }"
  let fields := fun (members : List (String × String)) =>
    String.intercalate " " <| members.map fun (name, ty) =>
      scalar ty ("(" ++ left ++ ")." ++ name) ("(" ++ right ++ ")." ++ name)
  match t with
  | .named .. =>
    let fields ← (← concreteFields p t).zipIdx.mapM fun (f,i) =>
      l.exchange p f.ty ("(" ++ left ++ ").f" ++ toString i) ("(" ++ right ++ ").f" ++ toString i)
    return String.intercalate " " fields
  | .owner => return fields [("data", "uint64_t *"), ("len", "size_t")]
  | .buf _ => return fields [("data", "void *"), ("len", "size_t"), ("cap", "size_t")]
  | .slots _ => return fields [("data", "void *"), ("used", "unsigned char *"), ("len", "size_t"), ("cap", "size_t")]
  | .span => return fields [("data", "const uint64_t *"), ("len", "size_t")]
  | .bytes => return fields [("data", "const uint8_t *"), ("len", "size_t")]
  | .mutbytes => return fields [("data", "uint8_t *"), ("len", "size_t")]
  | .slice _ => return fields [("data", "const void *"), ("len", "size_t")]
  | .compact elem =>
    let storage ← l.exchange p (.buf elem) ("(" ++ left ++ ").storage") ("(" ++ right ++ ").storage")
    return storage ++ " " ++ fields [("kept", "size_t"), ("read", "size_t")]
  | _ =>
    return scalar (l.ctype t) left right

private def dropName (l : Layout) (t : Ty) := l.namePrefix ++ "drop_" ++ toString (l.types.idxOf t)

/-- A vacant source is never subsequently read, so moving only transfers the
    descriptor. Only a checked explicit drop calls one of these functions. -/
def Layout.drop (l : Layout) (t : Ty) (place : String) : String :=
  if let some host := l.hostBinding t then host.dropSymbol ++ "(&(" ++ place ++ "));" else
  match t with
  | .word | .fp _ | .span | .bytes | .mutbytes | .ref _ | .slice _ => ""
  | .owner => "vv_owner_drop(&(" ++ place ++ "));"
  | _ => dropName l t ++ "(&(" ++ place ++ "));"

private def emitRecord (p : Checked) (l : Layout) (t : Ty) : Result String := do
  if let some host := l.hostBinding t then
    let name := l.ctype t
    return "typedef struct { _Alignas(" ++ toString host.alignment ++ ") unsigned char bytes[" ++ toString host.size ++ "]; } " ++ name ++ ";\n" ++
      s!"_Static_assert(sizeof({name}) == {host.size} && _Alignof({name}) == {host.alignment}, \"Rust target geometry\");"
  let fields := (← concreteFields p t).zipIdx.map fun (f,i) =>
    "  " ++ l.ctype f.ty ++ " f" ++ toString i ++ ";"
  return "typedef struct {\n" ++ String.intercalate "\n"
    (if fields.isEmpty then ["  unsigned char unused;"] else fields) ++ "\n} " ++ l.ctype t ++ ";"

private def dropSignature (l : Layout) (t : Ty) : String :=
  "static inline void " ++ dropName l t ++ "(" ++ l.ctype t ++ " *p)"

private def emitDrop (p : Checked) (l : Layout) (t : Ty) : Result String := do
  let body ← match t with
    | .named .. => do
      let fields ← concreteFields p t
      pure <| fields.zipIdx.reverse.filterMap fun (f,i) =>
        let d := l.drop f.ty ("p->f" ++ toString i)
        if d.isEmpty then none else some d
    | .buf e =>
      let d := l.drop e (l.typedCell e "(*p)" "--p->len")
      pure <| (if d.isEmpty then [] else ["while (p->len) { " ++ d ++ " }"]) ++ [l.storeFree e false "p"]
    | .compact e =>
      let d := l.drop e (l.typedCell e "p->storage" "i")
      pure <| (if d.isEmpty then [] else
        ["for (size_t i = p->storage.len; i-- > p->read;) { " ++ d ++ " }",
         "for (size_t i = p->kept; i-- > 0;) { " ++ d ++ " }"]) ++ [l.storeFree e false "&p->storage"]
    | .slots e =>
      let d := l.drop e (l.typedCell e "(*p)" "i")
      pure <| (if d.isEmpty then [] else ["if (p->len) { for (size_t i = p->cap; i-- > 0;) if (p->used[i]) { " ++ d ++ " } }"]) ++
        [l.storeFree e true "p"]
    | _ => throw "unexpected native drop type"
  return dropSignature l t ++ " {\n" ++ String.intercalate "\n" (body.map ("  " ++ ·)) ++ "\n}"

def Layout.emit (l : Layout) (p : Checked) : Result String := do
  let declarations ← l.types.filterMapM fun t => match t with
    | .named .. => return some (← emitRecord p l t)
    | .ref e => return some ("typedef const " ++ l.ctype e ++ " *" ++ l.ctype t ++ ";")
    | _ => return none
  let dropTypes := l.types.filter fun t => match t with
    | .named .. | .buf _ | .slots _ | .compact _ => (t.dropParams p.records).isSome && (l.hostBinding t).isNone
    | _ => false
  let prototypes := if l.recursiveDrops then dropTypes.map (fun t => dropSignature l t ++ ";") else []
  let drops ← dropTypes.mapM (emitDrop p l)
  let hostDeclarations := l.hosts.map fun (_, b) => "extern void " ++ b.dropSymbol ++ "(void *);"
  return String.intercalate "\n" ((if l.hosts.isEmpty then [] else ["#include \"host_owned_storage.h\""]) ++
    hostDeclarations ++ declarations ++ prototypes ++ drops)

end Vive.Values.Native
