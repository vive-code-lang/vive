import Vive.Values.IR

namespace Vive.Values.Native

def concreteFields (p : Checked) (t : Ty) : Result (List Field) := do
  let .named name args := t | throw "expected a concrete record instance"
  let some r := p.records.find? (·.name == name) | throw ("unknown value record: " ++ name)
  return r.fieldsAt args

/-- Collect concrete layouts, including owning stores and their element types.
    Record declarations have no recursive dependencies. -/
private partial def visitType (p : Checked) (seen : List Ty) (t : Ty) : Result (List Ty) := do
  if seen.contains t then return seen
  match t with
  | .word | .fp _ | .owner | .span | .bytes | .mutbytes => return seen ++ [t]
  | .var n => throw ("unresolved native type parameter: " ++ n)
  | .buf e | .slots e | .compact e | .ref e | .slice e => return (← visitType p seen e) ++ [t]
  | .named .. =>
    return (← (← concreteFields p t).foldlM (fun s f => visitType p s f.ty) seen) ++ [t]

structure Layout where
  types : List Ty

def Layout.make (p : Checked) (roots : List Ty) : Result Layout := do
  return ⟨← roots.foldlM (visitType p) []⟩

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
  | t@(.ref _) => "vv_ref_" ++ toString (l.types.idxOf t)
  | t => "vv_type_" ++ toString (l.types.idxOf t)

def Layout.typedCell (l : Layout) (elem : Ty) (store index : String) (readOnly : Bool := false) : String :=
  "((" ++ (if readOnly then "const " else "") ++ l.ctype elem ++ " *)" ++ store ++ ".data)[" ++ index ++ "]"

/-- Exchange record fields individually so a large temporary aggregate does not
    force a memory round trip. This lowers one checked transfer, not a loop. -/
partial def Layout.exchange (l : Layout) (p : Checked) (t : Ty) (left right : String) : Result String := do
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

private def dropName (l : Layout) (t : Ty) := "vv_drop_" ++ toString (l.types.idxOf t)

/-- A vacant source is never subsequently read, so moving only transfers the
    descriptor. Only a checked explicit drop calls one of these functions. -/
def Layout.drop (l : Layout) (t : Ty) (place : String) : String :=
  match t with
  | .word | .fp _ | .span | .bytes | .mutbytes | .ref _ | .slice _ => ""
  | .owner => "vv_owner_drop(&(" ++ place ++ "));"
  | _ => dropName l t ++ "(&(" ++ place ++ "));"

private def emitRecord (p : Checked) (l : Layout) (t : Ty) : Result String := do
  let fields := (← concreteFields p t).zipIdx.map fun (f,i) =>
    "  " ++ l.ctype f.ty ++ " f" ++ toString i ++ ";"
  return "typedef struct {\n" ++ String.intercalate "\n"
    (if fields.isEmpty then ["  unsigned char unused;"] else fields) ++ "\n} " ++ l.ctype t ++ ";"

private def emitDrop (p : Checked) (l : Layout) (t : Ty) : Result String := do
  let head := "static inline void " ++ dropName l t ++ "(" ++ l.ctype t ++ " *p)"
  let body ← match t with
    | .named .. => do
      let fields ← concreteFields p t
      pure <| fields.zipIdx.reverse.filterMap fun (f,i) =>
        let d := l.drop f.ty ("p->f" ++ toString i)
        if d.isEmpty then none else some d
    | .buf e =>
      let d := l.drop e (l.typedCell e "(*p)" "--p->len")
      pure <| (if d.isEmpty then [] else ["while (p->len) { " ++ d ++ " }"]) ++ ["vv_buffer_free(p);"]
    | .compact e =>
      let d := l.drop e (l.typedCell e "p->storage" "i")
      pure <| (if d.isEmpty then [] else
        ["for (size_t i = p->storage.len; i-- > p->read;) { " ++ d ++ " }",
         "for (size_t i = p->kept; i-- > 0;) { " ++ d ++ " }"]) ++ ["vv_buffer_free(&p->storage);"]
    | .slots e =>
      let d := l.drop e (l.typedCell e "(*p)" "i")
      pure <| (if d.isEmpty then [] else ["for (size_t i = p->cap; i-- > 0;) if (p->used[i]) { " ++ d ++ " }"]) ++
        ["vv_slots_free(p);"]
    | _ => throw "unexpected native drop type"
  return head ++ " {\n" ++ String.intercalate "\n" (body.map ("  " ++ ·)) ++ "\n}"

def Layout.emit (l : Layout) (p : Checked) : Result String := do
  let declarations ← l.types.filterMapM fun t => match t with
    | .named .. => return some (← emitRecord p l t)
    | .ref e => return some ("typedef const " ++ l.ctype e ++ " *" ++ l.ctype t ++ ";")
    | _ => return none
  -- All field and element dependencies precede their referring concrete type.
  let drops ← (l.types.filter fun t => match t with
    | .named .. | .buf _ | .slots _ | .compact _ => (t.dropParams p.records).isSome
    | _ => false).mapM (emitDrop p l)
  return String.intercalate "\n" (declarations ++ drops)

end Vive.Values.Native
