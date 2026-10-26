import Vive.Values.IR

namespace Vive.Values.Native

def lookupRecord (p : Checked) (name : String) : Result Record := do
  let some r := p.records.find? (·.name == name) | throw ("unknown value record: " ++ name)
  return r

/-- Close over the named record fields and concrete buffer elements stored
    by the reachable procedures. -/
private partial def visitType (p : Checked) (seen : List Ty) (t : Ty) : Result (List Ty) := do
  if seen.contains t then return seen
  let next := seen ++ [t]
  match t with
  | .word | .owner => return next
  | .var n => throw ("unresolved native type parameter: " ++ n)
  | .buf e => visitType p next e
  | .named n => (← lookupRecord p n).fields.foldlM (fun s f => visitType p s f.ty) next

structure Layout where
  types : List Ty

def Layout.make (p : Checked) (roots : List Ty) : Result Layout := do
  return ⟨← roots.foldlM (visitType p) []⟩

def Layout.ctype (l : Layout) : Ty → String
  | .word => "uint64_t"
  | .owner => "vv_owner"
  | .buf _ => "vv_buffer"
  | t => "vv_type_" ++ toString (l.types.idxOf t)

private def dropName (l : Layout) (t : Ty) := "vv_drop_" ++ toString (l.types.idxOf t)

/-- A vacant source is never subsequently read, so moving only transfers the
descriptor. Only a checked explicit drop calls one of these functions. -/
def Layout.drop (l : Layout) (t : Ty) (place : String) : String :=
  match t with
  | .word => ""
  | .owner => "vv_owner_drop(&(" ++ place ++ "));"
  | _ => dropName l t ++ "(&(" ++ place ++ "));"

private def emitRecord (l : Layout) (r : Record) : String :=
  let fields := r.fields.zipIdx.map fun (f,i) => "  " ++ l.ctype f.ty ++ " f" ++ toString i ++ ";"
  let name := l.ctype (.named r.name)
  "typedef struct {\n" ++ String.intercalate "\n"
    (if fields.isEmpty then ["  unsigned char unused;"] else fields) ++ "\n} " ++ name ++ ";"

private def emitDrop (p : Checked) (l : Layout) (t : Ty) : Result String := do
  let head := "static inline void " ++ dropName l t ++ "(" ++ l.ctype t ++ " *p)"
  let body ← match t with
    | .named n => do
      let r ← lookupRecord p n
      pure <| r.fields.zipIdx.reverse.filterMap fun (f,i) =>
        let d := l.drop f.ty ("p->f" ++ toString i)
        if d.isEmpty then none else some d
    | .buf e =>
      let d := l.drop e ("((" ++ l.ctype e ++ " *)p->data)[--p->len]")
      pure <| (if d.isEmpty then [] else ["while (p->len) { " ++ d ++ " }"]) ++ ["vv_buffer_free(p);"]
    | _ => throw "unexpected native drop type"
  return head ++ " {\n" ++ String.intercalate "\n" (body.map ("  " ++ ·)) ++ "\n}"

def Layout.emit (l : Layout) (p : Checked) : Result String := do
  let names := l.types.filterMap fun | .named n => some n | _ => none
  -- Checked records are already in inline dependency order.
  let records := (p.records.filter fun r => names.contains r.name).map (emitRecord l)
  let composite := l.types.filter fun | .named _ | .buf _ => true | _ => false
  let decls := composite.map fun t =>
    "static inline void " ++ dropName l t ++ "(" ++ l.ctype t ++ " *);"
  let drops ← composite.mapM (emitDrop p l)
  return String.intercalate "\n" (records ++ decls ++ drops)

end Vive.Values.Native
