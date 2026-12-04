import Vive.Core.Requirements.Structural
import Vive.Core.CLayout.Recursive
import Vive.Core.Native.CSignatures

namespace Vive.Core.Native

/-- Share exact declarations between the translation unit and its C header.
    Field indices are the native worker's names. C clients also get stable
    source member names under the field_ prefix. -/
def objectDeclaration (p : Checked) (l : Layout) (t : Ty) : Result String := do
  let name := l.ctype t
  let decl ← match t with
    | .array n e => pure ("typedef struct { " ++ l.ctype e ++ s!" data[{n}]; " ++ "} " ++ name ++ ";")
    | .named n args => do
      let some r := p.records.find? (·.name == n) | throw s!"unknown product {n}"
      if !r.vtable.isEmpty then return interfaceDeclaration name r.vtable
      let fields := (r.fieldsAt args).zipIdx.map fun (f,i) =>
        let ty := l.ctype f.ty
        let label := if Identifier.valid f.name then f.name else Identifier.component f.name
        "  union { " ++ ty ++ s!" f{i}; {ty} field_{label}; " ++ "};"
      let align := r.alignment.elim "" (fun a => s!"__attribute__((aligned({a}))) ")
      pure ("typedef struct " ++ align ++ "{\n" ++ String.intercalate "\n"
        (if fields.isEmpty then ["  unsigned char unused;"] else fields) ++ "\n} " ++ name ++ ";")
    | _ => throw "expected a C product or array"
  unless l.isPublicObject t do return decl
  let shape ← ObjectShape.ofType p.records t
  let size := shape.layout
  let guardName := "VV_OBJECT_" ++ name
  let checks (assertion alignment : String) : List String :=
    ([s!"sizeof({name}) == {size.size}", s!"{alignment}({name}) == {size.alignment}"] ++
      (size.offsets.zipIdx.map fun ((offset,i) : Nat × Nat) => s!"offsetof({name}, f{i}) == {offset}")).map
      fun test => s!"{assertion}({test}, \"Vive C object layout\");"
  return String.intercalate "\n" (["#ifndef " ++ guardName, "#define " ++ guardName, decl, "#endif"] ++
    ["#ifdef __cplusplus"] ++ checks "static_assert" "alignof" ++
    ["#else"] ++ checks "_Static_assert" "_Alignof" ++ ["#endif"])

private def emitRecord (p : Checked) (l : Layout) (t : Ty) : Result String := do
  if let some host := l.hostBinding t then
    let name := l.ctype t
    return "typedef struct { _Alignas(" ++ toString host.alignment ++ ") unsigned char bytes[" ++ toString host.size ++ "]; } " ++ name ++ ";\n" ++
      s!"_Static_assert(sizeof({name}) == {host.size} && _Alignof({name}) == {host.alignment}, \"Rust target geometry\");"
  let .named n args := t | throw "expected nominal type"
  let some record := p.records.find? (·.name == n) | throw s!"unknown type '{n}'"
  if record.reprC || !record.vtable.isEmpty then return ← objectDeclaration p l t
  if !record.cases.isEmpty then
    let arms := record.cases.zipIdx.filterMap fun (_,tag) =>
      let fields := (record.caseFields args tag).map fun (f,i) => l.ctype f.ty ++ " f" ++ toString i ++ ";"
      if fields.isEmpty then none else some ("    struct { " ++ String.intercalate " " fields ++ " };")
    let tagType := if record.cases.length ≤ 256 then "uint8_t" else if record.cases.length ≤ 65536 then "uint16_t" else "size_t"
    let union := if arms.isEmpty then "" else "\n  union {\n" ++ String.intercalate "\n" arms ++ "\n  };"
    let header := if l.nullable.contains t then "" else tagType ++ " tag;"
    return "typedef struct { " ++ header ++ union ++ "\n} " ++ l.ctype t ++ ";"
  let fields := (← concreteFields p t).zipIdx.map fun (f,i) =>
    "  " ++ l.ctype f.ty ++ " f" ++ toString i ++ ";"
  let align := record.alignment.elim "" (fun a => s!"__attribute__((aligned({a}))) ")
  return "typedef struct " ++ align ++ "{\n" ++ String.intercalate "\n"
    (if fields.isEmpty then ["  unsigned char unused;"] else fields) ++ "\n} " ++ l.ctype t ++ ";"

private def dropSignature (l : Layout) (t : Ty) : String :=
  "static inline void " ++ l.dropName t ++ "(" ++ l.ctype t ++ " *p)"

private def emitDrop (p : Checked) (l : Layout) (ps : List RecursiveDrop.Plan) (t : Ty) : Result String := do
  if let some plan := ps.find? (·.ty == t) then
    return dropSignature l t ++ " { " ++ RecursiveDrop.walkName l ++ "(" ++ toString plan.id ++ ", p); }"
  let body ← match t with
    | .named n args => do
      let some r := p.records.find? (·.name == n) | throw s!"unknown type '{n}'"
      if !r.cases.isEmpty then
        let arms := r.cases.zipIdx.filterMap fun (_,tag) =>
          let ds := (r.caseFields args tag).reverse.map fun (f,i) => l.drop f.ty ("p->f" ++ toString i)
          let body := String.intercalate " " (ds.filter (!·.isEmpty))
          if body.isEmpty then none else some (s!"case {tag}: {body} break;")
        pure (if arms.isEmpty then [] else ["switch (" ++ l.tag t "(*p)" ++ ") { " ++ String.intercalate " " arms ++ " }"])
      else
        let fields ← concreteFields p t
        pure <| fields.zipIdx.reverse.filterMap fun (f,i) =>
          let d := l.drop f.ty ("p->f" ++ toString i)
          if d.isEmpty then none else some d
    | .array n e =>
      let d := l.drop e "p->data[i]"
      pure (if d.isEmpty then [] else [s!"for (size_t i = {n}; i-- > 0;) " ++ "{ " ++ d ++ " }"])
    | .cell e => pure [l.drop e (l.typedCell e "(*p)" "0"), l.cellFree e "p->data"]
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
      let live := if l.runStores.contains e then "vv_slots_has_runs(p, i)" else "p->used[i]"
      pure <| (if d.isEmpty then [] else ["if (p->len) { for (size_t i = p->cap; i-- > 0;) if (" ++ live ++ ") { " ++ d ++ " } }"]) ++
        [l.storeFree e true "p"]
    | _ => throw "unexpected native drop type"
  return dropSignature l t ++ " {\n" ++ String.intercalate "\n" (body.map ("  " ++ ·)) ++ "\n}"

/-- Recursive destruction borrows the descriptor's counters for its walk.
    It restores the original allocation pointer, which is all release needs. -/
private def Layout.allocatorBindings (l : Layout) : List String :=
  (l.allocators.map Prod.snd).eraseDups.flatMap fun a =>
    let pool := l.allocatorName a
    let v := if a.release.startsWith "p" then "q" else "p"
    [s!"static inline void {pool}_release(void *{v}, size_t {v}n, size_t {v}a) " ++
      "{ " ++ s!"(void){v}n; (void){v}a; {a.release}({v}); " ++ "}",
     s!"static const vv_storage_allocator {pool} = " ++ "{" ++ a.allocate ++ ", " ++ pool ++ "_release};"]

/-- The types for which this layout emits named destructor helpers. -/
def Layout.dropTypes (l : Layout) (p : Checked) :=
  l.types.filter fun t => match t with
    | .array .. | .named .. | .cell _ | .buf _ | .slots _ | .compact _ => (t.dropParams p.records).isSome && (l.hostBinding t).isNone
    | _ => false

def Layout.emit (l : Layout) (p : Checked) : Result String := do
  let declarations ← l.types.filterMapM fun t => match t with
    | .array .. => return some (← objectDeclaration p l t)
    | .named .. => return some (← emitRecord p l t)
    | .ref e => return some ("typedef const " ++ l.ctype e ++ " *" ++ l.ctype t ++ ";")
    | _ => return none
  let dropTypes := l.dropTypes p
  let prototypes := if l.recursiveDrops then dropTypes.map (fun t => dropSignature l t ++ ";") else []
  let plans ← RecursiveDrop.plans p l dropTypes
  let walk := RecursiveDrop.emit l plans
  let drops ← dropTypes.mapM (emitDrop p l plans)
  let hostDeclarations := l.hosts.map fun (_, b) => "extern void " ++ b.dropSymbol ++ "(void *);"
  let storage := !l.allocators.isEmpty || l.types.any fun
    | .cell t | .buf t | .slots t | .compact t => l.layoutAllocator t
    | _ => false
  return String.intercalate "\n" ((if storage then ["#include \"host_owned_storage.h\""] else []) ++
    (l.storageProviders.map fun (name,provider) => foreignPrototype name provider) ++ l.allocatorBindings ++
    l.viewABI.declarations l.namePrefix l.hostViews ++ hostDeclarations ++ RecursiveDrop.cells l plans ++ declarations ++ prototypes ++ walk ++ drops)

end Vive.Core.Native
