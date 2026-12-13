import Vive.Core.Foreign.Storage
import Vive.C.Objects.Form
import Vive.Core.Requirements.Structural
import Vive.Core.CLayout.Recursive
import Vive.Core.Native.CSignatures

namespace Vive.Core.Native

/-- Keep source names disjoint from the object's qualified and generated
    names. The existing C component escape handles punctuation. A numeric
    prefix also escapes double underscores reserved by C++. -/
def memberLabel (s : String) (source : Bool) : String :=
  let qualified := "field_" ++ Naming.exposed s
  let numbered := s.startsWith "f" && s != "f" && (s.toSubstring.drop 1).all Char.isDigit
  if (qualified.splitOn "__").length > 1 then
    "field_0" ++ String.join (s.toList.map fun c => "x" ++ String.mk (Nat.toDigits 16 c.toNat))
  else if source && cppMember s && C.Scalar.Lexer.identifier s && s.any Char.isLower && !s.startsWith "field_" &&
      !s.startsWith "vv_" && !s.startsWith "VV_" && !s.startsWith "VIVE_" && !s.endsWith "_t" &&
      !numbered && !["typeof", "typeof_unqual", "linux", "unix", "errno", "stdin", "stdout", "stderr"].contains s then s
  else qualified

/-- The declaring package owns its product names through source imports
    and archives. Build a path only for a product with a named member or
    for an enclosing inline aggregate. Layout types are in dependency order. -/
private def Layout.memberNames (l : Layout) (p : Checked) (sources : Std.HashSet String) :
    Result (Std.HashMap Ty C.Objects.Labels) := do
  if l.products.isEmpty || (sources.isEmpty && !l.productLabels.isEmpty) then return l.productLabels
  let mut productLabels : Std.HashMap Ty C.Objects.Labels := {}
  for t in l.types do
    match t with
    | .array _ elem =>
      if let some item := productLabels[elem]? then
        productLabels := productLabels.insert t (.array item)
    | .named n args =>
      let some r := l.products[n]? <|> (if productLabels.isEmpty then none else findDecl? p.records Record.name n)
        | continue
      let fields := (r.fieldsAt args).toArray
      let source := sources.contains r.origin
      let names ← if r.reprC then fields.mapM fun f => do
          let some label := C.Objects.Label.read? (memberLabel f.name source)
            | throw s!"invalid C member for {f.name}"
          return label
        else pure #[]
      let labels := C.Objects.Labels.aggregate names (fields.map fun f => productLabels.getD f.ty .indexed)
      if !labels.isIndexed then productLabels := productLabels.insert t labels
    | _ => pure ()
  return productLabels

def Layout.withMembers (l : Layout) (p : Checked) (sources : Std.HashSet String)
    (productAliases : Std.HashMap String (List String)) : Result Layout := do
  return {l with productLabels := ← l.memberNames p sources, productAliases}

def Layout.qualified (p : Checked) (roots : List Ty) : Result Layout := do
  let l ← Layout.make p roots
  return {l with productLabels := ← l.memberNames p {}}

private def Layout.cProduct? (l : Layout) : Ty → Option Record
  | .array _ e => l.cProduct? e
  | .named n _ => (l.products[n]?).filter (·.reprC)
  | _ => none

def Layout.objectSizes (l : Layout) (p : Checked) (types : List Ty) :=
  ObjectShape.layoutQuery p.records <| types.filter fun t =>
    (l.cProduct? t).any fun r => (t matches .array ..) || r.fields.any (!·.ty.isScalar)

/-- Share exact declarations between the translation unit and its C header. -/
def objectDeclaration (p : Checked) (l : Layout) (sizes : TypeQuery (ObjectShape.layoutOf p.records))
    (t : Ty) (header := false) : Result String := do
  let name := l.ctype t
  let public_ := l.isPublicObject t
  let render (f : C.Objects.Declarations.Form) := f.declaration name public_
  let (decl, projection) ← match t with
    | .array n e => pure (render (.array (l.ctype e) n), none)
    | .named n args => do
      let some r := l.products[n]? | throw s!"unknown product {n}"
      if !r.vtable.isEmpty then return interfaceDeclaration p.records l name r.vtable header
      let labels := l.labels t
      let typed := r.fieldsAt args
      let fields : List C.Objects.Declarations.Field := typed.zipIdx.map fun (f,i) =>
        ⟨l.ctype f.ty, labels.field i⟩
      let projection := if header && public_ then
          HostABI.recordProjection name fields (typed.map fun f => HostABI.floatWidth f.ty)
        else none
      pure (render (.record (r.alignment.getD 1) fields), projection)
    | _ => throw "expected a C product or array"
  unless public_ do return decl
  let size ← sizes.val t
  let checks :=
    ([s!"sizeof({name}) == {size.size}", s!"alignof({name}) == {size.alignment}"] ++
      (size.offsets.zipIdx.map fun ((offset,i) : Nat × Nat) => s!"offsetof({name}, {l.field t i}) == {offset}")).map
      fun test => s!"static_assert({test}, \"Vive C object layout\");"
  return String.intercalate "\n" (decl :: checks ++ projection.toList)

/-- C and Rust carry the same discriminant before the union of active fields. -/
def variantTagTypes (count : Nat) : String × String :=
  if count ≤ 256 then ("uint8_t","u8") else if count ≤ 65536 then ("uint16_t","u16") else ("size_t","usize")

private def emitRecord (p : Checked) (l : Layout) (t : Ty) (header := false)
    (sizes : TypeQuery (ObjectShape.layoutOf p.records) := ⟨_,rfl⟩) : Result String := do
  if let some host := l.hostBinding t then
    let name := l.ctype t
    return "typedef struct { _Alignas(" ++ toString host.alignment ++ ") unsigned char bytes[" ++ toString host.size ++ "]; } " ++ name ++ ";\n" ++
      s!"_Static_assert(sizeof({name}) == {host.size} && _Alignof({name}) == {host.alignment}, \"Rust target geometry\");"
  let .named n args := t | throw "expected nominal type"
  if let some record := l.products[n]? then
    return ← objectDeclaration p l sizes t (header && record.vtable.isEmpty)
  let some record := findDecl? p.records Record.name n | throw s!"unknown type '{n}'"
  if !record.cases.isEmpty then
    let arms := (record.casesAt args).filterMap fun (_,arm) =>
      let fields := arm.map fun (f,i) => l.ctype f.ty ++ " f" ++ toString i ++ ";"
      if fields.isEmpty then none else some ("    struct { " ++ String.intercalate " " fields ++ " };")
    let tagType := (variantTagTypes record.cases.length).1
    let union := if arms.isEmpty then "" else "\n  union {\n" ++ String.intercalate "\n" arms ++ "\n  };"
    let header := if l.nullable.contains t then "" else tagType ++ " tag;"
    return "typedef struct { " ++ header ++ union ++ "\n} " ++ l.ctype t ++ ";"
  let fields := (← concreteFields p t).zipIdx.map fun (f,i) =>
    "  " ++ l.ctype f.ty ++ " f" ++ toString i ++ ";"
  let align := record.alignment.elim "" (fun a => s!"__attribute__((aligned({a}))) ")
  return "typedef struct " ++ align ++ "{\n" ++ String.intercalate "\n"
    (if fields.isEmpty then ["  unsigned char unused;"] else fields) ++ "\n} " ++ l.ctype t ++ ";"

private def dropSignature (l : Layout) (t : Ty) (param := "p") : String :=
  "static inline void " ++ l.dropName t ++ "(" ++ l.ctype t ++ " *" ++ param ++ ")"

private def emitDrop (p : Checked) (l : Layout) (ps : List RecursiveDrop.Plan) (t : Ty) : Result String := do
  if let some plan := ps.find? (·.ty == t) then
    return dropSignature l t ++ " { " ++ RecursiveDrop.walkName l ++ "(" ++ toString plan.id ++ ", p); }"
  let record? : Option Record := match t with | .named n _ => p.records.find? (·.name == n) | _ => none
  let param := (record?.bind (·.disposer)).elim "p" (foreignLocalPrefix ∘ StorageProvider.symbol)
  let body ← match t with
    | .named n args => do
      let some r := record? | throw s!"unknown type '{n}'"
      if let some symbol := r.disposer then
        if !l.separate && (StorageProvider.worker? symbol).isSome then
          throw s!"'{r.name}': dispose via requires a native package"
        let args := (List.range r.fields.length).map fun i => param ++ "->" ++ l.field t i
        pure [StorageProvider.symbol symbol ++ "(" ++ String.intercalate ", " args ++ ");"]
      -- Checked C products contain only scalars, arrays and other C products.
      else if r.reprC then pure []
      else if !r.cases.isEmpty then
        let arms := (r.casesAt args).zipIdx.filterMap fun ((_,fields),tag) =>
          let ds := fields.reverse.map fun (f,i) => l.drop f.ty ("p->" ++ l.field t i)
          let body := String.intercalate " " (ds.filter (!·.isEmpty))
          if body.isEmpty then none else some (s!"case {tag}: {body} break;")
        pure (if arms.isEmpty then [] else ["switch (" ++ l.tag t "(*p)" ++ ") { " ++ String.intercalate " " arms ++ " }"])
      else
        pure <| (r.fieldsAt args).zipIdx.reverse.filterMap fun (f,i) =>
          let d := l.drop f.ty ("p->" ++ l.field t i)
          if d.isEmpty then none else some d
    | .array n e | .arrayPrefix n e =>
      let count := if t matches .arrayPrefix .. then "p->len" else toString n
      let d := l.drop e (if t matches .arrayPrefix .. then "p->f0.data[i]" else "p->data[i]")
      pure (if d.isEmpty then [] else [s!"for (size_t i = {count}; i-- > 0;) " ++ "{ " ++ d ++ " }"])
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
  return dropSignature l t param ++ " {\n" ++ String.intercalate "\n" (body.map ("  " ++ ·)) ++ "\n}"

/-- Recursive destruction borrows the descriptor's counters for its walk.
    It restores the original allocation pointer, which is all release needs. -/
private def Layout.allocatorBindings (l : Layout) : List String :=
  (l.allocators.map Prod.snd).eraseDups.flatMap fun a =>
    let pool := l.allocatorName a
    let v := if a.release.startsWith "p" then "q" else "p"
    [s!"static inline void {pool}_release(void *{v}, size_t {v}n, size_t {v}a) " ++
      "{ " ++ s!"(void){v}n; (void){v}a; {a.release}({v}); " ++ "}",
     s!"static const vv_storage_allocator {pool} = " ++ "{" ++ a.allocate ++ ", " ++ pool ++ "_release};"]

/-- A header can use the descriptor layout without calling a linked worker
    or disposer. Only a table with entries needs a declaration and definition. -/
def Layout.linkedImports? (l : Layout) :=
  l.imports?.filter fun b => !b.stores.isEmpty || !b.workers.isEmpty

/-- The types for which this layout emits named destructor helpers. -/
def Layout.dropTypes (l : Layout) (p : Checked) :=
  l.types.filter fun t => match t with
    | .array .. | .arrayPrefix .. | .named .. | .cell _ | .buf _ | .slots _ | .compact _ =>
      l.imports?.all (fun i => !i.stores.contains t && Foreign.headerValue p.records t) &&
        ((l.cProduct? t).isSome || (t.dropParams p.records).isSome) && (l.hostBinding t).isNone
    | _ => false

/-- A storage descriptor has a fixed layout. Checked loans and reads
    provide their own typed results when the element layout is needed. -/
def headerTypes (p : Checked) (roots : List Ty) : Result (List Ty) := do
  let (types, _) ← Analysis.Postorder.ofRoots roots fun
    | .slots _ | .buf _ => pure []
    | t => typeDependencies p t
  return types

/-- A resident accessed through a shared pointer must have the same C++ type
    in every inline entry. Reuse the compiled worker's declaration and give
    each entry an alias. Dependencies precede their enclosing product. -/
def headerProduct (p : Checked) (l : Layout) (t : Ty) : Result String := do
  let worker := {l with namePrefix := "vv_", separate := true}
  let name := worker.ctype t
  let decl ← match t with
    | .array n elem =>
      pure ((C.Objects.Declarations.Form.array (worker.ctype elem) n).declaration name true)
    | .named n args => do
      let some record := p.records.find? (·.name == n) | throw s!"unknown type '{n}'"
      let fields := (record.fieldsAt args).map fun f => worker.ctype f.ty
      let shape := if record.cases.isEmpty then [toString (record.alignment.getD 1)] else
        ["variant", toString record.cases.length] ++ record.cases.map (fun (_,count) => toString count)
      let key := recordGuard name (shape ++ fields)
      -- C++ readers use the same anonymous arm structs as the C11 worker.
      let qualifier := if record.cases.isEmpty then "" else "__extension__ "
      pure (String.intercalate "\n" ["#ifndef " ++ key, "#define " ++ key, qualifier ++ (← emitRecord p worker t), "#endif"])
    | _ => throw "expected a private product"
  return if name == l.ctype t then decl else decl ++ s!"\ntypedef {name} {l.ctype t};"

def HeaderImports.declaration (b : HeaderImports) (l : Layout) :=
  let drops := b.stores.zipIdx.map fun (ty,i) =>
    let storage := l.ctype ty
    s!"  void (*drop{i})({storage} *);"
  let workers := b.workers.map fun (name,n) => s!"  int (*call_{name})({workerParams n});"
  "struct vive_row;\nstruct " ++ b.symbol ++ " {\n" ++ String.intercalate "\n" (drops ++ workers) ++ "\n};\n"

/-- Byte range of a named declaration outside any entry-specific guard.
    Later entries can reuse an identical declaration. -/
structure TypeExtent where
  name : String
  start : Nat
  stop : Nat
  aliasOf : Option String := none

def TypeExtent.shift (e : TypeExtent) (offset : Nat) : TypeExtent :=
  {e with start := offset + e.start, stop := offset + e.stop}

namespace Object

/-- Keep the nominal C type shared across modules. Each public spelling
    gives a typedef and, for an open interface, a name for its method table. -/
def aliasNames (p : Checked) (l : Layout) (types : List Ty) : List (String × String) :=
  if l.productAliases.isEmpty then [] else types.flatMap fun t => Id.run do
    let exposed := l.aliasTypes t
    if exposed.isEmpty || !l.isPublicObject t then return []
    let source := objectName t
    let dynamic := Foreign.isInterface p.records t
    return exposed.flatMap fun alias =>
      let target := objectName alias
      (target,source) :: (if dynamic then [(target ++ "_vtable",source ++ "_vtable")] else [])

def aliases (p : Checked) (l : Layout) (types : List Ty) : List Declaration :=
  (aliasNames p l types).map fun (name,target) => .typedef name target

/-- Declarations are separated by one newline. Only the bytes written
    by the public object writer participate in sharing. -/
def Declaration.extents (ds : List Declaration) (offset : Nat) : List TypeExtent := Id.run do
  let mut pos := offset
  let mut ranges := []
  for d in ds do
    let stop := pos + d.text.utf8ByteSize
    if let some name := d.name then ranges := ⟨name,pos,stop,d.aliasOf⟩ :: ranges
    pos := stop + 1
  return ranges.reverse

end Object

def Layout.emitWithTypes (l : Layout) (p : Checked) (boundary : List Ty)
    (providerIncludes : List String) (locate : Bool) : Result (String × List TypeExtent) := do
  let roots := if l.imports?.isNone then [] else
    let addressed := Std.HashSet.ofList (l.types.filterMap fun
      | .ref t | .slots t | .buf t => some t
      | _ => none)
    l.types.filter fun t => (t matches .named .. | .array ..) && !l.isPublicObject t && addressed.contains t
  let shared := Std.HashSet.ofList (← headerTypes p (boundary ++ roots))
  let declare (t : Ty) (text : String) : Object.Declaration :=
    if locate && l.isPublicObject t then .named (objectName t) text else {text}
  let sizes := l.objectSizes p l.types
  let declarations : List Object.Declaration ← l.types.filterMapM fun t => do
    if shared.contains t && !l.isPublicObject t && (t matches .named .. | .array ..) then
      return some {text := ← headerProduct p l t}
    match t with
    | .array .. => return some (declare t (← objectDeclaration p l sizes t))
    | .arrayPrefix n elem =>
      return some {text := "typedef struct { " ++ l.ctype (.array n elem) ++ " f0; size_t len; } " ++ l.ctype t ++ ";"}
    | .named .. => return some (declare t (← emitRecord p l t locate sizes))
    | .ref e =>
      let tag := if l.recursiveDrops && Foreign.isInterface p.records e then "struct " else ""
      return some {text := "typedef const " ++ tag ++ l.ctype e ++ " *" ++ l.ctype t ++ ";"}
    | _ => return none
  let declarations := declarations ++ Object.aliases p l l.types
  let imports := l.linkedImports?.toList.map fun b => HostABI.cLinkage
    (b.declaration l ++ s!"extern const struct {b.symbol} {b.symbol};")
  let dropTypes := l.dropTypes p
  let prototypes := if l.recursiveDrops then dropTypes.map (fun t => dropSignature l t ++ ";") else []
  let plans ← RecursiveDrop.plans p l dropTypes
  let walk := RecursiveDrop.emit l plans
  let drops ← dropTypes.mapM (emitDrop p l plans)
  let hostDeclarations := l.hosts.map fun (_, b) => "extern void " ++ b.dropSymbol ++ "(void *);"
  -- Headers can name aligned residents, but their allocation stays in C.
  let storage := l.imports?.isNone && (!l.allocators.isEmpty || l.types.any fun
    | .cell t | .buf t | .slots t | .compact t => l.layoutAllocator t
    | _ => false)
  let allocators := if storage then l.allocatorBindings else []
  let providers := l.storageProviders
  let foreigns := if providers.isEmpty then [] else [providerDeclarations providers]
  let before := (if storage then ["#include \"host_owned_storage.h\""] else []) ++
    l.viewABI.declarations l.namePrefix l.hostViews ++ hostDeclarations ++ RecursiveDrop.cells l plans
  let extents := if locate then Object.Declaration.extents declarations (before.foldl (fun n t => n + t.utf8ByteSize + 1) 0)
    else []
  let text := String.intercalate "\n" (before ++ declarations.map (·.text) ++
    imports ++ providerIncludes ++ foreigns ++ allocators ++ prototypes ++ walk ++ drops)
  return (text,extents)

def Layout.emit (l : Layout) (p : Checked) (boundary : List Ty := [])
    (providerIncludes : List String := []) : Result String :=
  Prod.fst <$> l.emitWithTypes p boundary providerIncludes false


end Vive.Core.Native
