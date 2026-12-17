import Vive.Core.Foreign.Storage
import Vive.Core.Requirements.Structural
import Vive.Core.CLayout.Recursive
import Vive.Core.Native.CSignatures

namespace Vive.Core.Native

/-- The declaring package owns its product names through source imports
    and archives. Build a path only for a product with a named member or
    for an enclosing inline aggregate. Layout types are in dependency order. -/
private def Layout.memberNames (l : Layout) (p : Checked) (sources : Std.HashSet String) :
    Result (Std.HashMap Ty C.Objects.Labels) := do
  if l.products.isEmpty then return l.productLabels
  let mut productLabels : Std.HashMap Ty C.Objects.Labels := {}
  for t in l.types do
    match t with
    | .array _ elem =>
      if let some item := productLabels[elem]? then
        productLabels := productLabels.insert t (.array item)
    | .named n args =>
      let some r := l.products[n]? <|> (if productLabels.isEmpty then none else p.findRecord? n)
        | continue
      let fields := (r.fieldsAt args).toArray
      let source := sources.contains r.origin
      let names ← if r.reprC then fields.mapM fun f => do
          let (qualified,preferred) := memberLabels f.name source
          let some label := preferred <|> C.Objects.Label.read? qualified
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

def Layout.qualified (p : Checked) (roots : List Ty) (publicHosts := false) : Result Layout := do
  let l ← Layout.make p roots
  return {l with productLabels := ← l.memberNames p {}, publicHosts}

def Layout.forSlots (build : Checked → List Ty → Result Layout) (graph : Checked) :=
  build graph (graph.procs.flatMap (·.decl.slots.map (·.ty)))

def Layout.callable (embedded : Bool) :=
  Layout.forSlots (Layout.qualified (publicHosts := !embedded))

def Layout.objectSizes (l : Layout) (p : Checked) (types : List Ty) :=
  ObjectShape.layoutQuery p.records (if l.products.isEmpty then [] else types.filter l.nestedProduct)

/-- C and Rust carry the same discriminant before the union of active fields. -/
def variantTagTypes (count : Nat) : String × String :=
  if count ≤ 256 then ("uint8_t","u8") else if count ≤ 65536 then ("uint16_t","u16") else ("size_t","usize")

private def variantDeclaration (l : Layout) (t : Ty) (r : Record) (args : List Ty) (name : String) :=
  let arms := (r.casesAt args).filterMap fun (_,arm) =>
    let fields := arm.map fun (f,i) => l.ctype f.ty ++ " f" ++ toString i ++ ";"
    if fields.isEmpty then none else some ("    struct { " ++ String.intercalate " " fields ++ " };")
  let tagType := (variantTagTypes r.cases.length).1
  let union := if arms.isEmpty then "" else "\n  union {\n" ++ String.intercalate "\n" arms ++ "\n  };"
  let tag := if l.nullable.contains t then "" else tagType ++ " tag;"
  "typedef struct { " ++ tag ++ union ++ "\n} " ++ name ++ ";"

private def privateHeader (r : Record) (name decl : String) (fields : List String) :=
  let shape := if r.cases.isEmpty then [toString (r.alignment.getD 1)] else
    ["variant", toString r.cases.length] ++ r.cases.map (fun (_,count) => toString count)
  let key := recordGuard name (shape ++ fields)
  -- C++ readers use the same anonymous arm structs as the C11 worker.
  let qualifier := if r.cases.isEmpty then "" else "__extension__ "
  String.intercalate "\n" ["#ifndef " ++ key, "#define " ++ key, qualifier ++ decl, "#endif"]

/-- Products share a typedef printer. Private fields are indexed, and a
    public object also carries its checked geometry and optional projection. -/
def objectDeclaration (p : Checked) (l : Layout) (sizes : TypeQuery (ObjectShape.layoutOf p.records))
    (t : Ty) (header := false) (project := header) : Result Object.Declaration :=
  let name := l.ctype t
  let public_ := l.isPublicObject t
  let declare (text : String) : Object.Declaration :=
    if public_ || header then .named name text else {text}
  let shared (body : String) (extra : Option String) (members : Object.Members) :=
    let publicType? := if public_ && header then some ({ty := t, members, body} : Object.PublicType) else none
    let text := match extra with | none => body | some more => body.push '\n' ++ more
    {declare text with publicType?}
  let product (form : C.Objects.Declarations.Form) (fields : List C.Objects.Declarations.Field)
      (projection : Option String) : Result Object.Declaration := do
    let decl := form.declaration name (public_ || header)
    unless public_ do return declare decl
    let size ← sizes.val t
    let finish := fun (out : String) (n : Nat) => out ++ ") == " ++ toString n ++ ", \"Vive C object layout\");"
    let text := finish (decl ++ "\nstatic_assert(sizeof(" ++ name) size.size
    let mut text := finish (text ++ "\nstatic_assert(alignof(" ++ name) size.alignment
    let member := "\nstatic_assert(offsetof(" ++ name ++ ", "
    for f in fields, offset in size.offsets do text := finish (text ++ member ++ f.name) offset
    return shared text projection (.product form)
  match t with
  | .array n e => product (.array (l.ctype e) n) [] none
  | .named n args => do
    let some r := l.products[n]? <|> p.findRecord? n | throw s!"unknown type '{n}'"
    if !r.vtable.isEmpty then
      let (body,extra,members) := interfaceDeclaration p.records l name r.vtable header
      return shared body extra members
    if let some host := l.hostBinding t then
      let decl := "typedef struct { _Alignas(" ++ toString host.alignment ++ ") unsigned char bytes[" ++ toString host.size ++ "]; } " ++ name ++ ";\n" ++
        s!"_Static_assert(sizeof({name}) == {host.size} && _Alignof({name}) == {host.alignment}, \"Rust target geometry\");"
      return declare (if header then privateHeader r name decl [] else decl)
    if r.isHostOwned then throw s!"opaque host type '{n}' has no concrete fields"
    if !r.cases.isEmpty then
      let decl := variantDeclaration l t r args name
      return declare (if header then privateHeader r name decl ((r.fieldsAt args).map (l.ctype ·.ty)) else decl)
    let labels := l.labels t
    let typed := r.fieldsAt args
    let fields : List C.Objects.Declarations.Field := typed.zipIdx.map fun (f,i) =>
      ⟨l.ctype f.ty, labels.field i⟩
    let form := C.Objects.Declarations.Form.record (r.alignment.getD 1) fields
    if header && !public_ then return declare (privateHeader r name (form.typedef name) (fields.map (·.type_)))
    let projection := if project && public_ then
        HostABI.recordProjection name fields (typed.map fun f => HostABI.floatWidth f.ty)
      else none
    product form fields projection
  | _ => .error "expected a C product or array"

private def dropSignature (l : Layout) (t : Ty) (param := "p") : String :=
  "static inline void " ++ l.dropName t ++ "(" ++ l.ctype t ++ " *" ++ param ++ ")"

private def emitDrop (p : Checked) (l : Layout) (ps : List RecursiveDrop.Plan) (inert : Std.HashSet Ty) (t : Ty) : Result (String × Bool) := do
  if let some plan := ps.find? (·.ty == t) then
    return (dropSignature l t ++ " { " ++ RecursiveDrop.walkName l ++ "(" ++ toString plan.id ++ ", p); }",false)
  let record? : Option Record := match t with | .named n _ => l.products[n]? <|> p.findRecord? n | _ => none
  let param := (record?.bind (·.disposer)).elim "p" (foreignLocalPrefix ∘ StorageProvider.symbol)
  let child := fun ty place => if !inert.isEmpty && inert.contains ty then "" else l.dropAt ty place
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
          let ds := fields.reverse.map fun (f,i) => child f.ty (fun _ => "p->" ++ l.field t i)
          let body := String.intercalate " " (ds.filter (!·.isEmpty))
          if body.isEmpty then none else some (s!"case {tag}: {body} break;")
        pure (if arms.isEmpty then [] else ["switch (" ++ l.tag t "(*p)" ++ ") { " ++ String.intercalate " " arms ++ " }"])
      else
        pure <| (r.fieldsAt args).zipIdx.reverse.filterMap fun (f,i) =>
          let d := child f.ty (fun _ => "p->" ++ l.field t i)
          if d.isEmpty then none else some d
    | .array n e | .arrayPrefix n e =>
      let count := if t matches .arrayPrefix .. then "p->len" else toString n
      let d := child e (fun _ => if t matches .arrayPrefix .. then "p->f0.data[i]" else "p->data[i]")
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
  return (dropSignature l t param ++ " {\n" ++ String.intercalate "\n" (body.map ("  " ++ ·)) ++ "\n}",body.isEmpty)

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
  let candidates := l.types.filter fun t => match t with
    | .array .. | .arrayPrefix .. | .named .. | .cell _ | .buf _ | .slots _ | .compact _ =>
      (l.hostBinding t).isNone
    | _ => false
  let localTypes := l.imports?.elim candidates fun i =>
    let step := Foreign.headerStep p.records false false (RecordIndex.prepare p.records).get
    withDisposers p.records (candidates.filter (!i.stores.contains ·)) (fun _ => false) step
  withDisposers p.records localTypes fun t => (l.cProduct? t).isSome

/-- A storage descriptor has a fixed layout. Checked loans and reads
    provide their own typed results when the element layout is needed. -/
def headerTypes (p : Checked) (roots : List Ty) : Result (List Ty) := do
  let names := Analysis.NameIndex.first Record.name p.records
  let owns := embedding p.records
  let (types, _) ← Analysis.Postorder.ofRoots roots fun
    | .slots _ | .buf _ => pure []
    | t => typeDependencies p t names.get owns
  return types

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
def aliases (l : Layout) (types : List Ty) (declare : String → String → α) : List α := Id.run do
  if l.productAliases.isEmpty then return []
  let mut names := []
  for t in types do
    let exposed := l.aliasTypes t
    if exposed.isEmpty || !l.isPublicObject t then continue
    let table : Bool := match t with
      | .named n _ => (l.products[n]?).any fun r => !r.vtable.isEmpty
      | _ => false
    let source := l.productNames.val t
    for spelling in exposed do
      let target := objectName spelling
      names := declare target source :: names
      if table then
        names := declare (tableName target) (tableName source) :: names
  return names.reverse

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
    (providerIncludes : List String) (locate : Bool) (objects : List Object.Declaration := []) :
    Result (String × List TypeExtent) := do
  let roots := if l.imports?.isNone then [] else
    let addressed := Std.HashSet.ofList (l.types.filterMap fun
      | .ref t | .slots t | .buf t => some t
      | _ => none)
    l.types.filter fun t => (t matches .named .. | .array ..) && !l.isPublicObject t && addressed.contains t
  let shared : Std.HashSet Ty ← if boundary.isEmpty && roots.isEmpty then pure {}
    else Std.HashSet.ofList <$> headerTypes p (boundary ++ roots)
  -- A standalone worker and its wrapper share a type namespace. Embedded
  -- tables can name private carriers, so inline units print their own types.
  let available : Std.HashMap Ty Object.Declaration := objects.foldl (init := {}) fun m d =>
    match d.publicType? with
    | none => m
    | some obj => m.insert obj.ty {d with text := obj.body}
  let needed := if available.isEmpty then l.types else l.types.filter (!available.contains ·)
  let sizes := l.objectSizes p needed
  let declarations : List Object.Declaration ← l.types.filterMapM fun t => do
    match t with
    | .array .. | .named .. =>
      if !available.isEmpty then
        if let some d := available[t]? then return some d
      -- Residents shared by inline entries need a single C++ type.
      if shared.contains t && !l.isPublicObject t then
        let worker := {l with namePrefix := "vv_", separate := true}
        let name := worker.ctype t
        let decl := (← objectDeclaration p worker sizes t true).text
        let text := if name == l.ctype t then decl else decl ++ s!"\ntypedef {name} {l.ctype t};"
        return some {text}
      return some (← objectDeclaration p l sizes t false locate)
    | .arrayPrefix n elem =>
      return some {text := "typedef struct { " ++ l.ctype (.array n elem) ++ " f0; size_t len; } " ++ l.ctype t ++ ";"}
    | .ref e =>
      let tag := if l.recursiveDrops && Foreign.isInterface p.findRecord? e then "struct " else ""
      return some {text := "typedef const " ++ tag ++ l.ctype e ++ " *" ++ l.ctype t ++ ";"}
    | _ => return none
  let declarations := declarations ++ Object.aliases l l.types Object.Declaration.typedef
  let imports := l.linkedImports?.toList.map fun b => HostABI.cLinkage
    (b.declaration l ++ s!"extern const struct {b.symbol} {b.symbol};")
  let dropTypes := l.dropTypes p
  let prototypes := if l.recursiveDrops then dropTypes.map (fun t => dropSignature l t ++ ";") else []
  let plans ← RecursiveDrop.plans p l dropTypes
  let walk := RecursiveDrop.emit l plans
  let mut inert := {}
  let mut drops := []
  for ty in dropTypes do
    let (decl,idle) ← emitDrop p l plans inert ty
    if idle && !dropTypes.tail.isEmpty then inert := inert.insert ty
    drops := decl :: drops
  let hostDeclarations := l.hosts.map fun (_, b) => "extern void " ++ b.dropSymbol ++ "(void *);"
  -- Headers can name aligned residents, but their allocation stays in C.
  let storage := l.imports?.isNone && (!l.allocators.isEmpty || l.types.any fun
    | .cell t | .buf t | .slots t | .compact t => l.layoutAllocator t
    | _ => false)
  let allocators := if storage then l.allocatorBindings else []
  let providers := l.storageProviders
  let foreigns := if providers.isEmpty then [] else [providerDeclarations providers]
  let before := (if storage then ["#include \"host_owned_storage.h\""] else []) ++
    l.viewABI.declarations l.hostPrefix l.hostViews ++ hostDeclarations ++ RecursiveDrop.cells l plans
  let extents := if locate then Object.Declaration.extents declarations (before.foldl (fun n t => n + t.utf8ByteSize + 1) 0)
    else []
  let text := String.intercalate "\n" (before ++ declarations.map (·.text) ++
    imports ++ providerIncludes ++ foreigns ++ allocators ++ prototypes ++ walk ++ drops.reverse)
  return (text,extents)

def Layout.emit (l : Layout) (p : Checked) (boundary : List Ty := [])
    (providerIncludes : List String := []) (objects : List Object.Declaration := []) : Result String :=
  Prod.fst <$> l.emitWithTypes p boundary providerIncludes false objects


end Vive.Core.Native
