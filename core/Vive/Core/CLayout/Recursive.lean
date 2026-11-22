import Vive.ControlFlow
import Vive.Core.CLayout.Types

/-! Allocation-free, bounded-stack native destruction of cyclic owning stores.

A suspended store uses its data pointer for the link to its parent. Its
remaining length (or slot capacity) identifies the current element. A spare
counter records the continuation and, for compactors, which live interval
was being visited. A child descriptor stays in that element until the walk
returns. Its field offset and the saved index reconstruct the backing pointer.
The walker restores that pointer before freeing the original allocation. -/
namespace Vive.Core.Native.RecursiveDrop

inductive Kind where
  | buffer | slots | compact
  deriving BEq

private def store : Ty → Option (Kind × Ty)
  | .buf e => some (.buffer, e)
  | .slots e => some (.slots, e)
  | .compact e => some (.compact, e)
  | _ => none

/-- Only ownership edges can introduce a recursive destructor call. -/
private def children (p : Checked) (t : Ty) : List Ty :=
  if let some (_,e) := store t then [e] else
  match t with
  | .array _ elem => [elem]
  | .named n args =>
    ((p.records.find? (·.name == n)).toList.filter (!·.isHostOwned)).flatMap fun r =>
      (r.fieldsAt args).map Field.ty
  | _ => []

private inductive Part where
  | arm (path : List String) (tag : Nat)
  | endArm
  | ordinary (ty : Ty) (path : List String)
  | descend (target : Nat) (path : List String)

/-- Flatten only inline record fields. At each owning indirection we either
    suspend this traversal or call a destructor outside the ownership cycle. -/
private partial def parts (p : Checked) (l : Layout) (stores : List Ty)
    (t : Ty) (path : List String) : Result (List Part) := do
  if let some id := stores.idxOf? t then return [.descend id path]
  if let .array n elem := t then
    if (l.drop elem "value").isEmpty then return []
    return ← (List.range n).reverse.flatMapM fun i => parts p l stores elem (path ++ [s!"data[{i}]"])
  if let .named name args := t then
    if (l.hostBinding t).isNone then
      if let some r := (p.records.find? (·.name == name)).filter (!·.cases.isEmpty) then
        let arms ← r.cases.zipIdx.mapM fun (_,tag) => do
          let actions ← (r.caseFields args tag).reverse.flatMapM fun (f,i) => parts p l stores f.ty (path ++ [s!"f{i}"])
          return if actions.isEmpty then [] else [.arm path tag] ++ actions ++ [.endArm]
        return arms.flatten
      let fields := (← concreteFields p t).zipIdx.reverse
      return (← fields.mapM fun (f,i) => parts p l stores f.ty (path ++ [s!"f{i}"])).flatten
  return if (l.drop t "value").isEmpty then [] else [.ordinary t path]

structure Plan where
  ty : Ty
  elem : Ty
  kind : Kind
  id : Nat
  firstTag : Nat
  private actions : List Part

def plans (p : Checked) (l : Layout) (dropTypes : List Ty) : Result (List Plan) := do
  if !l.recursiveDrops then return []
  let ids := Std.HashMap.ofList l.types.zipIdx
  let graph := l.types.toArray.map fun t => (children p t).filterMap (ids[·]?)
  let mut component := Array.replicate graph.size 0
  for (members,k) in (Vive.ControlFlow.components? graph).get!.zipIdx do
    for i in members do component := component.set! i k
  let stores := dropTypes.filter fun t => (store t).any fun (_,e) =>
    (ids[t]?).any fun i => (ids[e]?).any fun j => component[i]! == component[j]!
  let mut result := []
  let mut tag := 1
  for (t,id) in stores.zipIdx do
    let some (kind,elem) := store t | throw "expected an owned store"
    let actions ← parts p l stores elem []
    result := ⟨t,elem,kind,id,tag,actions⟩ :: result
    tag := tag + actions.length
  return result.reverse

private def fieldName (path : List String) : String :=
  String.intercalate "." path

private def elementPlace (l : Layout) (elem : Ty) (path : List String) : String :=
  let item := "((" ++ l.ctype elem ++ " *)base)[index]"
  if path.isEmpty then item else item ++ "." ++ fieldName path

private def member (l : Layout) (s : Plan) (name : String) :=
  "((" ++ l.ctype s.ty ++ " *)frame)->" ++ name

private def dataName (s : Plan) := if s.kind == .compact then "storage.data" else "data"
private def tagName (s : Plan) := match s.kind with
  | .buffer => "cap" | .slots => "len" | .compact => "storage.cap"

private def name (s : Plan) (suffix : String) := "s" ++ toString s.id ++ "_" ++ suffix

/-- The cursor still points to the active element when a child returns. Its
    actual descriptor address is inside that element in the still-live parent
    backing. Recover the original base before resuming later fields. -/
private def restore (l : Layout) (s : Plan) (path : List String) : List String :=
  let index := match s.kind with
    | .buffer => member l s "len"
    | .slots => member l s "cap"
    | .compact => "(phase ? " ++ member l s "kept" ++ " : " ++ member l s "storage.len" ++ ")"
  let elem := l.ctype s.elem
  let address := if path.isEmpty then "child" else
    "((unsigned char *)child - offsetof(" ++ elem ++ ", " ++ fieldName path ++ "))"
  ["  index = " ++ index ++ ";", "  base = ((" ++ elem ++ " *)" ++ address ++ ") - index;"]

private def nextElement (l : Layout) (s : Plan) : List String :=
  let exhausted := "goto " ++ name s "finish" ++ ";"
  match s.kind with
  | .buffer =>
    let len := member l s "len"
    ["  if (!" ++ len ++ ") " ++ exhausted, "  index = --" ++ len ++ ";", "  phase = 0;"]
  | .slots =>
    let cap := member l s "cap"
    ["  while (" ++ cap ++ " && !" ++ member l s "used" ++ "[" ++ cap ++ " - 1]) --" ++ cap ++ ";",
     "  if (!" ++ cap ++ ") " ++ exhausted, "  index = --" ++ cap ++ ";", "  phase = 0;"]
  | .compact =>
    let len := member l s "storage.len"
    let kept := member l s "kept"
    ["  if (" ++ len ++ " > " ++ member l s "read" ++ ") { index = --" ++ len ++ "; phase = 0; }",
     "  else if (" ++ kept ++ ") { index = --" ++ kept ++ "; phase = 1; }", "  else " ++ exhausted]

private def emitStore (l : Layout) (s : Plan) : List String := Id.run do
  let data := member l s (dataName s)
  let tag := member l s (tagName s)
  let mut lines := [name s "enter" ++ ":", "  base = " ++ data ++ ";", "  " ++ data ++ " = up;"]
  if s.kind == .slots then
    lines := lines ++ ["  if (!" ++ tag ++ ") " ++ member l s "cap" ++ " = 0;"]
  lines := lines ++ ["  " ++ tag ++ " = resume;", name s "next" ++ ":"] ++ nextElement l s
  for (action,i) in s.actions.zipIdx do
    match action with
    | .arm path active => lines := lines ++ ["  if (" ++ elementPlace l s.elem path ++ ".tag == " ++ toString active ++ ") {"]
    | .endArm => lines := lines ++ ["  }"]
    | .ordinary t path => lines := lines ++ ["  " ++ l.drop t (elementPlace l s.elem path)]
    | .descend target path =>
      let pc := toString (s.firstTag + i)
      lines := lines ++ ["  up = frame;", "  frame = &(" ++ elementPlace l s.elem path ++ ");",
        "  resume = " ++ pc ++ " * (size_t)2 + phase;", "  goto s" ++ toString target ++ "_enter;",
        "resume_" ++ pc ++ ":"] ++ restore l s path
  let release := match s.kind with
    | .buffer => l.storeFree s.elem false "(vv_buffer *)frame"
    | .slots => l.storeFree s.elem true "(vv_slots *)frame"
    | .compact => l.storeFree s.elem false "&((vv_compact *)frame)->storage"
  return lines ++ ["  goto " ++ name s "next" ++ ";", name s "finish" ++ ":",
    "  child = frame;", "  up = " ++ data ++ ";", "  resume = " ++ tag ++ ";",
    "  " ++ data ++ " = base;", "  " ++ release, "  if (!up) return;", "  frame = up;", "  goto restore;"]

def walkName (l : Layout) := l.namePrefix ++ "drop_walk"

def emit (l : Layout) (ps : List Plan) : List String := Id.run do
  if ps.isEmpty then return []
  let entries := ps.map fun s => "    case " ++ toString s.id ++ ": goto " ++ name s "enter" ++ ";"
  let resumes := ps.flatMap fun s => s.actions.zipIdx.filterMap fun (action,i) =>
    match action with
    | .descend .. => let pc := toString (s.firstTag+i); some ("    case " ++ pc ++ ": goto resume_" ++ pc ++ ";")
    | _ => none
  let lines := ["static void " ++ walkName l ++ "(size_t start, void *frame) {",
    "  void *up = NULL, *base, *child;", "  size_t index, phase, resume = 0;",
    "  switch (start) {"] ++ entries ++ ["  }", "  return;"] ++ ps.flatMap (emitStore l) ++
    ["restore:", "  phase = resume % 2;", "  switch (resume / 2) {"] ++ resumes ++ ["  }", "}"]
  return [String.intercalate "\n" lines]

end Vive.Core.Native.RecursiveDrop
