import Vive.Analysis.Indexed.Tables
import Vive.ControlFlow.Forest
import Vive.Core.CLayout.Types
import Vive.Core.IR.CaseFields

/-! Allocation-free, bounded-stack native destruction of cyclic owning stores.

A suspended store uses its data pointer for the link to its parent. Its
remaining length (or slot capacity) identifies the current element. A spare
counter records the continuation and, for compactors, which live interval
was being visited. A child descriptor stays in that element until the walk
returns. Its field offset and the saved index reconstruct the backing pointer.
The walker restores that pointer before freeing the original allocation. -/
namespace Vive.Core.Native.RecursiveDrop

inductive Kind where
  | cell | buffer | slots | compact
  deriving BEq

private def store : Ty → Option (Kind × Ty)
  | .cell e => some (.cell, e)
  | .buf e => some (.buffer, e)
  | .slots e => some (.slots, e)
  | .compact e => some (.compact, e)
  | _ => none

private def structuralRecord (p : Checked) (name : String) : Option Record :=
  (p.records.find? (·.name == name)).filter fun r => !r.isHostOwned && r.disposer.isNone

/-- Only ownership edges can introduce a recursive destructor call. -/
private def children (p : Checked) (t : Ty) : List Ty :=
  if let some (_,e) := store t then [e] else
  match t with
  | .array _ elem => [elem]
  | .named n args =>
    (structuralRecord p n).toList.flatMap fun r =>
      (r.fieldsAt args).map Field.ty
  | _ => []

private inductive Part where
  | arm (ty : Ty) (path : List String) (tag : Nat)
  | endArm
  | ordinary (ty : Ty) (path : List String)
  | descend (target : Nat) (path : List String) (route : Nat)

/-- Flatten only inline record fields. At each owning indirection we either
    suspend this traversal or call a destructor outside the ownership cycle. -/
private partial def parts (p : Checked) (l : Layout) (stores : Ty → Option Nat)
    (t : Ty) (path : List String) : Result (List Part) := do
  if let some id := stores t then return [.descend id path 0]
  if let .array n elem := t then
    if (l.drop elem "value").isEmpty then return []
    return ← (List.range n).reverse.flatMapM fun i => parts p l stores elem (path ++ [s!"data[{i}]"])
  if let .named name args := t then
    if let some r := structuralRecord p name then
      if !r.cases.isEmpty then
        let arms ← (r.casesAt args).zipIdx.mapM fun ((_,fields),tag) => do
          let actions ← fields.reverse.flatMapM fun (f,i) => parts p l stores f.ty (path ++ [l.field t i])
          return if actions.isEmpty then [] else [.arm t path tag] ++ actions ++ [.endArm]
        return arms.flatten
      let fields := (r.fieldsAt args).zipIdx.reverse
      return (← fields.mapM fun (f,i) => parts p l stores f.ty (path ++ [l.field t i])).flatten
  return if (l.drop t "value").isEmpty then [] else [.ordinary t path]

structure Plan where
  ty : Ty
  elem : Ty
  kind : Kind
  id : Nat
  firstTag : Nat
  private actions : List Part
  /-- Incoming (label, compactor phase) pairs within the ownership cycle. -/
  returns : Array (Nat × Nat)

def plans (p : Checked) (l : Layout) (dropTypes : List Ty) : Result (List Plan) := do
  if !l.recursiveDrops then return []
  let ids := Analysis.Indexed.positions l.types id
  let graph := l.types.toArray.map fun t => (children p t).filterMap (ids[·]?)
  let mut component := Array.replicate graph.size 0
  for (members,k) in (Vive.ControlFlow.components? graph).get!.zipIdx do
    for i in members do component := component.set! i k
  let stores := dropTypes.filter fun t => (store t).any fun (_,e) =>
    (ids[t]?).any fun i => (ids[e]?).any fun j => component[i]! == component[j]!
  let index := Analysis.Indexed.positions stores id
  let group := fun t => component[ids[t]!]!
  let mut returns : Array (Array (Nat × Nat)) := Array.replicate stores.length #[]
  let mut result : Array Plan := #[]
  let mut tag := 0
  for (t,id) in stores.zipIdx do
    let some (kind,elem) := store t | throw "expected an owned store"
    -- A different cycle has its own walk. This keeps return codes and
    -- storage layout independent of unrelated types in a translation unit.
    let within := fun u => (index[u]?).filter (fun _ => group u == group t)
    let mut actions := #[]
    for part in ← parts p l within elem [] do
      if let .descend target path _ := part then
        let pc := tag + actions.size
        actions := actions.push (.descend target path returns[target]!.size)
        returns := returns.modify target fun rs =>
          let rs := rs.push (pc,0)
          if kind == .compact then rs.push (pc,1) else rs
      else actions := actions.push part
    result := result.push ⟨t,elem,kind,id,tag,actions.toList,#[]⟩
    tag := tag + actions.size
  return result.toList.map fun s => {s with returns := returns[s.id]!}

/-- An initialized cell holds a non-null storage pointer. During recursive
    disposal the dead descriptor becomes a link to the suspended parent.
    Aligned links have space for a small route number. Reserve a second
    word only when this cycle has more return sites than alignment permits. -/
def cells (l : Layout) (plans : List Plan) : List String :=
  let routes := Std.HashMap.ofList (plans.map fun s => (s.ty,s.returns.size))
  l.types.filterMap fun t =>
    if !(t matches .cell _) then none else
    let n := routes.getD t 0
    let link := if n <= 1 then "" else s!" uintptr_t link[{n} <= _Alignof(void *) ? 1 : 2];"
    some ("typedef union { void *data;" ++ link ++ " } " ++ l.ctype t ++ ";")

private def fieldName (path : List String) : String :=
  String.intercalate "." path

private def elementPlace (l : Layout) (elem : Ty) (path : List String) : String :=
  let item := "((" ++ l.ctype elem ++ " *)base)[index]"
  if path.isEmpty then item else item ++ "." ++ fieldName path

private def member (l : Layout) (s : Plan) (name : String) :=
  "((" ++ l.ctype s.ty ++ " *)frame)->" ++ name

private def dataName (s : Plan) := if s.kind == .compact then "storage.data" else "data"
private def tagName (s : Plan) := match s.kind with
  | .cell => "link" | .buffer => "cap" | .slots => "len" | .compact => "storage.cap"

private def name (s : Plan) (suffix : String) := "s" ++ toString s.id ++ "_" ++ suffix

/-- The cursor still points to the active element when a child returns. Its
    actual descriptor address is inside that element in the still-live parent
    backing. Recover the original base before resuming later fields. -/
private def restore (l : Layout) (s : Plan) (path : List String) : List String :=
  let index := match s.kind with
    | .cell => "0"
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
  | .cell => ["  index = 0;"]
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
  let cell := s.kind == .cell
  let (suspend,recover) :=
    if !cell then
      (["  " ++ data ++ " = up;", "  " ++ tag ++ " = resume;"],
       ["  up = " ++ data ++ ";", "  resume = " ++ tag ++ ";"])
    else if s.returns.size ≤ 1 then
      (["  " ++ data ++ " = up;"], ["  up = " ++ data ++ ";", "  resume = 0;"])
    else
      let small := s!"{s.returns.size} <= _Alignof(void *)"
      let mask := "(_Alignof(void *) - (uintptr_t)1)"
      let link := tag ++ "[0]"
      let extra := tag ++ "[" ++ toString s.returns.size ++ " > _Alignof(void *)]"
      (["  " ++ link ++ " = (uintptr_t)up | (" ++ small ++ " ? resume : 0);",
        "  if (!(" ++ small ++ ")) " ++ extra ++ " = resume;"],
       ["  up = (void *)(" ++ link ++ " & ~" ++ mask ++ ");",
        "  resume = " ++ small ++ " ? (" ++ link ++ " & " ++ mask ++ ") : " ++ extra ++ ";"])
  let mut lines := [name s "enter" ++ ":", "  base = " ++ data ++ ";"]
  if s.kind == .slots then
    lines := lines ++ ["  if (!" ++ tag ++ ") " ++ member l s "cap" ++ " = 0;"]
  lines := lines ++ suspend ++ (if cell then [] else [name s "next" ++ ":"]) ++ nextElement l s
  for (action,i) in s.actions.zipIdx do
    match action with
    | .arm ty path active => lines := lines ++ ["  if (" ++ l.tag ty (elementPlace l s.elem path) ++ " == " ++ toString active ++ ") {"]
    | .endArm => lines := lines ++ ["  }"]
    | .ordinary t path => lines := lines ++ ["  " ++ l.drop t (elementPlace l s.elem path)]
    | .descend target path route =>
      let pc := toString (s.firstTag + i)
      lines := lines ++ ["  up = frame;", "  frame = &(" ++ elementPlace l s.elem path ++ ");",
        "  resume = " ++ toString route ++ (if s.kind == .compact then " + phase;" else ";"), "  goto s" ++ toString target ++ "_enter;",
        "resume_" ++ pc ++ ":"] ++ restore l s path
  let release := match s.kind with
    | .cell => l.cellFree s.elem "base"
    | .buffer => l.storeFree s.elem false "(vv_buffer *)frame"
    | .slots => l.storeFree s.elem true "(vv_slots *)frame"
    | .compact => l.storeFree s.elem false "&((vv_compact *)frame)->storage"
  if !cell then lines := lines ++ ["  goto " ++ name s "next" ++ ";", name s "finish" ++ ":"]
  let dispatch := s.returns.toList.zipIdx.map fun ((pc,phase),i) =>
    s!"    case {i}: phase = {phase}; goto resume_{pc};"
  return lines ++ ["  child = frame;"] ++ recover ++
    (if cell then [] else ["  " ++ data ++ " = base;"]) ++
    ["  " ++ release, "  if (!up) return;", "  frame = up;", "  switch (resume) {"] ++
    dispatch ++ ["  }", "  return;"]

def walkName (l : Layout) := l.namePrefix ++ "drop_walk"

def emit (l : Layout) (ps : List Plan) : List String := Id.run do
  if ps.isEmpty then return []
  let entries := ps.map fun s => "    case " ++ toString s.id ++ ": goto " ++ name s "enter" ++ ";"
  let lines := ["static void " ++ walkName l ++ "(size_t start, void *frame) {",
    "  void *up = NULL, *base, *child;", "  size_t index, phase, resume = 0;",
    "  switch (start) {"] ++ entries ++ ["  }", "  return;"] ++ ps.flatMap (emitStore l) ++
    ["}"]
  return [String.intercalate "\n" lines]

end Vive.Core.Native.RecursiveDrop
