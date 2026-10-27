import Vive.Values.Syntax

/-! Specialize the Vive key library and derive concrete record traversal.
    Every resulting body uses ordinary instructions and the usual checker. -/
namespace Vive.Values.Keys

inductive Kind where
  | seed | finish | fold | hash | foldRef | hashRef | equal | compare | compareRef | equalRef
  deriving BEq, Repr

def Kind.ofRef : RefRelation → Kind
  | .compare => .compareRef
  | .equal => .equalRef

private abbrev Block := String × List (List String)

private def slot (name : String) (ty : Ty) (live := false) : Slot :=
  { name, ty, live }

private def procedure (name origin : String) (args locals : List Slot)
    (returns : List String) (blocks : List Block) : Proc := Id.run do
  let mut body : Array Line := #[]
  let mut labels := []
  for (label, lines) in blocks do
    labels := labels ++ [(label, body.size)]
    for words in lines do
      body := body.push {
        location := s!"{name}:{body.size + 1}", words,
        resolvedCall := if words.head? == some "call" then some [] else none }
  return { name, params := [], args, locals, yes := returns, no := returns,
           labels, body, location := name, origin }

private def call (callee : String) (args : List String) (failure : String) : List String :=
  ["call", callee] ++ args ++ ["else", failure]

private def library : Result Program :=
  parseProgram [("std/structural_keys.vive", include_str "../../std/structural_keys.vive")]

private def template (library : Program) (which : String) : Result Proc :=
  (library.procs.find? (·.name == which)).elim
    (.error s!"missing structural key template '{which}'") .ok

private def specialize (source : Proc) (kind : Kind) (ty : Ty) (origin : String)
    (name : Kind → Ty → String) : Proc :=
  { source with
    name := name kind ty
    origin := origin
    isPrivate := false }

private def record (records : List Record) (ty : Ty) (ordered := false) : Result (String × List Field) := do
  let .named name args := ty | throw s!"not a structural key record: {ty.spelling}"
  let some r := records.find? (·.name == name) | throw s!"unknown key record '{name}'"
  return (r.origin, if ordered then r.orderFieldsAt args else r.fieldsAt args)

private def fold (library : Program) (records : List Record) (ty : Ty)
    (name : Kind → Ty → String) : Result Proc := do
  let args := [slot "key" ty true, slot "state" .word true]
  let returns := ["key", "state"]
  match ty with
  | .word =>
    return specialize (← template library "fold_word") .fold ty "" name
  | .owner =>
    return specialize (← template library "fold_owner") .fold ty "" name
  | .named .. =>
    let (origin, fields) ← record records ty
    let locals := fields.zipIdx.map fun (f, i) => slot s!"field{i}" f.ty
    let names := locals.map (·.name)
    let calls := (fields.zip names).map fun (f, localName) =>
      call (name .fold f.ty) [localName, "state"] "fault"
    return procedure (name .fold ty) origin args locals returns [
      ("entry", [["unpack", "key"] ++ names] ++ calls ++
        [["pack", "key"] ++ names, ["return", "ok"]]),
      ("fault", [["fault"]])]
  | _ => throw s!"not a structural key type: {ty.spelling}"

private def hash (origin : String) (ty : Ty) (name : Kind → Ty → String) : Proc :=
  procedure (name .hash ty) origin [slot "key" ty true, slot "result" .word true]
    [] ["key", "result"] [
      ("entry", [call (name .seed .word) ["result"] "fault",
        call (name .fold ty) ["key", "result"] "fault",
        call (name .finish .word) ["result"] "fault", ["return", "ok"]]),
      ("fault", [["fault"]])]

private def foldRef (library : Program) (records : List Record) (ty : Ty)
    (name : Kind → Ty → String) : Result Proc := do
  match ty with
  | .word => return specialize (← template library "fold_ref_word") .foldRef ty "" name
  | .owner => return specialize (← template library "fold_ref_owner") .foldRef ty "" name
  | .named .. =>
    let (origin, fields) ← record records ty
    let mut locals := []
    let mut blocks := []
    for (f, i) in fields.zipIdx do
      let field := s!"field{i}"
      let release := s!"release{i}"
      locals := locals ++ [slot field (.ref f.ty)]
      blocks := blocks ++ [(s!"read{i}", [["ref.field", field, "key", f.name],
        ["call", name .foldRef f.ty, field, "state", "->", release, release]]),
        (release, [["drop", field]])]
    return procedure (name .foldRef ty) origin [slot "key" (.ref ty) true, slot "state" .word true]
      locals ["key", "state"] (blocks ++ [("done", [["return", "ok"]])])
  | _ => throw s!"not a structural key type: {ty.spelling}"

private def hashRef (origin : String) (ty : Ty) (name : Kind → Ty → String) : Proc :=
  procedure (name .hashRef ty) origin [slot "key" (.ref ty) true, slot "result" .word true]
    [] ["key", "result"] [
      ("seed", [["call", name .seed .word, "result", "->", "fold", "fold"]]),
      ("fold", [["call", name .foldRef ty, "key", "result", "->", "finish", "finish"]]),
      ("finish", [["call", name .finish .word, "result", "->", "done", "done"]]),
      ("done", [["return", "ok"]])]

private def equal (library : Program) (records : List Record) (ty : Ty)
    (name : Kind → Ty → String) : Result Proc := do
  let args := [slot "left" ty true, slot "right" ty true]
  let returns := ["left", "right"]
  match ty with
  | .word =>
    return specialize (← template library "equal_word") .equal ty "" name
  | .owner =>
    return specialize (← template library "equal_owner") .equal ty "" name
  | .named .. =>
    let (origin, fields) ← record records ty
    let left := fields.zipIdx.map fun (f, i) => slot s!"left{i}" f.ty
    let right := fields.zipIdx.map fun (f, i) => slot s!"right{i}" f.ty
    let leftNames := left.map (·.name)
    let rightNames := right.map (·.name)
    let restore := [["pack", "left"] ++ leftNames, ["pack", "right"] ++ rightNames]
    let calls := ((fields.zip leftNames).zip rightNames).map fun ((f, a), b) =>
      call (name .equal f.ty) [a, b] "different"
    return procedure (name .equal ty) origin args (left ++ right) returns [
      ("entry", [["unpack", "left"] ++ leftNames, ["unpack", "right"] ++ rightNames] ++
        calls ++ restore ++ [["return", "ok"]]),
      ("different", restore ++ [["return", "err"]])]
  | _ => throw s!"not a structural key type: {ty.spelling}"

private def compareKeys (library : Program) (records : List Record) (ty : Ty)
    (name : Kind → Ty → String) : Result Proc := do
  match ty with
  | .word => return specialize (← template library "compare_word") .compare ty "" name
  | .owner => return specialize (← template library "compare_owner") .compare ty "" name
  | .named .. =>
    let (origin, fields) ← record records ty
    let args := [slot "left" ty true, slot "right" ty true, slot "order" .word true]
    let left := fields.zipIdx.map fun (f,i) => slot s!"left{i}" f.ty
    let right := fields.zipIdx.map fun (f,i) => slot s!"right{i}" f.ty
    let leftNames := left.map (·.name)
    let rightNames := right.map (·.name)
    let mut body := [["unpack", "left"] ++ leftNames, ["unpack", "right"] ++ rightNames, ["set", "order", "1"]]
    for ((f, a), b) in (fields.zip leftNames).zip rightNames do
      body := body ++ [call (name .compare f.ty) [a, b, "order"] "fault", ["eq", "order", "1", "else", "done"]]
    return procedure (name .compare ty) origin args (left ++ right) ["left", "right", "order"] [
      ("entry", body), ("done", [["pack", "left"] ++ leftNames, ["pack", "right"] ++ rightNames, ["return", "ok"]]),
      ("fault", [["fault"]])]
  | _ => throw s!"not a structural key type: {ty.spelling}"

private def relateRefs (library : Program) (records : List Record) (relation : RefRelation) (ty : Ty)
    (name : Kind → Ty → String) : Result Proc := do
  let kind := Kind.ofRef relation
  let stem := if relation == .equal then "equal_ref_" else "compare_ref_"
  match ty with
  | .word => return specialize (← template library (stem ++ "word")) kind ty "" name
  | .owner => return specialize (← template library (stem ++ "owner")) kind ty "" name
  | .named .. =>
    let (origin, fields) ← record records ty (relation == .compare)
    let args := [slot "left" (.ref ty) true, slot "right" (.ref ty) true, slot "order" .word true]
    let mut blocks : List Block := [("entry", [["set", "order", "1"]])]
    let mut locals := []
    for (f,i) in fields.zipIdx do
      let a := s!"a{i}"; let b := s!"b{i}"; let release := s!"release{i}"
      locals := locals ++ [slot a (.ref f.ty), slot b (.ref f.ty)]
      blocks := blocks ++ [(s!"field{i}", [["ref.field", a, "left", f.name], ["ref.field", b, "right", f.name],
        ["call", name kind f.ty, a, b, "order", "->", release, release]]),
        (release, [["drop", b], ["drop", a], ["eq", "order", "1", "else", "done"]])]
    return procedure (name kind ty) origin args locals ["left", "right", "order"]
      (blocks ++ [("done", [["return", "ok"]])])
  | _ => throw s!"not a structural key type: {ty.spelling}"

/-- Generate the concrete key closure in its supplied dependency order. -/
def generate (records : List Record) (types ordered : List Ty)
    (borrowed : List (RefRelation × Ty)) (readHashes : List Ty) (name : Kind → Ty → String) :
    Result (List Proc) := do
  let library ← library
  let groups ← types.mapM fun ty => do
    let folding ← fold library records ty name
    let equality ← equal library records ty name
    return [folding, hash folding.origin ty name, equality]
  let comparisons ← ordered.mapM fun t => compareKeys library records t name
  let readOnly ← borrowed.mapM fun (relation, t) => relateRefs library records relation t name
  let hashes ← readHashes.mapM fun t => do
    let folding ← foldRef library records t name
    return [folding, hashRef folding.origin t name]
  return groups.flatten ++ comparisons ++ readOnly ++ hashes.flatten ++
    [specialize (← template library "hash_seed") .seed .word "" name,
     specialize (← template library "hash_finish") .finish .word "" name]

end Vive.Values.Keys
