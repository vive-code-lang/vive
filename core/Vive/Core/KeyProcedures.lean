import ViveKeySource
import Vive.Core.Keys.Kind
import Vive.Frontend
import Vive.Source.Module.Binding

/-! Specialize the Vive key library and derive concrete record traversal.
    Every resulting body uses ordinary instructions and the usual checker. -/
namespace Vive.Core.Keys

private abbrev Block := String × List (List String)

private def slot (name : String) (ty : Ty) (live := false) : Slot :=
  { name, ty, live }

/-- Emit the labeled blocks of a synthesized key traversal. -/
def fromBlocks (name origin : String) (args locals : List Slot)
    (returns : List String) (blocks : List Block) : Proc := Id.run do
  let mut body : Array Line := #[]
  let mut labels := []
  for (label, lines) in blocks do
    labels := labels ++ [(label, body.size)]
    for words in lines do
      body := body.push {
        location := s!"{name}:{body.size + 1}", content := .text words,
        resolvedCall := if words.head? == some "call" then some [] else none }
  return { name, params := [], args, locals, yes := returns, no := returns,
           labels, body, location := name, origin }

private def call (callee : String) (args : List String) (failure : String) : List String :=
  ["call", callee] ++ args ++ ["else", failure]

/-- The embedded library supplies recipes for *concrete* workers.
    Field homes belong to a particular elaboration. Install fresh slots
    before a recipe is selected and assigned its specialized symbol. -/
def recipe (d : Proc) : Proc :=
  let fresh := fun (s : Slot) => {s with placeHome := none}
  {d with params := [], floatFamily := false, args := d.args.map fresh, locals := d.locals.map fresh}

def recipes (p : Program) := {p with procs := p.procs.map recipe}

/-- The embedded key library has the same lexical imports as its file form. -/
def keyFiles (source : String) : Result Vive.Source.Files :=
  let root := "std/structural_keys.vive"
  let mix := "std/splitmix64.vive"
  let files : Vive.Source.Files := {
    texts := [(mix,splitmix64Source),(root,source)]
    dependencies := Std.HashMap.ofList [(root,[mix])]
  }
  files.bindFrameImports

/-- Capturing the source keeps parsing inside the first request for key procedures. -/
private def library (source : String) : Thunk (Result Program) := Thunk.mk fun _ =>
  (fun d => recipes d.program) <$> (keyFiles source >>= Vive.Frontend.fromFiles)

/-- The recursive helper closure carries its original library membership. -/
abbrev Template (lib : Program) := {d : Proc // d ∈ lib.procs}

def template (lib : Program) (which : String) : Result (Template lib) :=
  match h : lib.procs.find? (·.name == which) with
  | none => .error s!"missing structural key template '{which}'"
  | some d => .ok ⟨d,List.mem_of_find?_eq_some h⟩

def callees (p : Proc) := p.body.toList.filterMap fun line => match line.words with
  | "call" :: name :: _ => some name
  | _ => none

/-- Retarget a library call while retaining its operands and metadata. -/
def renameCall (target : String → String) (line : Line) :=
  match line.words with
  | "call" :: name :: args => {line with content := .text ("call" :: target name :: args)}
  | _ => line

open scoped Vive.Analysis.ResultOrder in
/-- Include each template's helpers on first use, visiting its callees
    before the siblings of the call that discovered it. -/
def includeHelpers (lib : Program) (seen : List (Template lib)) (pending : List String) :
    Result (List (Template lib)) := do
  let name :: rest := pending | return seen
  if seen.any (·.val.name == name) then includeHelpers lib seen rest
  else
    let proc ← template lib name
    includeHelpers lib (proc :: seen) (callees proc.val ++ rest)
partial_fixpoint

def owned (kind read : Kind) (ty : Ty) (name : Kind → Ty → String) : Proc := Id.run do
  let hashing := kind == .hash
  let testing := kind == .equal
  let operands := if hashing then ["key"] else ["left","right"]
  let views := operands.map (· ++ "Ref")
  let result := if hashing then "state" else "order"
  let output := slot result .word (!testing)
  let args := operands.map (slot · ty true) ++ (if testing then [] else [output])
  let locals := views.map (slot · (.ref ty)) ++ (if testing then [output] else [])
  let borrow := (views.zip operands).map fun (dst,src) => ["ref.local",dst,src]
  let body := borrow ++ (if testing then [["set",result,"1"]] else []) ++
    [call (name read ty) (views ++ [result]) "refused"] ++ (if testing then [["eq",result,"1","else","refused"]] else [])
  return fromBlocks (name kind ty) "" args locals (args.map (·.name))
    [("entry",body ++ [["return","ok"]]), ("refused",[["return","err"]])]

/-- Folding observes sign-extended bits. Signed order becomes unsigned
    word order after flipping the top bit of each extended value. -/
def integerTraversal (kind : Kind) (d : IntDomain) (name : Kind → Ty → String) : Proc := Id.run do
  let ty := Ty.integer d
  let folding := kind == .foldRef
  let operands := if folding then ["key"] else ["left","right"]
  let args := operands.map (slot · (.ref ty) true) ++ [slot "out" .word true]
  let locals := slot "x" ty :: operands.map fun n => slot (n ++ "Bits") .word
  let read := operands.flatMap fun n =>
    let bits := n ++ "Bits"
    [["dup","x",n],["int.bits",bits,"x"]] ++
      (if d.rep.signed && kind == .compareRef then [["xor",bits,bits,"9223372036854775808"]] else [])
  let finish := if folding then [["xor","out","out","keyBits"],["mul","out","out","1099511628211"]]
    else if kind == .compareRef then [["value.cmp","out","leftBits","rightBits"]]
    else [["select.eq","out","leftBits","rightBits","1","0"]]
  return fromBlocks (name kind ty) "" args locals (args.map (·.name))
    [("entry",read ++ finish ++ [["return","ok"]])]

def recordTraversal (kind : Kind) (r : Record) (ts : List Ty)
    (name : Kind → Ty → String) : Proc := Id.run do
  let folding := kind == .foldRef
  let operands := if folding then ["key"] else ["left","right"]
  let result := if folding then "state" else "order"
  let ty := Ty.named r.name ts
  let args := operands.map (slot · (.ref ty) true) ++ [slot result .word true]
  let fields := if kind == .compareRef then r.orderFieldsAt ts else r.fieldsAt ts
  let initial := if folding then [] else [["set",result,"1"]]
  let lines := initial ++ fields.flatMap fun field =>
    let places := operands.map fun n => n ++ "." ++ field.name
    call (name kind field.ty) (places ++ [result]) "done" ::
      (if folding then [] else [["eq",result,"1","else","done"]])
  return fromBlocks (name kind ty) r.origin args [] (args.map (·.name))
    [("entry",lines),("done",[["return","ok"]])]

/-- Construct the requested worker and identify its direct library callees. -/
@[inline] def derive (library : Program) (records : List Record) (kind : Kind) (ty : Ty)
    (name : Kind → Ty → String) (helperName : String → String) : Result (Proc × List String) := do
  if let some read := kind.borrowed? then return (owned kind read ty name, [])
  if kind != .hashRef then
    if let .integer d := ty then return (integerTraversal kind d name, [])
    if let .named n ts := ty then
      let some r := records.find? (·.name == n) | throw s!"unknown key record '{n}'"
      return (recordTraversal kind r ts name, [])
  let recipe ← template library (if kind == .hashRef then "structural_hash_pipeline" else kind.name ++ "_" ++ ty.spelling)
  let source := recipe.val
  let foldTarget := fun callee => kind == .hashRef && callee == "fold_ref_word"
  let target := fun callee => if foldTarget callee then name .foldRef ty else helperName callee
  let body := source.body.map (renameCall target)
  let args := if kind == .hashRef then source.args.modify 0 fun s => {s with ty := .ref ty} else source.args
  return ({source with args, body, name := name kind ty, isPrivate := false}, (callees source).filter (!foldTarget ·))

def generateFrom (library : Thunk (Result Program)) (records : List Record)
    (requests : List (Kind × Ty)) (name : Kind → Ty → String)
    (helperName : String → String) : Result (List Proc) := do
  if requests.isEmpty then return []
  let library ← library.get
  let mut derived := []
  let mut helpers := []
  for (kind,ty) in requests do
    let (proc, demands) ← derive library records kind ty name helperName
    derived := proc :: derived
    helpers ← includeHelpers library helpers demands
  let linked := helpers.map fun recipe =>
    let p := recipe.val
    {p with body := p.body.map (renameCall helperName), name := helperName p.name, isPrivate := false}
  return derived.reverse ++ linked

/-- Generate the concrete key closure in its supplied dependency order. -/
def generate (records : List Record) (requests : List (Kind × Ty)) (name : Kind → Ty → String)
    (helperName : String → String) : Result (List Proc) :=
  generateFrom (library structuralKeySource) records requests name helperName

end Vive.Core.Keys
