-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Keys.Kind
import Vive.Core.IR.Declarations

/-! Specialize library templates and derive ordinary instructions
    for concrete key traversals. The caller supplies the library. -/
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
  {d with params := [], args := d.args.map fresh, locals := d.locals.map fresh}

def recipes (p : Program) := {p with procs := p.procs.map recipe}

abbrev LibrarySource := Thunk (Result Program)

/-- The owner templates are loaded on demand. -/
def template (input : LibrarySource) (which : String) : Result Proc := do
  let lib ← input.get
  let some d := lib.procs.find? (·.name == which) | throw s!"missing structural key template '{which}'"
  return d

def owned (kind read : Kind) (ty : Ty) (name : Kind → Ty → String) : Proc :=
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
  fromBlocks (name kind ty) "" args locals (args.map (·.name))
    [("entry",body ++ [["return","ok"]]), ("refused",[["return","err"]])]

private def finish : List (List String) :=
  let shift := fun n => [["shr","t","out",n],["xor","out","out","t"]]
  let mul := fun n => [["mul","out","out",n]]
  shift "30" ++ mul "13787848793156543929" ++ shift "27" ++ mul "10723151780598845931" ++ shift "31"

def pipeline (ty : Ty) (name : Kind → Ty → String) : Proc :=
  let args := [slot "key" (.ref ty) true,slot "out" .word true]
  fromBlocks (name .hashRef ty) "" args [slot "t" .word] ["key","out"]
    [("entry",[["set","out","14695981039346656037"],call (name .foldRef ty) ["key","out"] "mix"]),
     ("mix",finish ++ [["return","ok"]])]

/-- Rank counts how many of right ≤ left and right < left hold.
    Folding observes the sign-extended bits. -/
def integerTraversal (kind : Kind) (ty : Ty) (name : Kind → Ty → String) : Proc :=
  let testing := kind == .equal
  let hashing := kind == .hash
  let direct := testing || hashing || kind == .compare
  let folding := kind == .foldRef
  let operands := if folding || hashing then ["key"] else ["left","right"]
  let output := slot "out" .word (!testing)
  let args := operands.map (slot · (if direct then ty else .ref ty) true) ++ if testing then [] else [output]
  let entry := if hashing then
    let (load,x) := if ty == .word then ([],"key") else ([["int.bits","t","key"]],"t")
    ([slot "t" .word],load ++ [["xor","out","14695981039346656037",x],["mul","out","out","1099511628211"]] ++ finish)
  else if folding then
    let bits := slot "keyBits" .word
    let (locals,load) := if ty == .word then ([bits],[["dup","keyBits","key"]])
      else ([slot "x" ty,bits],[["dup","x","key"],["int.bits","keyBits","x"]])
    (locals,load ++ [["xor","out","out","keyBits"],["mul","out","out","1099511628211"]])
  else
    let order := kind == .compare || kind == .compareRef
    let (x,y) := if direct then ("left","right") else ("x","y")
    let values := if direct then [] else [slot x ty,slot y ty]
    let load := if direct then [] else [["dup",x,"left"],["dup",y,"right"]]
    -- Collection readers recognize these word primitives on projected values.
    if !direct && ty == .word then
      let result := if order then ["value.cmp","out",x,y] else ["select.eq","out",x,y,"1","0"]
      (values,load ++ [result])
    else
      let locals := (if testing then [output] else []) ++ [slot "test" .boolean] ++
        (if order then [slot "strict" .word] else []) ++ values
      let test := fun op dst => [[op,"test",y,x],["bool-word",dst,"test"]]
      let result := if order then test "int.le" "out" ++ test "int.lt" "strict" ++ [["add","out","strict","out"]]
        else test "int.eq" "out"
      (locals,load ++ result)
  let check := if testing then [["eq","out","1","else","refused"]] else []
  fromBlocks (name kind ty) "" args entry.1 (args.map (·.name))
    ([("entry",entry.2 ++ check ++ [["return","ok"]])] ++ if testing then [("refused",[["return","err"]])] else [])

def recordTraversal (kind : Kind) (r : Record) (ts : List Ty)
    (name : Kind → Ty → String) : Proc :=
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
  fromBlocks (name kind ty) r.origin args [] (args.map (·.name))
    [("entry",lines),("done",[["return","ok"]])]

/-- Each request emits exactly one worker. Only owner traversals need SDK source. -/
@[inline] def derive (library : LibrarySource) (records : List Record) (kind : Kind) (ty : Ty)
    (name : Kind → Ty → String) : Result Proc := do
  if let some read := kind.borrowed? ty then return owned kind read ty name
  if kind == .hashRef then return pipeline ty name
  if integerLeaf ty then return integerTraversal kind ty name
  if let .named n ts := ty then
    let some r := records.find? (·.name == n) | throw s!"unknown key record '{n}'"
    return recordTraversal kind r ts name
  let source ← template library (kind.name ++ "_" ++ ty.spelling)
  return {source with name := name kind ty, isPrivate := false}

def generateFrom (library : LibrarySource) (records : List Record)
    (requests : List (Kind × Ty)) (name : Kind → Ty → String) : Result (List Proc) :=
  requests.mapM fun (k,t) => derive library records k t name

end Vive.Core.Keys
