-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Discovery
import Vive.Core.Native.ViewC.Group.External
import Vive.Core.Native.ViewC.Projection.Body
import Vive.Core.Native.ViewC.Group.Entry
import Vive.Core.Native.ViewC.Hoisted.Access
import Vive.Core.Native.ViewC.Iteration.Reload
import Vive.Core.Native.ViewC.Group.Division
import Vive.Core.Native.ViewC.Numeric
import Vive.Core.Native.ViewC.Integer
import Vive.Core.Native.ViewC.Group.Product
import Vive.Core.Native.ViewC.Group.Compound
import Vive.Core.Native.ViewC.Group.Table
import Vive.Core.Native.ViewC.Group.Scalars
import Vive.C.Scalar.Header.WordHelper
import Vive.Certification.Traversal

/-! Read the workers reachable from the public entry. Each combination
    of source name, C symbol and entry conditions needs its own proof,
    even if an ordinary call and a guarded call share a symbol. -/
namespace Vive.Core.Native.ViewC.Group
open C.Views (Block)
open Analysis.Reachable
variable {p : Checked} {texts : List String}

inductive Rule (name : String) (members : List (Member p texts)) (f : Member p texts) (pc : Nat) (loc : String) : Instr → Block → Prop where
  | localStep (plan : AccessPlan p name f.proc) (h : Projection.Step false f plan pc loc ins b) : Rule name members f pc loc ins b
  | flagged (plan : AccessPlan p name f.proc) (ok : Hoisted.Form f plan pc loc op y n b) :
      Rule name members f pc loc (.step op y n) b
  | compound (form : Compound.forms p.records) (ok : Compound.test f pc y n op u) :
      Rule name members f pc loc (.step op y n) (.compound u)
  | omitted (form : Compound.forms p.records) (ok : Compound.fixed f pc) :
      Rule name members f pc loc (.step (.caseOf i k [] false) y n) (.jump (C.label y))
  | wordCopy (kind : Compound.shapeAt f i = .word)
      (src : C.Views.word? f.worker.vars x = some i) (dst : C.Views.word? f.worker.vars z = some d) :
      Rule name members f pc loc (.step (.scalar d (.copy i)) y n) (.assign z (.load (.outer x)) (C.label y))
  | xor (bounds : StoredWord.Plan f.proc) (left : C.Views.flag? f.worker.vars a = some i)
      (right : C.Views.flag? f.worker.vars b = some j) (dst : C.Views.flag? f.worker.vars z = some d)
      (first : (bounds.upper? pc (.reg i)).any (· ≤ 1)) (last : (bounds.upper? pc (.reg j)).any (· ≤ 1)) :
      Rule name members f pc loc (.step (.scalar d (.boolXor i j)) y n)
        (.assign z (.binary .ne (.load (.outer a)) (.load (.outer b))) (C.label y))
  | numericCopy (ok : Numeric.transport f.proc f.worker.vars i d prec x z) :
      Rule name members f pc loc (.step (.scalar d (.copy i)) y n) (.assign z (.load (.outer x)) (C.label y))
  | numericMove (ok : Numeric.transport f.proc f.worker.vars i d prec x z) :
      Rule name members f pc loc (.step (.move i d) y n) (.assign z (.load (.outer x)) (C.label y))
  | integer (h : Integer.Site f.worker op a z d y n b) :
      Rule name members f pc loc (.step (.scalar d (.integer op a z)) y n) b
  | numeric (h : Numeric.site f.worker loc d op y n) :
      Rule name members f pc loc (.step (.scalar d op) y n) b
  | table (spec : Indexes f.worker i t yes no g) :
      Rule name members f pc loc (.step (.lookup i t) yes no) (.calculation (.guarded g))
  | product (source : WordProducts.followedBy? f.proc op dst x y next = some pair)
      (output : Produces f.worker x y pair t) :
      Rule name members f pc loc (.step (.bin op dst x y) next no) (.product t)
  | loan (h : loan f.proc f.worker.vars y n op b) : Rule name members f pc loc (.step op y n) b
  | call (child : Member p texts) (known : child ∈ members) (path : Bridge f child site xs ws y n) :
      Rule name members f pc loc (.step (.call child.key.1 [] xs ws) y n) (.call site)

private def numerical (all : List (Member p texts)) (f : Member p texts) (pc : Nat) (loc : String) (ins : Instr) (b : Block)
    (stored : Thunk (StoredWord.Plan f.proc)) :
    Option (PLift (Rule root all f pc loc ins b)) :=
  match ins,b with
  | .step (.scalar d (.boolXor i j)) y _,.assign z (.binary .ne (.load (.outer a)) (.load (.outer b))) l =>
    if h : C.label y = l ∧ C.Views.flag? f.worker.vars a = some i ∧
        C.Views.flag? f.worker.vars b = some j ∧ C.Views.flag? f.worker.vars z = some d ∧
        (stored.get.upper? pc (.reg i)).any (· ≤ 1) ∧ (stored.get.upper? pc (.reg j)).any (· ≤ 1) then
      some ⟨h.1 ▸ Rule.xor stored.get h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2⟩
    else none
  | .step (.scalar d (.copy i)) y _, .assign z (.load (.outer x)) l => do
    if h : C.label y = l ∧ Compound.shapeAt f i = .word ∧
        C.Views.word? f.worker.vars x = some i ∧ C.Views.word? f.worker.vars z = some d then
      return ⟨h.1 ▸ Rule.wordCopy h.2.1 h.2.2.1 h.2.2.2⟩
    let ⟨_,h⟩ ← Numeric.readTransfer f.proc f.worker.vars i d x z
    if ok : C.label y = l then return ⟨ok ▸ Rule.numericCopy h.down⟩ else none
  | .step (.move i d) y _, .assign z (.load (.outer x)) l => do
    let ⟨_,h⟩ ← Numeric.readTransfer f.proc f.worker.vars i d x z
    if ok : C.label y = l then return ⟨ok ▸ Rule.numericMove h.down⟩ else none
  | .step (.scalar d (.integer op a z)) y n,b => do
    let site ← Integer.inspect f.worker op a z d y n b
    return ⟨.integer site.down⟩
  | .step (.scalar d op) y n,_ =>
    if h : Numeric.site f.worker loc d op y n then some ⟨.numeric h⟩ else none
  | _,_ => none

variable {all : List (Member p texts)}

abbrev At (cfg : Fields p root) (all : List (Member p texts)) (f : Member p texts) (pc : Nat) (ins : Instr) (loc : String) :=
  cfg.atLabel false f pc loc (Rule root all f pc loc) ins

inductive Landing (cfg : Fields p root) (all : List (Member p texts)) (f : Member p texts) (pc : Nat) (ins : Instr) (loc : String) : Prop where
  | projected (cert : Projection.Body cfg f)
  | dispatch (body : DispatchAt root f pc ins loc (At cfg all f pc ins))

section
variable (cfg : Fields p root) (callees : WorkerIndex Member.version all)
    (f : Member p texts) (plan : AccessPlan p root f.proc) (pc : Nat) (ins : Instr)

private def check (loc : String) (b : Block) : Result (PLift (Rule root all f pc loc ins b)) :=
  match ins,b with
  | .step (.call name [] xs ws) y n,.call site =>
    match callees.lookup ((name,site.symbol),[]) with
    | none => .error s!"missing callee {site.symbol}"
    | some ⟨child,known,key⟩ => do
      let route ← bridge f child site xs ws y n
      have named : child.key.1 = name := congrArg (·.1.1) key
      return ⟨named ▸ Rule.call child known route⟩
  | .step op y n,.compound u =>
    if h : Compound.forms p.records ∧ Compound.test f pc y n op u then .ok ⟨.compound h.1 h.2⟩
    else .error "different aggregate members or edges"
  | .step (.caseOf _ _ [] false) y _,.jump l =>
    if h : Compound.forms p.records ∧ Compound.fixed f pc ∧ C.label y = l then
      .ok ⟨h.2.2 ▸ Rule.omitted h.1 h.2.1⟩
    else .error "unproved empty variant case"
  | .step (.lookup i t) yes no,.calculation (.guarded g) =>
    if h : Indexes f.worker i t yes no g then .ok ⟨.table h⟩ else .error "different lookup array or edges"
  | .step (.bin op dst x y) next _,.product t =>
    match src : WordProducts.followedBy? f.proc op dst x y next with
    | none => .error "missing product pair"
    | some p => if h : Produces f.worker x y p t then .ok ⟨.product src h⟩ else .error "different product bindings"
  | ins,b => localRule ins b
where
  flagged (ins : Instr) (b : Block) : Option (PLift (Rule root all f pc loc ins b)) :=
    match ins with
    | .step op y n => do return ⟨.flagged plan (← Hoisted.form? f plan pc loc op y n b).down⟩
    | _ => none
  localRule (ins : Instr) (b : Block) : Result (PLift (Rule root all f pc loc ins b)) :=
    if let some h := Projection.step? f plan pc ins false loc b then .ok ⟨.localStep plan h.down⟩
    else if let some h := flagged ins b then .ok h
    else if let some h := numerical all f pc loc ins b plan.stored then .ok h
    -- Only division needs an operation-specific diagnostic. Matching the C
    -- block first keeps the other cases shared across source operations.
    else match b,ins with
      | .calculation (.saved _),.step .. => .error "different cached word"
      | .calculation (.division _),.step (.divmod ..) .. => .error "different division bindings"
      | .byte ..,.step .. => .error "unproved byte access"
      | .packed _,.step .. => .error "unproved packed access"
      | b,.step op y n => if h : loan f.proc f.worker.vars y n op b then .ok ⟨.loan h⟩ else .error "unrecognized block"
      | _,_ => .error "unrecognized block"

end

def Point (cfg : Fields p root) (all : List (Member p texts)) (f : Member p texts) (where_ : Nat × String) :=
  ∃ i, f.proc.code[where_.1]? = some i ∧ Landing cfg all f where_.1 i where_.2

def PointWith (rule : ExternalRule p texts) (cfg : Fields p root) (all : List (Member p texts))
    (f : Member p texts) (where_ : Nat × String) :=
  ∃ i, f.proc.code[where_.1]? = some i ∧
    (Landing cfg all f where_.1 i where_.2 ∨ Provided rule f where_.2 i)

private def point (read : ProviderReader rule) (cfg : Fields p root) (callees : WorkerIndex Member.version all) (f : Member p texts)
    (plan : AccessPlan p root f.proc) (where_ : Nat × String) : Result (PLift (PointWith rule cfg all f where_)) :=
  match a : f.proc.code[where_.1]? with
  | some i => do
    if let some given ← read.site f where_.2 i then return ⟨i,a,.inr given.down⟩
    let step ← dispatchAt cfg false f plan where_.1 i where_.2 (Rule root all f where_.1)
      (check callees f plan where_.1 i)
    return ⟨i,a,.inl (.dispatch step.down)⟩
  | none => .error "missing source instruction"

private def procedure (read : ProviderReader rule) (cfg : Fields p root) (callees : WorkerIndex Member.version all)
    (ctx : AccessContext p root) (f : Member p texts) : Result (PLift (∀ loc ∈ locations f, PointWith rule cfg all f loc)) := do
  let plan := ctx.plan (ScalarC.Workers.bounds f.proc)
  if let some cert := Projection.inspect cfg f plan then
    return ⟨fun row mem => by
      obtain ⟨i,hit,_⟩ := cert.rows row mem
      exact ⟨i,hit,.inl (.projected cert)⟩⟩
  Certification.all (point read cfg callees f plan) (locations f)

/-- Concrete headers also resolve source calls on paths that the native
    worker eliminates. Check each retained call at its actual C label. -/
def concreteHeaders (p : Checked) :=
  p.procs.all fun q => q.decl.params.isEmpty && (!q.decl.isMethod || q.decl.nativeLeaf.isSome)

structure Image (p : Checked) (name symbol : String) (unit : C.TranslationUnit) (cfg : Fields p name := .entire)
    (rule : ExternalRule p unit.definitions := disabled) where
  all : List (Member p unit.definitions)
  top : Member p unit.definitions
  first : top ∈ all
  key : top.key = (name,symbol)
  direct : top.gates = []
  params : C.Views.Wide top.worker.params
  choices : ∀ f ∈ all, Dispatches all f
  aliases : Compound.declared unit.declarations all
  separation : Transfers.Separation.Certificate p name (copyPairs all)
  helpers : ∀ f ∈ all, C.Scalar.WordHelper.Linked unit.declarations f.worker.helpers
  headers : concreteHeaders p
  proofs : ∀ f ∈ all, ∀ loc ∈ locations f, PointWith rule cfg all f loc

def group (cfg : Fields p name) (symbol : String) (unit : C.TranslationUnit)
    {rule : ExternalRule p unit.definitions} (all : List (Member p unit.definitions)) (read : ProviderReader rule) : Result (Image p name symbol unit cfg rule) := do
  let callees := WorkerIndex.prepare Member.version all
  match callees.lookup ((name,symbol),[]) with
  | none => throw "missing root worker"
  | some ⟨top,known,key⟩ =>
    let choices ← Certification.all (dispatches callees) all
    let rules ← Certification.all (procedure read cfg callees (accessContext p name)) all
    if links : C.Views.Wide top.worker.params ∧ (Compound.declared unit.declarations all) ∧
        (∀ f ∈ all, C.Scalar.WordHelper.Linked unit.declarations f.worker.helpers) then
      let separation ← Transfers.Separation.inspect p name (copyPairs all)
      if headers : concreteHeaders p then
        return ⟨all,top,known,congrArg Prod.fst key,congrArg Prod.snd key,links.1,choices.down,links.2.1,separation,links.2.2,headers,rules.down⟩
      throw "byte worker graph requires concrete headers"
    throw "missing or unproved C declaration"

structure Handlers (read : String → Option α) (texts : List String) (declared : β) where
  workers : C.Views.Program.Index texts
  handlers : C.Scalar.DefinitionIndex read texts
  headers : β
  complete : headers = declared

def Handlers.prepare {read : String → Option α} {texts : List String} {declared : β}
    (idx : C.Views.Program.Index texts) : Handlers read texts declared :=
  ⟨idx,C.Scalar.DefinitionIndex.prepare read texts,declared,rfl⟩

abbrev Package (p : Checked) (name symbol : String) (unit : C.TranslationUnit) :=
  (cfg : Fields p name) × Image p name symbol unit cfg

def readGroup (p : Checked) (name symbol : String) (unit : C.TranslationUnit)
    (idx := C.Views.Program.index unit.definitions) : Result (Package p name symbol unit) := do
  let all ← members p unit.definitions (name,symbol) (idx := idx)
  let cfg ← fields p name all
  return ⟨cfg,← group cfg symbol unit all noneProvided⟩

variable {unit : C.TranslationUnit} {cfg : Fields p name} {rule : ExternalRule p unit.definitions} (im : Image p name symbol unit cfg rule)

abbrev Image.proc := im.top.proc

def Image.ranges (s : Reference.Slots) := Transfers.Separation.Accounts im.separation.claims im.proc (Reference.entrySlots im.proc s)

abbrev Image.definition := im.top.definition

theorem Image.found : p.findProc? name = some im.proc := by simpa [im.key] using im.top.found
theorem Image.resolved : C.Views.Program.resolve unit.definitions symbol = some im.definition.func := by
  have key : im.top.key.2 = symbol := congrArg Prod.snd im.key
  exact (congrArg (C.Views.Program.resolve unit.definitions) key.symm).trans im.top.definition.selected

private theorem Image.body {pc : Nat} (mem : f ∈ im.all) (site : f.proc.code[pc]? = some ins)
    (hit : (pc,loc) ∈ locations f) :
    Landing cfg im.all f pc ins loc ∨ Provided rule f loc ins := by
  obtain ⟨_,eq,rule⟩ := im.proofs f mem (pc,loc) hit
  cases Option.some.inj (site.symm.trans eq)
  exact rule

theorem Image.siteWith {pc : Nat} (mem : f ∈ im.all) (site : f.proc.code[pc]? = some ins) (live : C.Views.Control.Attached f.worker loc pc) :
    Landing cfg im.all f pc ins loc ∨ Provided rule f loc ins := by
  exact im.body mem site (attached site live)

theorem Image.site (im : Image p name symbol unit cfg) {pc : Nat} (mem : f ∈ im.all)
    (site : f.proc.code[pc]? = some ins) (live : C.Views.Control.Attached f.worker loc pc) :
    Landing cfg im.all f pc ins loc :=
  (im.siteWith mem site live).resolve_right Provided.impossible

end Vive.Core.Native.ViewC.Group
