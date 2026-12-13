-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Discovery
import Vive.Core.Native.ViewC.Group.External
import Vive.Core.Native.ViewC.Projection.Body
import Vive.Core.Native.ViewC.Group.Fields
import Vive.Core.Native.ViewC.Group.Order
import Vive.Core.Native.ViewC.Hoisted.Access
import Vive.Core.Native.ViewC.Iteration.Reload
import Vive.Core.Native.ViewC.Group.Division
import Vive.Core.Native.ViewC.Numeric
import Vive.Core.Native.ViewC.Group.Product
import Vive.Core.Native.ViewC.Group.Table
import Vive.Core.Native.ViewC.Group.Scalars
import Vive.C.Scalar.Header.WordHelper
import Vive.Certification.Traversal
import Vive.Core.Native.ViewC.Motion.Source

/-! Read the workers reachable from the public entry. Each combination
    of source name, C symbol and entry conditions needs its own proof,
    even if an ordinary call and a guarded call share a symbol. -/
namespace Vive.Core.Native.ViewC.Group
open C.Views (Block)
open Analysis.Reachable
variable {p : Checked} {texts : List String}

inductive Rule (name : String) (members : List (Member p texts)) (f : Member p texts) (pc : Nat) (loc : String) : Instr → Block → Prop where
  | iteration (active : Iteration.Step f pc loc ins b) : Rule name members f pc loc ins b
  | flagged (plan : AccessPlan p name f.proc) (ok : Hoisted.Form f plan pc loc op y n b) :
      Rule name members f pc loc (.step op y n) b
  | cached (alias : Iteration.Alias f pc loc b original) (plan : AccessPlan p name f.proc)
      (ok : Primitive false f plan pc loc (.step op y n) original) : Rule name members f pc loc (.step op y n) b
  | primitive (plan : AccessPlan p name f.proc) (h : Primitive false f plan pc loc ins b) : Rule name members f pc loc ins b
  | reload (cert : Motion.Source f.proc pc (f.motion.plan.need loc) f.worker.vars (.step op y n) u) :
      Rule name members f pc loc (.step op y n) (.calculation (.saved u))
  | numericCopy (ok : Numeric.transport f.proc f.worker.vars i d prec x z) :
      Rule name members f pc loc (.step (.scalar d (.copy i)) y n) (.assign z (.load (.outer x)) (C.label y))
  | numericMove (ok : Numeric.transport f.proc f.worker.vars i d prec x z) :
      Rule name members f pc loc (.step (.move i d) y n) (.assign z (.load (.outer x)) (C.label y))
  | numeric (h : Numeric.site f.worker loc d op y n) :
      Rule name members f pc loc (.step (.scalar d op) y n) b
  | division {words : ScalarC.Workers.Bounds f.proc} (spec : Divides words pc false f.worker q r x y yes no t) :
      Rule name members f pc loc (.step (.divmod q r x y) yes no) (.calculation (.division t))
  | table (spec : Indexes f.worker i t yes no g) :
      Rule name members f pc loc (.step (.lookup i t) yes no) (.calculation (.guarded g))
  | product (source : WordProducts.followedBy? f.proc op dst x y next = some pair)
      (output : Produces f.worker x y pair t) :
      Rule name members f pc loc (.step (.bin op dst x y) next no) (.product t)
  | loan (h : loan f.proc f.worker.vars y n op b) : Rule name members f pc loc (.step op y n) b
  | call (child : Member p texts) (known : child ∈ members) (path : Bridge f child site xs ws y n) :
      Rule name members f pc loc (.step (.call child.key.1 [] xs ws) y n) (.call site)

private def numerical (all : List (Member p texts)) (f : Member p texts) (pc : Nat) (loc : String) (ins : Instr) (b : Block) :
    Option (PLift (Rule root all f pc loc ins b)) :=
  match ins,b with
  | .step (.scalar d (.copy i)) y _, .assign z (.load (.outer x)) l => do
    let ⟨_,h⟩ ← Numeric.readTransfer f.proc f.worker.vars i d x z
    if ok : C.label y = l then return ⟨ok ▸ Rule.numericCopy h.down⟩ else none
  | .step (.move i d) y _, .assign z (.load (.outer x)) l => do
    let ⟨_,h⟩ ← Numeric.readTransfer f.proc f.worker.vars i d x z
    if ok : C.label y = l then return ⟨ok ▸ Rule.numericMove h.down⟩ else none
  | .step (.scalar d op) y n,_ =>
    if h : Numeric.site f.worker loc d op y n then some ⟨.numeric h⟩ else none
  | _,_ => none

private def cached (members : List (Member p texts)) (f : Member p texts) (plan : AccessPlan p root f.proc)
    (pc : Nat) (loc : String) (ins : Instr) (b : Block) : Option (PLift (Rule root members f pc loc ins b)) :=
  match ins with
  | .step op y n => do
    if let some scope := Hoisted.form? f plan pc loc op y n b then return ⟨.flagged plan scope.down⟩
    let ⟨original,valid⟩ ← Iteration.alias? f pc loc b
    let step_ ← checkPrimitive false f plan pc loc (.step op y n) original
    return ⟨.cached valid plan step_.down⟩
  | _ => none

variable {all : List (Member p texts)}

private def check (callees : WorkerIndex Member.version all) (f : Member p texts) (plan : AccessPlan p root f.proc) (pc : Nat) (loc : String) (ins : Instr) (b : Block) :
    Result (PLift (Rule root all f pc loc ins b)) :=
  match ins,b with
  | .step (.call name [] xs ws) y n,.call site =>
    match callees.lookup ((name,site.symbol),[]) with
    | none => .error s!"missing callee {site.symbol}"
    | some ⟨child,known,key⟩ => do
      let route ← bridge f child site xs ws y n
      have named : child.key.1 = name := congrArg (·.1.1) key
      return ⟨named ▸ Rule.call child known route⟩
  | .step op y n,.calculation (.saved u) =>
    match Motion.read f.proc pc (f.motion.plan.need loc) f.worker.vars (.step op y n) u with
    | some val => .ok ⟨.reload val⟩
    | none => .error "different cached word"
  | .step (.divmod q r x y) yes no,.calculation (.division t) =>
    if h : Divides plan.stored pc false f.worker q r x y yes no t then .ok ⟨.division h⟩ else .error "different division bindings"
  | .step (.lookup i t) yes no,.calculation (.guarded g) =>
    if h : Indexes f.worker i t yes no g then .ok ⟨.table h⟩ else .error "different lookup array or edges"
  | .step (.bin op dst x y) next _,.product t =>
    match src : WordProducts.followedBy? f.proc op dst x y next with
    | none => .error "missing product pair"
    | some p => if h : Produces f.worker x y p t then .ok ⟨.product src h⟩ else .error "different product bindings"
  | ins,b => localRule ins b
where
  localRule (ins : Instr) (b : Block) : Result (PLift (Rule root all f pc loc ins b)) :=
    if let some h := checkPrimitive false f plan pc loc ins b then .ok ⟨.primitive plan h.down⟩
    else if let some h := Iteration.check? f pc loc ins b then .ok ⟨.iteration h.down⟩
    else if let some h := cached all f plan pc loc ins b then .ok h
    else if let some h := numerical all f pc loc ins b then .ok h
    else match ins,b with
      | .step ..,.byte .. => .error "unproved byte access"
      | .step ..,.packed _ => .error "unproved packed access"
      | .step op y n,b => if h : loan f.proc f.worker.vars y n op b then .ok ⟨.loan h⟩ else .error "unrecognized block"
      | _,_ => .error "unrecognized block"

inductive Action (r : BitDemand.Flow.Reads) (root : String) (all : List (Member p texts)) (f : Member p texts)
    (pc : Nat) (loc : String) : Instr → Block → Prop where
  | regular (intact : BitDemand.Flow.original r f.proc.decl.name pc ins) (step : Rule root all f pc loc ins b) :
      Action r root all f pc loc ins b
  | selected (plan : AccessPlan p root f.proc) (h : permittedRead r f plan pc loc dst src index l y n t) :
      Action r root all f pc loc (.step (.byteLoad dst src index l) y n) (.packed t)

def RuleAt (cfg : Fields p root) (all : List (Member p texts)) (f : Member p texts) (pc : Nat) (loc : String) :=
  match cfg with
  | .entire => Rule root all f pc loc
  | .chosen r _ => Action r root all f pc loc

theorem RuleAt.action {cfg : Fields p root} {f : Member p texts} (r : RuleAt cfg all f pc loc ins b) :
    Action cfg.read root all f pc loc ins b := by
  cases cfg
  · exact .regular (fun _ _ => rfl) r
  · exact r

private def checkAt (cfg : Fields p root) (callees : WorkerIndex Member.version all) (f : Member p texts)
    (plan : AccessPlan p root f.proc) (pc : Nat) (loc : String) (ins : Instr) (b : Block) :
    Result (PLift (RuleAt cfg all f pc loc ins b)) :=
  match cfg with
  | .entire => check callees f plan pc loc ins b
  | .chosen r _ => do
    if same : BitDemand.Flow.original r f.proc.decl.name pc ins then
      let h ← check callees f plan pc loc ins b
      return ⟨.regular same h.down⟩
    match ins,b with
    | .step (.byteLoad dst src index l) y n,.packed t =>
      if h : permittedRead r f plan pc loc dst src index l y n t then return ⟨.selected plan h⟩
      else throw "unproved shortened field access"
    | _,_ => throw "inconsistent selected field"

def At (cfg : Fields p root) (all : List (Member p texts)) (f : Member p texts) (pc : Nat) (ins : Instr) (loc : String) :=
  ∃ b, plain b ∧ f.worker.fetch loc = some b ∧ RuleAt cfg all f pc loc ins (C.Views.Control.target b)

inductive Landing (cfg : Fields p root) (all : List (Member p texts)) (f : Member p texts) (pc : Nat) (ins : Instr) (loc : String) : Prop where
  | projected (cert : Projection.Body cfg f)
  | prepared (fetch : f.worker.fetch loc = some (.calculation (.batch x)))
      (arity : f.proc.decl.slots.length ≤ f.worker.vars.length) (label : C.Views.Control.Attached f.worker x.target pc)
      (step : At cfg all f pc ins x.target)
  | direct (run : At cfg all f pc ins loc)
  | marked (fetch : f.worker.fetch loc = some (.mark o)) (ready : Hoisted.Ready f pc o)
      (here : C.Views.Control.Attached f.worker o.target pc) (actual : At cfg all f pc ins o.target)
  | opening (fetch : f.worker.fetch loc = some (.opening o))
      (ready : Iteration.Ready f pc o)
      (yes : C.Views.Control.Attached f.worker o.gate.yes pc) (no : C.Views.Control.Attached f.worker o.gate.no pc)
      (y : At cfg all f pc ins o.gate.yes) (n : At cfg all f pc ins o.gate.no)
  | choose (t : C.Views.Edges) (fetch : f.worker.fetch loc = some b)
      (count : Choice root f pc ins b t)
      (yes : C.Views.Control.Attached f.worker t.yes pc) (no : C.Views.Control.Attached f.worker t.no pc)
      (y : At cfg all f pc ins t.yes) (n : At cfg all f pc ins t.no)

private def ordinaryAt (cfg : Fields p root) (callees : WorkerIndex Member.version all) (f : Member p texts)
    (plan : AccessPlan p root f.proc) (pc : Nat) (ins : Instr) (loc : String) : Result (PLift (At cfg all f pc ins loc)) :=
  match get : f.worker.fetch loc with
  | none => .error s!"{f.key.1}:{pc}: missing block"
  | some b => do
    if simple : plain b then
      let rule ← (checkAt cfg callees f plan pc loc ins (C.Views.Control.target b)).mapError (fun e => s!"{f.key.1}:{pc}: {e}")
      return ⟨b,simple,get,rule.down⟩
    throw s!"{f.key.1}:{pc}: unproved loop dispatch"

private def landing (cfg : Fields p root) (callees : WorkerIndex Member.version all) (f : Member p texts)
    (plan : AccessPlan p root f.proc) (pc : Nat) (ins : Instr) (loc : String) : Result (PLift (Landing cfg all f pc ins loc)) :=
  match get : f.worker.fetch loc with
  | some (.calculation (.batch x)) => do
    if ok : f.proc.decl.slots.length ≤ f.worker.vars.length ∧ C.Views.Control.Attached f.worker x.target pc then
      let step ← ordinaryAt cfg callees f plan pc ins x.target
      return ⟨.prepared get ok.1 ok.2 step.down⟩
    throw s!"{f.key.1}:{pc}: different motion frame or label"
  | some (.mark o) => do
    let some h := Hoisted.ready? f pc o | throw s!"{f.key.1}:{pc}: unproved flag operands"
    if ok : C.Views.Control.Attached f.worker o.target pc then
      let a ← ordinaryAt cfg callees f plan pc ins o.target
      return ⟨.marked get h.down ok a.down⟩
    throw s!"{f.key.1}:{pc}: different flag target"
  | some (.opening o) => do
    let some h := Iteration.ready? f pc o | throw s!"{f.key.1}:{pc}: unproved iteration operands"
    if ok : C.Views.Control.Attached f.worker o.gate.yes pc ∧ C.Views.Control.Attached f.worker o.gate.no pc then
      let y ← ordinaryAt cfg callees f plan pc ins o.gate.yes
      let n ← ordinaryAt cfg callees f plan pc ins o.gate.no
      return ⟨.opening get h.down ok.1 ok.2 y.down n.down⟩
    throw s!"{f.key.1}:{pc}: different iteration targets"
  | some b => do
    if let some ⟨t,valid⟩ := choice? f plan.words pc ins b then
      if ok : C.Views.Control.Attached f.worker t.yes pc ∧ C.Views.Control.Attached f.worker t.no pc then
        let y ← ordinaryAt cfg callees f plan pc ins t.yes
        let n ← ordinaryAt cfg callees f plan pc ins t.no
        return ⟨.choose t get valid ok.1 ok.2 y.down n.down⟩
      throw s!"{f.key.1}:{pc}: different dispatch targets"
    let rule ← ordinaryAt cfg callees f plan pc ins loc
    return ⟨.direct rule.down⟩
  | none => .error s!"{f.key.1}:{pc}: missing block"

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
    if let some given ← read f where_.2 i then return ⟨i,a,.inr given.down⟩
    let ok ← landing cfg callees f plan where_.1 i where_.2
    return ⟨i,a,.inl ok.down⟩
  | none => .error "missing source instruction"

private def procedure (read : ProviderReader rule) (cfg : Fields p root) (callees : WorkerIndex Member.version all)
    (ctx : AccessContext p root) (f : Member p texts) : Result (PLift (∀ loc ∈ locations f, PointWith rule cfg all f loc)) := do
  let plan := ctx.plan (ScalarC.Workers.bounds f.proc)
  if let some cert := Projection.inspect cfg f plan then
    return ⟨fun row mem => by
      obtain ⟨i,hit,_⟩ := cert.rows row mem
      exact ⟨i,hit,.inl (.projected cert)⟩⟩
  Certification.all (point read cfg callees f plan) (locations f)

structure Image (p : Checked) (name symbol : String) (unit : C.TranslationUnit) (cfg : Fields p name := .entire)
    (rule : ExternalRule p unit.definitions := disabled) where
  all : List (Member p unit.definitions)
  top : Member p unit.definitions
  first : top ∈ all
  key : top.key = (name,symbol)
  direct : top.gates = []
  params : C.Views.Wide top.worker.params
  choices : ∀ f ∈ all, Dispatches all f
  aliases : ∀ f ∈ all, C.Views.Loans.declared unit.declarations f.worker
  separation : Transfers.Separation.Certificate p name (copyPairs all)
  helpers : ∀ f ∈ all, C.Scalar.WordHelper.Linked unit.declarations f.worker.helpers
  proofs : ∀ f ∈ all, ∀ loc ∈ locations f, PointWith rule cfg all f loc

def group (cfg : Fields p name) (symbol : String) (unit : C.TranslationUnit)
    {rule : ExternalRule p unit.definitions} (all : List (Member p unit.definitions)) (read : ProviderReader rule) : Result (Image p name symbol unit cfg rule) := do
  let callees := WorkerIndex.prepare Member.version all
  match callees.lookup ((name,symbol),[]) with
  | none => throw "missing root worker"
  | some ⟨top,known,key⟩ =>
    let choices ← Certification.all (dispatches callees) all
    let rules ← Certification.all (procedure read cfg callees (accessContext p name)) all
    if links : C.Views.Wide top.worker.params ∧ (∀ f ∈ all, C.Views.Loans.declared unit.declarations f.worker) ∧
        (∀ f ∈ all, C.Scalar.WordHelper.Linked unit.declarations f.worker.helpers) then
      let separation ← Transfers.Separation.inspect p name (copyPairs all)
      return ⟨all,top,known,congrArg Prod.fst key,congrArg Prod.snd key,links.1,choices.down,links.2.1,separation,links.2.2,rules.down⟩
    throw "missing or unproved C word helper"

structure Handlers (read : String → Option α) (texts : List String) where
  workers : C.Views.Program.Index texts
  handlers : C.Scalar.DefinitionIndex read texts

@[inline] def withProviders (p : Checked) (name symbol : String) (unit : C.TranslationUnit)
    {rule : ExternalRule p unit.definitions} (read : String → Option α)
    (prepare : Handlers read unit.definitions → ProviderReader rule) :
    Result (Image p name symbol unit .entire rule) := do
  let leaves := fun key => (p.findProc? key).any (·.decl.nativeLeaf.isSome)
  let idx := C.Views.Program.index unit.definitions
  let workers ← members p unit.definitions (name,symbol) leaves idx
  group .entire symbol unit workers (prepare ⟨idx,C.Scalar.DefinitionIndex.prepare read unit.definitions⟩)

def inspect (p : Checked) (name symbol : String) (unit : C.TranslationUnit) : Result (Image p name symbol unit) := do
  let all ← members p unit.definitions (name,symbol)
  group .entire symbol unit all noneProvided

abbrev Package (p : Checked) (name symbol : String) (unit : C.TranslationUnit) :=
  (cfg : Fields p name) × Image p name symbol unit cfg

def readGroup (p : Checked) (name symbol : String) (unit : C.TranslationUnit) : Result (Package p name symbol unit) := do
  let all ← members p unit.definitions (name,symbol)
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
    (need : (needed f pc (C.Views.Control.labels (C.Views.Control.copies f.worker) pc) ∧ loc = C.label pc) ∨ loc ∈ C.Views.Control.labels (C.Views.Control.copies f.worker) pc) :
    Landing cfg im.all f pc ins loc ∨ Provided rule f loc ins := by
  have hit := located site need
  obtain ⟨_,eq,rule⟩ := im.proofs f mem (pc,loc) hit
  cases Option.some.inj (site.symm.trans eq)
  exact rule

theorem Image.siteWith {pc : Nat} (mem : f ∈ im.all) (site : f.proc.code[pc]? = some ins) (live : C.Views.Control.Attached f.worker loc pc) :
    Landing cfg im.all f pc ins loc ∨ Provided rule f loc ins := by
  apply im.body mem site
  cases live.labels with
  | inl e => subst loc; exact .inl ⟨by simp [needed,labeled,live.present],rfl⟩
  | inr h => exact .inr h

theorem Image.callWith {pc : Nat} (mem : f ∈ im.all) (site : f.proc.code[pc]? = some (.step (.call target ts xs ws) y n)) :
    (∃ loc b, Rule name im.all f pc loc (.step (.call target ts xs ws) y n) b) ∨
      (∃ loc, Provided rule f loc (.step (.call target ts xs ws) y n)) := by
  have someRule {l} (h : At cfg im.all f pc (.step (.call target ts xs ws) y n) l) :
      ∃ loc b, Rule name im.all f pc loc (.step (.call target ts xs ws) y n) b := by
    obtain ⟨b,_,_,rule⟩ := h
    cases rule.action with | regular _ h => exact ⟨_,_,h⟩
  let op : Instr := .step (.call target ts xs ws) y n
  obtain ⟨loc,step⟩ : ∃ loc, Landing cfg im.all f pc op loc ∨ Provided rule f loc op := by
    cases names : C.Views.Control.labels (C.Views.Control.copies f.worker) pc with
    | nil => exact ⟨_,im.body mem site (.inl ⟨by simp [needed,site,names],rfl⟩)⟩
    | cons l _ => exact ⟨l,im.body mem site (.inr (by simp [names]))⟩
  rcases step with ordinary | given
  · left
    cases ordinary with
    | projected c => have bad := c.width site; cases bad
    | prepared _ _ _ h | direct h => exact someRule h
    | marked _ _ _ h => exact someRule h
    | opening _ _ _ _ h _ => exact someRule h
    | choose _ _ _ _ _ h _ => exact someRule h
  · exact .inr ⟨loc,given⟩

theorem Image.site (im : Image p name symbol unit cfg) {pc : Nat} (mem : f ∈ im.all)
    (site : f.proc.code[pc]? = some ins) (live : C.Views.Control.Attached f.worker loc pc) :
    Landing cfg im.all f pc ins loc :=
  (im.siteWith mem site live).resolve_right Provided.impossible

theorem Image.call (im : Image p name symbol unit cfg) {pc : Nat} (mem : f ∈ im.all)
    (site : f.proc.code[pc]? = some (.step (.call target ts xs ws) y n)) :
    ∃ loc b, Rule name im.all f pc loc (.step (.call target ts xs ws) y n) b :=
  (im.callWith mem site).resolve_right (fun ⟨_,h⟩ => h.impossible)

end Vive.Core.Native.ViewC.Group
