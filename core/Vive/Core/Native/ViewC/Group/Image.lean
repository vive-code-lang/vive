-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Fields
import Vive.Core.Native.ViewC.Group.Scalars
import Vive.C.Scalar.Header.WordHelper
import Vive.Core.Native.ScalarC.Workers

/-! Read the ordinary workers reachable from the actual public call
    by pairs of source and C names. Recursive edges require one
    instance of the proof per pair. -/
namespace Vive.Core.Native.ViewC.Group
open C.Views (Block)
open Analysis.Reachable
variable {p : Checked} {texts : List String}

private def Member.children (f : Member p texts) : List Version :=
  f.alternate.toList ++ f.proc.code.toList.zipIdx.filterMap fun (ins,pc) => do
    let .step (.call name ..) .. := ins | none
    let .call site ← f.worker.fetch (C.label pc) | none
    return ((name,site.symbol),[])

private def members (p : Checked) (texts : List String) (root : Key) : Result (List (Member p texts)) := do
  let idx := C.Views.Program.index texts
  let get := fun k : Version => member p idx k.1 k.2
  let keys ← reachableFromRoots [(root,[])] (fun k => (get k).map Member.children)
  keys.mapM get

inductive Rule (name : String) (members : List (Member p texts)) (f : Member p texts) (pc : Nat) : Instr → Block → Prop where
  | plain (h : ViewC.block f.worker.vars ins b) : Rule name members f pc ins b
  | scalar (ctx : Incoming p name f.proc) (h : ScalarWith ctx.rows f.proc pc f.worker.vars ins b) : Rule name members f pc ins b
  | loan (h : loan f.proc f.worker.vars y op b) : Rule name members f pc (.step op y n) b
  | access (plan : AccessPlan p name f.proc) (h : permitted plan pc f.worker.vars op y n cond_ t f.gates) :
      Rule name members f pc (.step op y n) (.byte cond_ t)
  | field (plan : AccessPlan p name f.proc) (h : permittedField plan pc f.worker.vars op y n t f.gates) :
      Rule name members f pc (.step op y n) (.packed t)
  | call (child : Member p texts) (known : child ∈ members) (path : Bridge f child site xs ws y n) :
      Rule name members f pc (.step (.call child.key.1 [] xs ws) y n) (.call site)

private def check (all : List (Member p texts)) (f : Member p texts) (plan : AccessPlan p root f.proc) (pc : Nat) (ins : Instr) (b : Block) :
    Result (PLift (Rule root all f pc ins b)) :=
  match ins,b with
  | .step (.call name [] xs ws) y n,.call site =>
    match found : all.find? (·.version == ((name,site.symbol),[])) with
    | none => .error s!"missing callee {site.symbol}"
    | some child => do
      let route ← bridge f child site xs ws y n
      have key : child.version = ((name,site.symbol),[]) := by simpa using List.find?_some found
      have named : child.key.1 = name := congrArg (·.1.1) key
      return ⟨named ▸ Rule.call child (List.mem_of_find?_eq_some found) route⟩
  | .step op y n,.byte cond_ t =>
    if h : permitted plan pc f.worker.vars op y n cond_ t f.gates then .ok ⟨.access plan h⟩
    else .error "unproved byte access"
  | .step op y n,.packed t =>
    if h : permittedField plan pc f.worker.vars op y n t f.gates then .ok ⟨.field plan h⟩
    else .error "unproved packed access"
  | ins,b =>
    if matched : ViewC.block f.worker.vars ins b then .ok ⟨.plain matched⟩
    else if let some h := inspectScalarWith plan.words.rows plan.stored pc f.worker.vars ins b then .ok ⟨.scalar plan.words h.down⟩
    else match ins with
      | .step op y _ => if h : loan f.proc f.worker.vars y op b then .ok ⟨.loan h⟩ else .error "unrecognized block"
      | _ => .error "unrecognized block"

inductive Action (r : BitDemand.Flow.Reads) (root : String) (all : List (Member p texts)) (f : Member p texts)
    (pc : Nat) : Instr → Block → Prop where
  | regular (intact : BitDemand.Flow.original r f.proc.decl.name pc ins) (step : Rule root all f pc ins b) :
      Action r root all f pc ins b
  | selected (plan : AccessPlan p root f.proc) (h : permittedRead r f plan pc dst src index l y n t) :
      Action r root all f pc (.step (.byteLoad dst src index l) y n) (.packed t)

def RuleAt (cfg : Fields p root) (all : List (Member p texts)) (f : Member p texts) (pc : Nat) :=
  match cfg with
  | .entire => Rule root all f pc
  | .chosen r _ => Action r root all f pc

theorem RuleAt.action {cfg : Fields p root} {f : Member p texts} (r : RuleAt cfg all f pc ins b) :
    Action cfg.read root all f pc ins b := by
  cases cfg
  · exact .regular (fun _ _ => rfl) r
  · exact r

private def checkAt (cfg : Fields p root) (all : List (Member p texts)) (f : Member p texts)
    (plan : AccessPlan p root f.proc) (pc : Nat) (ins : Instr) (b : Block) :
    Result (PLift (RuleAt cfg all f pc ins b)) :=
  match cfg with
  | .entire => check all f plan pc ins b
  | .chosen r _ => do
    if same : BitDemand.Flow.original r f.proc.decl.name pc ins then
      let h ← check all f plan pc ins b
      return ⟨.regular same h.down⟩
    match ins,b with
    | .step (.byteLoad dst src index l) y n,.packed t =>
      if h : permittedRead r f plan pc dst src index l y n t then return ⟨.selected plan h⟩
      else throw "unproved shortened field access"
    | _,_ => throw "inconsistent selected field"

def Point (root : String) (all : List (Member p texts)) (f : Member p texts) (pc : Nat)
    (cfg : Fields p root := .entire) :=
  ∃ i b, f.proc.code[pc]? = some i ∧ f.worker.fetch (C.label pc) = some b ∧ RuleAt cfg all f pc i b

private def point (cfg : Fields p root) (all : List (Member p texts)) (f : Member p texts) (plan : AccessPlan p root f.proc) (pc : Nat) : Result (PLift (Point root all f pc cfg)) :=
  match a : f.proc.code[pc]?, b : f.worker.fetch (C.label pc) with
  | some i,some body => do
    let rule ← (checkAt cfg all f plan pc i body).mapError (fun e => s!"{f.key.1}:{pc}: {e}")
    return ⟨i,body,a,b,rule.down⟩
  | _,_ => .error s!"{f.key.1}:{pc}: missing block"

private def needed (f : Member p texts) (pc : Nat) :=
  labeled f pc || (f.proc.code[pc]? matches some (.step (.call ..) ..))

def positions (f : Member p texts) := (List.range f.proc.code.size).filter (needed f)

structure Image (p : Checked) (name symbol : String) (unit : C.TranslationUnit) (cfg : Fields p name := .entire) where
  all : List (Member p unit.definitions)
  top : Member p unit.definitions
  first : top ∈ all
  key : top.key = (name,symbol)
  direct : top.gates = []
  choices : ∀ f ∈ all, Dispatches all f
  aliases : ∀ f ∈ all, C.Views.Loans.declared unit.declarations f.worker
  helpers : ∀ f ∈ all, C.Scalar.WordHelper.Linked unit.declarations f.worker.helpers
  proofs : ∀ f ∈ all, ∀ pc ∈ positions f, Point name all f pc cfg

private def group (cfg : Fields p name) (symbol : String) (unit : C.TranslationUnit)
    (all : List (Member p unit.definitions)) : Result (Image p name symbol unit cfg) := do
  match found : all.find? (·.version == ((name,symbol),[])) with
  | none => throw "missing root worker"
  | some top =>
    have key : top.version = ((name,symbol),[]) := by simpa using List.find?_some found
    let choices ← ScalarC.Workers.each (dispatches all) all
    let words := incoming p name
    let ctx := Thunk.mk fun _ => extents p name
    let rules ← ScalarC.Workers.each (fun f =>
      let plan := accessPlan ctx (ScalarC.Workers.bounds f.proc) (words f.proc)
      ScalarC.Workers.each (point cfg all f plan) (positions f)) all
    if links : (∀ f ∈ all, C.Views.Loans.declared unit.declarations f.worker) ∧
        (∀ f ∈ all, C.Scalar.WordHelper.Linked unit.declarations f.worker.helpers) then
      return ⟨all,top,List.mem_of_find?_eq_some found,congrArg Prod.fst key,congrArg Prod.snd key,choices.down,links.1,links.2,rules.down⟩
    throw "missing or unproved C word helper"

def inspect (p : Checked) (name symbol : String) (unit : C.TranslationUnit) : Result (Image p name symbol unit) := do
  let all ← members p unit.definitions (name,symbol)
  group .entire symbol unit all

abbrev Package (p : Checked) (name symbol : String) (unit : C.TranslationUnit) :=
  (cfg : Fields p name) × Image p name symbol unit cfg

def readGroup (p : Checked) (name symbol : String) (unit : C.TranslationUnit) : Result (Package p name symbol unit) := do
  let all ← members p unit.definitions (name,symbol)
  let cfg ← fields p name all
  return ⟨cfg,← group cfg symbol unit all⟩

variable {cfg : Fields p name} (im : Image p name symbol unit cfg)

abbrev Image.proc := im.top.proc
abbrev Image.definition := im.top.definition

theorem Image.found : p.findProc? name = some im.proc := by simpa [im.key] using im.top.found
theorem Image.resolved : C.Views.Program.resolve unit.definitions symbol = some im.definition.func := by
  have key : im.top.key.2 = symbol := congrArg Prod.snd im.key
  exact (congrArg (C.Views.Program.resolve unit.definitions) key.symm).trans im.top.definition.selected

private theorem Image.body {pc : Nat} (mem : f ∈ im.all) (site : f.proc.code[pc]? = some ins) (need : needed f pc) :
    ∃ b, f.worker.fetch (C.label pc) = some b ∧ RuleAt cfg im.all f pc ins b := by
  obtain ⟨_,b,eq,got,rule⟩ := im.proofs f mem pc (List.mem_filter.mpr ⟨List.mem_range.mpr (Array.getElem?_eq_some_iff.mp site).1,need⟩)
  cases Option.some.inj (site.symm.trans eq)
  exact ⟨b,got,rule⟩

theorem Image.site {pc : Nat} (mem : f ∈ im.all) (site : f.proc.code[pc]? = some ins) (live : labeled f pc) :
    ∃ b, f.worker.fetch (C.label pc) = some b ∧ RuleAt cfg im.all f pc ins b :=
  im.body mem site (by simp [needed,live])

theorem Image.call {pc : Nat} (mem : f ∈ im.all) (site : f.proc.code[pc]? = some (.step (.call target ts xs ws) y n)) :
    ∃ b, f.worker.fetch (C.label pc) = some b ∧ Rule name im.all f pc (.step (.call target ts xs ws) y n) b := by
  obtain ⟨b,got,rule⟩ := im.body mem site (by simp [needed,site])
  cases rule.action with | regular _ h => exact ⟨b,got,h⟩

end Vive.Core.Native.ViewC.Group
