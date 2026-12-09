-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Group.Division
import Vive.Core.Native.ObjectC.Group.Singles
import Vive.Core.Native.ObjectC.Group.Routing
import Vive.Core.Native.ObjectC.Group.Packed
import Vive.Core.Native.ObjectC.Arrays.Rule
import Vive.Core.Native.ObjectC.Partition.Rule
import Vive.Core.IR.RecordForms.Check
import Vive.Core.Instantiation.ReachProof
import Vive.Core.Reference.Typing.Preservation
import Vive.Core.Native.ObjectC.Locals.Rule
import Vive.Core.Native.ScalarC.Workers

namespace Vive.Core.Native.ObjectC.Group
open C.Objects.Group (Statement)
variable {p : Checked} {u : C.TranslationUnit}

abbrev retains (all : List (Member p u)) (f : Member p u) (pc : Nat) (i : Instr) :=
  flow f.anchors pc i ∧ Partition.retains (f.scope (alignments all)) f.aliases pc i

abbrev freeAt (f : Member p u) (pc : Nat) (i : Option Nat) :=
  Locals.free (guards f.anchors pc) i ∧ (Partition.phase f.aliases pc).all (fun r => i != some r.owner)

abbrev sibling (f : Member p u) (pc : Nat) (op : Core.Op) := freeAt f pc (Arrays.second op)

inductive Rule (root : String) (all : List (Member p u)) (f : Member p u) (pc : Nat) : Instr → Statement → Prop where
  | simple (form : extra (f.scope (alignments all)) y n t op) (next : retains all f pc (.step op y n)) :
      Rule root all f pc (.step op y n) (.atom t)
  | divides {words : ScalarC.Workers.Bounds f.proc} (form : Divides words pc (f.scope (alignments all)) q r a b y n frag)
      (next : retains all f pc (.step (.divmod q r a b) y n)) (quot : freeAt f pc (some q)) (rem : freeAt f pc (some r)) :
      Rule root all f pc (.step (.divmod q r a b) y n) (.atom (.fragment frag))
  | field (part : Partition.Rule (f.scope (alignments all)) f.aliases pc (guards f.anchors pc) op y stmt)
      (keep : guards f.anchors pc ⊆ guards f.anchors y) : Rule root all f pc (.step op y n) stmt
  | packed (plan : ViewC.Group.AccessPlan p root f.proc) (ok : permitted plan (f.scope (alignments all)) pc t y n op)
      (next : retains all f pc (.step op y n)) : Rule root all f pc (.step op y n) (.atom (.packed t))
  | fault (status : f.worker.signed) : Rule root all f pc .fault .fault
  | array (next : retains all f pc (.step op y n)) (another : sibling f pc op)
      (ok : Arrays.Rule f.worker.registry (f.scope (alignments all)) op (C.label y) (C.label n) t) :
      Rule root all f pc (.step op y n) (.local_ (.sequence t))
  | access (ok : Locals.Rule (f.scope (alignments all)) op (C.label y) (C.label n) b)
      (next : retains all f pc (.step op y n)) : Rule root all f pc (.step op y n) (.local_ b)
  | atom (next : retains all f pc i) (ok : Machine.Rule f.proc pc (f.scope (alignments all)) i b) : Rule root all f pc i (.atom b)
  | call {site : C.Objects.Group.Invocation} (g : Member p u) (known : g ∈ all) (pass : Edge f g (alignments all) site args ws y n) (safe : pass.permits pc) :
      Rule root all f pc (.step (.call g.key.1 [] args ws) y n) (.call site g.worker.signed)

private def ordinary (all : List (Member p u)) (f : Member p u) (analysis : Machine.Analysis f.proc)
    (plan : ViewC.Group.AccessPlan p root f.proc)
    (pc : Nat) (ins : Instr) (body : Statement) : Result (PLift (Rule root all f pc ins body)) :=
  match body,ins with
  | .atom (.fragment frag),.step (.divmod q r a b) y n =>
    if h : retains all f pc (.step (.divmod q r a b) y n) ∧ freeAt f pc (some q) ∧ freeAt f pc (some r) then
      match division plan.stored pc (f.scope (alignments all)) q r a b y n frag with
      | some valid => .ok ⟨.divides valid.down h.1 h.2.1 h.2.2⟩
      | none => .error "different division outputs or operands"
    else .error "division could overwrite a borrowed home"
  | .fault,.fault => if ok : f.worker.signed then .ok ⟨.fault ok⟩ else .error "unsigned fault return"
  | .local_ (.sequence t),.step op y n =>
    if h : retains all f pc (.step op y n) ∧ sibling f pc op then
      match Arrays.inspect f.worker.registry (f.scope (alignments all)) (C.label y) (C.label n) op t with
      | some ok => .ok ⟨.array h.1 h.2 ok.down⟩
      | none => .error "different array extent or element"
    else .error "array access could overwrite a borrowed home"
  | .local_ b,.step op y n =>
    if next : retains all f pc (.step op y n) then
      match Locals.inspect (f.scope (alignments all)) (C.label y) (C.label n) op b with
      | some ok => .ok ⟨.access ok.down next⟩
      | none => .error "C aggregate access differs from the source"
    else .error "missing local pointer provenance"
  | .atom (.packed t),.step op y n =>
    if ok : permitted plan (f.scope (alignments all)) pc t y n op ∧ retains all f pc (.step op y n) then
      .ok ⟨.packed plan ok.1 ok.2⟩
    else .error "different packed access or missing extent proof"
  | .atom b,i =>
    if next : retains all f pc i then
      match Machine.rule analysis pc (f.scope (alignments all)) i b with
      | some ok => .ok ⟨.atom next ok.down⟩
      | none => .error "C instruction differs from the source"
    else .error "missing local pointer provenance"
  | .call site mode,.step (.call name [] args ws) y n =>
    match found : all.find? (·.key == (name,site.symbol)) with
    | none => .error s!"missing callee {site.symbol}"
    | some g => do
      let pass ← edge f g (alignments all) site args ws y n
      have eq : g.key = (name,site.symbol) := by simpa using List.find?_some found
      have id : g.key.1 = name := congrArg Prod.fst eq
      if safe : pass.permits pc then
        if sign : g.worker.signed = mode then return ⟨sign ▸ id ▸ Rule.call g (List.mem_of_find?_eq_some found) pass safe⟩
        else throw "missing or mismatched signed status handler"
      else throw "call could write a borrowed home"
  | _,_ => .error "different call site"

private def simpleRule (all : List (Member p u)) (f : Member p u) (pc : Nat) (op : Core.Op) (y n : Nat) :
    (body : Statement) → Option (PLift (Rule root all f pc (.step op y n) body))
  | .atom t =>
    if form : extra (f.scope (alignments all)) y n t op ∧ retains all f pc (.step op y n) then
      some ⟨.simple form.1 form.2⟩ else none
  | _ => none

private def certify (all : List (Member p u)) (f : Member p u) (analysis : Machine.Analysis f.proc)
    (plan : ViewC.Group.AccessPlan p root f.proc)
    (pc : Nat) (ins : Instr) (body : Statement) : Result (PLift (Rule root all f pc ins body)) :=
  match ins with
  | .step op y n => do
    if let some r := simpleRule all f pc op y n body then return r
    if let some r := Partition.check (f.scope (alignments all)) f.aliases pc (guards f.anchors pc) y op body then
      if h : guards f.anchors pc ⊆ guards f.anchors y then return ⟨.field r.down h⟩
      else throw "missing pointer across a partition"
    ordinary all f analysis plan pc (.step op y n) body
  | i => ordinary all f analysis plan pc i body

def Site (root : String) (all : List (Member p u)) (f : Member p u) (pc : Nat) :=
  ∃ ins stmt, f.proc.code[pc]? = some ins ∧ C.Objects.Group.lookup f.worker (C.label pc) = some stmt ∧
    Rule root all f pc ins stmt

def Landing (root : String) (all : List (Member p u)) (f : Member p u) (pc : Nat) :=
  Site root all f pc ∨ f.proc.code[pc]? = some (.ret false) ∧ ∃ plan : ViewC.Group.AccessPlan p root f.proc, excluded plan pc

private def check (all : List (Member p u)) (f : Member p u) (analysis : Machine.Analysis f.proc)
    (plan : ViewC.Group.AccessPlan p root f.proc)
    (pc : Nat) : Result (PLift (Landing root all f pc)) :=
  match a : f.proc.code[pc]?, b : C.Objects.Group.lookup f.worker (C.label pc) with
  | some i,some stmt => do
    let rule ← (certify all f analysis plan pc i stmt).mapError (fun e => s!"{f.key.1}:{pc}: {e}")
    return ⟨.inl ⟨i,stmt,a,b,rule.down⟩⟩
  | some (.ret false),none =>
    if h : excluded plan pc then .ok ⟨.inr ⟨a,plan,h⟩⟩
    else .error s!"{f.key.1}:{pc}: missing reachable refusal"
  | _,_ => .error s!"{f.key.1}:{pc}: unrecognized or missing block"

def positions (q : CheckedProc) :=
  let bits := q.reachableMask.toOption.getD #[]
  (List.range q.code.size).filter (fun pc => bits[pc]?.getD false)

private theorem included (ran : q.reachableMask = .ok bits) (visited : ProcFlow.Visited q.code pc) :
    pc ∈ positions q := by
  obtain ⟨size,live⟩ := CheckedProc.reachableMask_exact ran
  have at_ := (live pc).mpr visited
  have bound : pc < q.code.size := by rw [←size]; exact (Array.getElem?_eq_some_iff.mp at_).1
  simp [positions,ran,Except.toOption,at_,bound]

def Complete (root : String) (all : List (Member p u)) (f : Member p u) := ∀ pc, ProcFlow.Visited f.proc.code pc → Landing root all f pc

private def certifyBody (ctx : Thunk (ViewC.Group.Extents p root)) (all : List (Member p u)) (f : Member p u) : Result (PLift (Complete root all f)) := do
  match ran : f.proc.reachableMask with
  | .error why => throw why
  | .ok _ =>
    let plan := ViewC.Group.accessPlan ctx (ScalarC.Workers.bounds f.proc)
    let cases_ ← ScalarC.Workers.each (check all f {} plan) (positions f.proc)
    return ⟨fun pc visited => cases_.down pc (included ran visited)⟩

def represented (rs : List Record) := RecordForms rs ∧ Reference.Typed.WordTags rs
instance : Decidable (represented rs) := by unfold represented RecordForms Reference.Typed.WordTags; infer_instance

/-- The named definitions reached by following the actual invocation
    symbols through the complete translation unit. -/
structure Image (p : Checked) (root symbol : String) (u : C.TranslationUnit) where
  records : represented p.records
  all : List (Member p u)
  top : Member p u
  first : top ∈ all
  key : top.key = (root,symbol)
  checked : ∀ f ∈ all, Complete root all f

def inspect (p : Checked) (root symbol : String) (u : C.TranslationUnit) : Result (Image p root symbol u) := do
  let ⟨forms⟩ ← if h : represented p.records then pure (PLift.up h) else throw "invalid record declaration"
  let all ← members p u (root,symbol)
  match first : all.find? (·.key == (root,symbol)) with
  | none => throw "missing root worker"
  | some f =>
    let ctx := Thunk.mk fun _ => ViewC.Group.extents p root
    let valid ← ScalarC.Workers.each (certifyBody ctx all) all
    return ⟨forms,all,f,List.mem_of_find?_eq_some first,by simpa using List.find?_some first,valid.down⟩

variable (im : Image p root sym u)
abbrev Image.proc := im.top.proc
abbrev Image.worker := im.top.worker
abbrev Image.context (f : Member p u) := f.scope (alignments im.all)
abbrev Image.scope := im.context im.top

theorem Image.named : p.findProc? root = some im.proc := by simpa [im.key] using im.top.found
theorem Image.parsed : C.Objects.Machine.parse u sym = some im.worker := by simpa [im.key] using im.top.parsed

theorem Image.site {pc : Nat} (member : f ∈ im.all) (visited : ProcFlow.Visited f.proc.code pc) (site : f.proc.code[pc]? = some ins) (required : ins ≠ .ret false) :
    ∃ b, C.Objects.Group.lookup f.worker (C.label pc) = some b ∧ Rule root im.all f pc ins b := by
  rcases im.checked f member pc visited with ⟨_,b,read,where_,rule⟩ | ⟨no,_⟩
  case inr => exact (required (Option.some.inj (site.symm.trans no))).elim
  cases Option.some.inj (site.symm.trans read)
  exact ⟨b,where_,rule⟩

end Vive.Core.Native.ObjectC.Group
