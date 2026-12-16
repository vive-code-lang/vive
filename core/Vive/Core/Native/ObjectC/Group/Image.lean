-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Group.Division
import Vive.Core.Native.ObjectC.Group.Singles
import Vive.Core.Native.ObjectC.Group.Routing
import Vive.Core.Native.ObjectC.Arrays.Rule
import Vive.Core.Native.ObjectC.Partition.Rule
import Vive.Core.IR.RecordForms.Check
import Vive.Core.Instantiation.ReachProof
import Vive.Core.Reference.Typing.Preservation
import Vive.Core.Native.ObjectC.Locals.Rule
import Vive.Core.Native.WorkerIndex
import Vive.Certification.Traversal

namespace Vive.Core.Native.ObjectC.Group
open C.Objects.Group (Statement)
variable {p : Checked} {u : C.TranslationUnit}

abbrev readsAt (ctx : Machine.Scope) (t : Plan) (pc : Nat) (op : Core.Op) (y n : Nat)
    (given : Bool → Option Nat) (src := Locals.operand op) :=
  Locals.readable ctx (needs t pc) src ∧ newHomes ctx t pc op y n src (Arrays.second op) given

abbrev retains (all : List (Member p u)) (f : Member p u) (pc : Nat) (i : Instr)
    (given : Bool → Option Nat := fun _ => none) :=
  flow f.anchors pc i given ∧ Partition.retains (f.scope (alignments all)) f.aliases pc i

abbrev freeAt (f : Member p u) (pc : Nat) (i : Option Nat) :=
  Locals.free (guards f.anchors pc) i ∧ (Partition.phase f.aliases pc).all (fun r => i != some r.owner)

abbrev sibling (f : Member p u) (pc : Nat) (op : Core.Op) := freeAt f pc (Arrays.second op)

/-- A member write must keep the layout on both edges. A separate
    result must preserve the opened record and outstanding loans. -/
abbrev memberStep (ctx : Machine.Scope) (all : List (Member p u)) (f : Member p u) (pc : Nat)
    (row : Partition.Layout) (slot d : Nat) (x : C.Objects.Locals.Member) (domain : IntDomain) (op : Core.Op) (y n : Nat) :=
  (slot = d ∧ Partition.destination f.aliases (guards f.anchors pc) y n row d x domain ∧
    ∀ ok : Bool, carries f.anchors pc (if ok then y else n) (guards f.anchors pc)) ∨
  (Partition.source ctx row slot d x domain ∧ retains all f pc (.step op y n))

inductive Rule (root : String) (all : List (Member p u)) (f : Member p u) (pc : Nat) : Instr → Statement → Prop where
  | divides {words : ScalarC.Workers.Bounds f.proc} (form : Divides words pc (f.scope (alignments all)) q r a b y n frag)
      (next : retains all f pc (.step (.divmod q r a b) y n)) (quot : freeAt f pc (some q)) (rem : freeAt f pc (some r)) :
      Rule root all f pc (.step (.divmod q r a b) y n) (.atom (.fragment frag))
  | cell {edge : Option String}
      (elem : Partition.element (f.scope (alignments all)) (Partition.phase f.aliases pc) slot x count t)
      (dst : (f.scope (alignments all)).kind i = .reference t)
      (idx : (f.scope (alignments all)).words.arg j = some term)
      (test : Locals.cellEdge count j (C.label n) edge ∨
        edge = none ∧ knownCell (ElementCheck.sites f.proc) pc)
      (read : readsAt (f.scope (alignments all)) f.anchors pc (.borrowCell i x.slot j) y n (fun ok => if ok then some i else none) (some slot))
      (pin : flow f.anchors pc (.step (.borrowCell i x.slot j) y n) (fun ok => if ok then some i else none))
      (keep : Partition.retains (f.scope (alignments all)) f.aliases pc (.step (.borrowCell i slot j) y n)) :
      Rule root all f pc (.step (.borrowCell i slot j) y n) (.local_ (.cell i x term count t.layout.size (C.label y) edge))
  | numeric (row : Partition.Layout) (slot : Nat) (hit : Partition.phase f.aliases pc = some row)
      (site : memberStep (f.scope (alignments all)) all f pc row slot d x domain op y n)
      (step_ : Partition.MemberUpdate (f.scope (alignments all)) f.proc pc slot d y n x domain op frag) :
      Rule root all f pc (.step op y n) (.local_ (.integer x frag))
  | test (row : Partition.Layout) (slot : Nat) (hit : Partition.phase f.aliases pc = some row)
      (read : ¬x.writing) (wide : x.rep = IntDomain.word.rep) (site : Partition.position row slot x)
      (form : Partition.test (f.scope (alignments all)) slot x fn a b y n = some frag)
      (keep : retains all f pc (.step (.cmp fn a b) y n)) :
      Rule root all f pc (.step (.cmp fn a b) y n) (.local_ (.integer x frag))
  | field (part : Partition.Rule (f.scope (alignments all)) f.aliases pc (guards f.anchors pc) op y stmt)
      (keep : carries f.anchors pc y (guards f.anchors pc)) : Rule root all f pc (.step op y n) stmt
  | single (plan : ViewC.Group.AccessPlan p root f.proc) (ok : permitted plan (f.scope (alignments all)) pc t y n op)
      (next : retains all f pc (.step op y n)) : Rule root all f pc (.step op y n) (.atom t)
  | fault (status : f.worker.signed) : Rule root all f pc .fault .fault
  | array (read : readsAt (f.scope (alignments all)) f.anchors pc op y n (fun ok => (C.Objects.Locals.Block.sequence t).gives ok))
      (next : retains all f pc (.step op y n) (fun ok => (C.Objects.Locals.Block.sequence t).gives ok)) (another : sibling f pc op)
      (test : t.unchecked → knownBorrow f.proc (ElementCheck.sites f.proc) pc op)
      (ok : Arrays.Rule f.worker.registry (f.scope (alignments all)) op (C.label y) (C.label n) t) :
      Rule root all f pc (.step op y n) (.local_ (.sequence t))
  | access (read : readsAt (f.scope (alignments all)) f.anchors pc op y n (fun ok => b.gives ok))
      (ok : Locals.Rule (f.scope (alignments all)) op (C.label y) (C.label n) b)
      (next : retains all f pc (.step op y n) (fun ok => b.gives ok)) : Rule root all f pc (.step op y n) (.local_ b)
  | atom (next : retains all f pc i) (ok : Machine.Rule f.proc pc (f.scope (alignments all)) i b) : Rule root all f pc i (.atom b)
  | call {site : C.Objects.Group.Invocation} (g : Member p u) (known : g ∈ all) (pass : Edge f g (alignments all) site args ws y n) (safe : pass.permits pc) :
      Rule root all f pc (.step (.call g.key.1 [] args ws) y n) (.call site g.worker.signed)

/-- Reuse one slot layout and the same group requirements at every
    site. The rules still refer to the member's declared scope. -/
private structure Frame (root : String) (all : List (Member p u)) (f : Member p u) where
  scope : Machine.Scope
  exact : scope = f.scope (alignments all)
  plan : ViewC.Group.AccessPlan p root f.proc
  callees : WorkerIndex (·.key) all
  cells : CellSites f.proc

private def Frame.retention (frame : Frame root all f) (pc : Nat) (i : Instr)
    (given : Bool → Option Nat) : Decidable (retains all f pc i given) :=
  decidable_of_iff (flow f.anchors pc i given ∧ Partition.retains frame.scope f.aliases pc i)
    (by simp only [frame.exact,retains])

private def memberRule (frame : Frame root all f) (pc y n : Nat) (row : Partition.Layout) (slot : Nat)
    (hit : Partition.phase f.aliases pc = some row) (x : C.Objects.Locals.Member) (op : Core.Op) (body : C.Scalar.Fragment) :
    Option (PLift (Rule root all f pc (.step op y n) (.local_ (.integer x body)))) :=
  letI := frame.retention
  match op,body with
  | .scalar d (.integer op a b),frag => do
    if h : memberStep frame.scope all f pc row slot d x op.dst (.scalar d (.integer op a b)) y n ∧
        Partition.inputs frame.scope slot x op a b then
      let valid ← Partition.calculate frame.scope slot d op a b y n x frag
      return ⟨.numeric row slot hit (frame.exact ▸ h.1) (frame.exact ▸ .integer h.2 valid.down)⟩
    none
  | .cmp fn a b,frag => do
    if h : ¬x.writing ∧ x.rep = IntDomain.word.rep ∧ Partition.position row slot x ∧
        Partition.test frame.scope slot x fn a b y n = some frag ∧ retains all f pc (.step (.cmp fn a b) y n) then
      return ⟨.test row slot hit h.1 h.2.1 h.2.2.1 (frame.exact ▸ h.2.2.2.1) h.2.2.2.2⟩
    none
  | op,frag => words op frag
where
  words (op : Core.Op) (frag : C.Scalar.Fragment) :
      Option (PLift (Rule root all f pc (.step op y n) (.local_ (.integer x frag)))) :=
    letI := frame.retention
    match frag with
    | ⟨[],[.assign (.outer dst) value],label⟩ => do
      let w ← ScalarC.Workers.writes op
      if h : memberStep frame.scope all f pc row slot w.dst x .word op y n ∧
          x.rep = IntDomain.word.rep ∧ (Partition.homes frame.scope slot x).place w.dst = some dst ∧ C.label y = label then
        let homes := Partition.wordHomes frame.scope slot x
        let expr ← ScalarC.Workers.checkTarget frame.plan.stored pc homes homes w.formula value
        return ⟨.numeric row slot hit (frame.exact ▸ h.1) (frame.exact ▸ (by
          rw [←h.2.2.2]
          obtain ⟨d,form,e⟩ := w
          cases e
          exact .word form h.2.1 h.2.2.1 expr.down))⟩
      none
    | _ => none

private def ordinary (frame : Frame root all f) (pc : Nat) (ins : Instr) (body : Statement) :
    Result (PLift (Rule root all f pc ins body)) :=
  letI := frame.retention
  match body,ins with
  | .atom (.fragment frag),.step (.divmod q r a b) y n =>
    if h : retains all f pc (.step (.divmod q r a b) y n) ∧ freeAt f pc (some q) ∧ freeAt f pc (some r) then
      match division frame.plan.stored pc frame.scope q r a b y n frag with
      | some valid => .ok ⟨.divides (frame.exact ▸ valid.down) h.1 h.2.1 h.2.2⟩
      | none => .error "different division outputs or operands"
    else .error "division could overwrite a borrowed home"
  | .fault,.fault => if ok : f.worker.signed then .ok ⟨.fault ok⟩ else .error "unsigned fault return"
  | .local_ (.sequence t),.step op y n =>
    if h : readsAt frame.scope f.anchors pc op y n (fun ok => (C.Objects.Locals.Block.sequence t).gives ok) ∧
        retains all f pc (.step op y n) (fun ok => (C.Objects.Locals.Block.sequence t).gives ok) ∧ sibling f pc op then
      if test : t.unchecked → knownBorrow f.proc frame.cells.get.val pc op then
        match Arrays.inspect f.worker.registry frame.scope (C.label y) (C.label n) op t with
        | some ok => .ok ⟨.array (frame.exact ▸ h.1) h.2.1 h.2.2 (frame.cells.get.property ▸ test) (frame.exact ▸ ok.down)⟩
        | none => .error "different array extent or element"
      else .error "unchecked slice index lacks a range proof"
    else .error "array access could overwrite a borrowed home"
  | .local_ (.integer x frag),.step op y n =>
    match hit : Partition.phase f.aliases pc with
    | none => .error "missing record partition"
    | some row => do
      let some slot := Partition.fieldSlot? row x | throw "different record member"
      let some rule := memberRule frame pc y n row slot hit x op frag | throw "different operation or borrowed member"
      return rule
  | .local_ b,.step op y n =>
    if next : readsAt frame.scope f.anchors pc op y n (fun ok => b.gives ok) ∧
        retains all f pc (.step op y n) (fun ok => b.gives ok) then
      match Locals.inspect frame.scope (C.label y) (C.label n) op b with
      | some ok => .ok ⟨.access (frame.exact ▸ next.1) (frame.exact ▸ ok.down) next.2⟩
      | none => .error "C aggregate access differs from the source"
    else .error "missing local pointer provenance"
  | .atom b,i =>
    if next : retains all f pc i then
      match Machine.rule frame.plan.stored pc frame.scope i b with
      | some ok => .ok ⟨.atom next (frame.exact ▸ ok.down)⟩
      | none => match i,next with
        | .step op y n,keep =>
          if form : permitted frame.plan frame.scope pc b y n op then
            .ok ⟨.single frame.plan (frame.exact ▸ form) keep⟩
          else .error "C step differs from the source or lacks a range proof"
        | _,_ => .error "C instruction differs from the source"
    else .error "missing local pointer provenance"
  | .call site mode,.step (.call name [] args ws) y n =>
    match frame.callees.lookup (name,site.symbol) with
    | none => .error s!"missing callee {site.symbol}"
    | some ⟨g,known,eq⟩ => do
      let pass ← edge f g frame.scope.alignments site args ws y n
      have id : g.key.1 = name := congrArg Prod.fst eq
      if safe : pass.permits pc then
        if sign : g.worker.signed = mode then
          return ⟨by
            obtain ⟨_,rfl,_,_,_⟩ := frame
            exact sign ▸ id ▸ Rule.call g known pass safe⟩
        else throw "missing or mismatched signed status handler"
      else throw "call could write a borrowed home"
  | _,_ => .error "different call site"

private def cell (frame : Frame root all f) (pc y n : Nat) :
    (op : Core.Op) → (body : Statement) → Option (PLift (Rule root all f pc (.step op y n) body))
  | .borrowCell dst slot j,.local_ (.cell i x term count width yes no) =>
    match typed : frame.scope.kind i with
    | .reference t =>
      if h : Partition.element frame.scope (Partition.phase f.aliases pc) slot x count t ∧
          frame.scope.words.arg j = some term ∧ readsAt frame.scope f.anchors pc (.borrowCell i x.slot j) y n (fun ok => if ok then some i else none) (some slot) ∧
          flow f.anchors pc (.step (.borrowCell i x.slot j) y n) (fun ok => if ok then some i else none) ∧
          Partition.retains frame.scope f.aliases pc (.step (.borrowCell i slot j) y n) ∧
          dst = i ∧ width = t.layout.size ∧ yes = C.label y ∧
          (Locals.cellEdge count j (C.label n) no ∨ no = none ∧ knownCell frame.cells.get.val pc) then
        some ⟨by
          obtain ⟨elem,idx,read,pin,keep,rfl,rfl,rfl,test⟩ := h
          rw [frame.cells.get.property] at test
          exact .cell (frame.exact ▸ elem) (frame.exact ▸ typed) (frame.exact ▸ idx) test (frame.exact ▸ read) pin (frame.exact ▸ keep)⟩
      else none
    | _ => none
  | _,_ => none

private def certify (frame : Frame root all f) (pc : Nat) (ins : Instr) (body : Statement) :
    Result (PLift (Rule root all f pc ins body)) :=
  match ins with
  | .step op y n => do
    if let some r := cell frame pc y n op body then return r
    if let some r := Partition.check frame.scope f.aliases pc (guards f.anchors pc) y op body then
      if h : carries f.anchors pc y (guards f.anchors pc) then return ⟨.field (frame.exact ▸ r.down) h⟩
      else throw "missing pointer across a partition"
    ordinary frame pc (.step op y n) body
  | i => ordinary frame pc i body

def Site (root : String) (all : List (Member p u)) (f : Member p u) (pc : Nat) :=
  ∃ ins stmt, f.proc.code[pc]? = some ins ∧ C.Objects.Group.lookup f.worker (C.label pc) = some stmt ∧
    Rule root all f pc ins stmt

/-- Callee lookup and fault unwinding need explicit sites. Every
    other missing label requires proof that no edge can reach it. -/
def omittable (ins : Instr) :=
  !(ins matches .fault | .step (.call ..) ..)

def Landing (root : String) (all : List (Member p u)) (f : Member p u) (pc : Nat) :=
  Site root all f pc ∨ f.proc.code[pc]?.any omittable ∧ ∃ (plan : ViewC.Group.AccessPlan p root f.proc) (cells : CellSites f.proc), excluded plan cells pc

private def check (frame : Frame root all f) (pc : Nat) : Result (PLift (Landing root all f pc)) :=
  match a : f.proc.code[pc]?, b : C.Objects.Group.lookup f.worker (C.label pc) with
  | some i,some stmt => do
    let rule ← (certify frame pc i stmt).mapError (fun e => s!"{f.key.1}:{pc}: {e}")
    return ⟨.inl ⟨i,stmt,a,b,rule.down⟩⟩
  | _,_ =>
    if h : f.proc.code[pc]?.any omittable ∧ excluded frame.plan frame.cells pc then
      .ok ⟨.inr ⟨h.1,frame.plan,frame.cells,h.2⟩⟩
    else .error s!"{f.key.1}:{pc}: unrecognized or missing block"

private def livePositions (bits : Array Bool) :=
  Analysis.Indexed.filterMapArray bits fun pc live => if live then some pc else none

def positions (q : CheckedProc) := livePositions (q.reachableMask.toOption.getD #[])

private theorem included {q : CheckedProc} (ran : q.reachableMask = .ok bits) (visited : ProcFlow.Visited q.code pc) :
    pc ∈ livePositions bits := by
  refine List.mem_filterMap.mpr ⟨(true,pc),?_,rfl⟩
  apply List.mem_zipIdx_iff_getElem?.mpr
  simpa using ((CheckedProc.reachableMask_exact ran).2 pc).mpr visited

def Complete (root : String) (all : List (Member p u)) (f : Member p u) := ∀ pc, ProcFlow.Visited f.proc.code pc → Landing root all f pc

private def certifyBody (ctx : ViewC.Group.AccessContext p root) (all : List (Member p u))
    (callees : WorkerIndex (·.key) all) (req : Machine.Requirements) (same : req = alignments all) (f : Member p u) : Result (PLift (Complete root all f)) := do
  match ran : f.proc.reachableMask with
  | .error why => throw why
  | .ok bits =>
    let plan := ctx.plan (ScalarC.Workers.bounds f.proc)
    let frame : Frame root all f := ⟨f.scope req,congrArg f.scope same,plan,callees,Thunk.mk fun _ => ⟨ElementCheck.sites f.proc,rfl⟩⟩
    let cases_ ← Certification.all (check frame) (livePositions bits)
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

def inspect (p : Checked) (root symbol : String) (u : C.TranslationUnit)
    (table := C.Objects.Machine.Index.prepare u) : Result (Image p root symbol u) := do
  let ⟨forms⟩ ← if h : represented p.records then pure (PLift.up h) else throw "invalid record declaration"
  let all ← members p u (root,symbol) table
  let check (all : List (Member p u)) : Result (Image p root symbol u) := do
    let callees := WorkerIndex.prepare (·.key) all
    match callees.lookup (root,symbol) with
    | none => throw "missing root worker"
    | some ⟨f,first,key⟩ =>
      let ctx := ViewC.Group.accessContext p root
      let valid ← Certification.all (certifyBody ctx all callees (alignments all) rfl) all
      return ⟨forms,all,f,first,key,valid.down⟩
  let complete := check all
  if complete.isOk then return ← complete
  let req := Thunk.mk fun _ => alignments all
  let narrow := all.map fun f => {f with anchors := f.anchors.restrict f.proc (fun _ => f.scope req.get)}
  if narrow.all (·.anchors.reads.isNone) then return ← complete
  let checked := check narrow
  if checked.isOk then return ← checked
  let split := narrow.map fun f => {f with anchors := f.anchors.separate f.proc (fun _ => f.scope req.get)}
  if split.all (·.anchors.origins.isEmpty) then return ← complete
  check split <|> complete

variable (im : Image p root sym u)
def Image.allPointers := im.all.all fun f => f.anchors.reads.isNone

abbrev Image.proc := im.top.proc
abbrev Image.worker := im.top.worker
abbrev Image.context (f : Member p u) := f.scope (alignments im.all)
abbrev Image.scope := im.context im.top
abbrev Image.requirements := inline (alignments im.all)

theorem Image.named : p.findProc? root = some im.proc := by simpa [im.key] using im.top.found
theorem Image.parsed : C.Objects.Machine.parse u sym = some im.worker := by simpa [im.key] using im.top.parsed

theorem Image.site {pc : Nat} (member : f ∈ im.all) (visited : ProcFlow.Visited f.proc.code pc) (site : f.proc.code[pc]? = some ins) (required : ¬ omittable ins) :
    ∃ b, C.Objects.Group.lookup f.worker (C.label pc) = some b ∧ Rule root im.all f pc ins b := by
  rcases im.checked f member pc visited with ⟨_,b,read,where_,rule⟩ | ⟨no,_⟩
  case inr => exact (required (by simpa [site] using no)).elim
  cases Option.some.inj (site.symm.trans read)
  exact ⟨b,where_,rule⟩

end Vive.Core.Native.ObjectC.Group
