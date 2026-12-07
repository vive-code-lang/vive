-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC
import Vive.Core.Native.FloatingC.Flow.Locations
import Vive.Core.Native.ScalarC.Low
import Vive.Core.Native.ScalarC.Division
import Vive.Core.Native.ScalarC.Tables
import Vive.Core.WordNarrow
import Vive.Core.Typing

/-!
# Matching floating and word operations at each control label

The typed selected Core procedure and the complete definition from
the rendered C unit have corresponding parameter and local carriers.
A finite table relates each reachable instruction to its parsed C
block and includes every feasible successor. Comparison branches,
word assignments and IEEE operations share one set of slot objects.
The table describes arbitrary control flow, including cycles.
-/

namespace Vive.Core.Native.FloatingC.Flow

open C.Floating (Block Worker)
open C.Scalar (Expr Variable)
open ScalarC.Workers (Formula compare)

def assignment (dst : Variable) (e : Expr) (yes : Nat) : Block :=
  .transfer ⟨none, dst.place, .integer e, C.label yes⟩

def tabulation (v : Variable) (t : WordTable) (yes no : Nat) (stored : Bool) : Vive.C.Floating.Fragment :=
  let read := Vive.C.Scalar.Expr.load (.outer v.place)
  ⟨some (ScalarC.Workers.outside read t.words.size, Vive.C.label no),v.place,
    .integer (ScalarC.Workers.entry t read stored),Vive.C.label yes⟩

def branch (cmp : Cmp) (a b : Expr) (yes no : Nat) : Block :=
  .control (some (compare cmp a b, C.label yes)) (C.label no)

def transfer (take : Bool) (i j : Nat) : Op := if take then .move i j else .scalar j (.copy i)

/-- A bit transfer between full-width integer carriers. -/
def bitTransfer (sign : Bool) (src dst : Nat) : Op :=
  .scalar dst (.integer ⟨.bits,⟨!sign,.u64⟩,IntDomain.full ⟨sign,.u64⟩⟩ (.reg src) (.lit 0))

def bitCast (x y : Variable) := Expr.cast y.ty (.cast x.ty (.load (.outer x.place)))

abbrev Full (v : Option Variable) := ∀ x ∈ v.toList, x.ty = Vive.C.Scalar.CType.u64

/-- Supported expressions whose exact word value depends only on the operands. -/
abbrev Exact (vars : Places) (f : Formula) (e : Expr) :=
  f.targetAt (homes vars) = some e ∨ f.blendAt (homes vars) = some e ∨ f.mask32At (homes vars) = some e

abbrev Limits (q : CheckedProc) := Thunk (WordNarrow.Locals q)

def limits (q : CheckedProc) : Limits q := Thunk.mk fun _ => WordNarrow.locals q

inductive Computation (q : CheckedProc) (vars : Places) (f : Formula) (e : Expr) : Prop where
  | exact_ (eq : Exact vars f e)
  | narrowed (bounds : WordNarrow.Locals q) (eq : f.narrowWith bounds.upper? (homes vars) = some e)

private def computation (lo : Limits q) (vars : Places) (f : Formula) (e : Expr) :
    Option (PLift (Computation q vars f e)) :=
  if h : Exact vars f e then some ⟨.exact_ h⟩
  else if h : f.narrowWith lo.get.upper? (homes vars) = some e then some ⟨.narrowed _ h⟩
  else none

/-- The expression, target variable and successors of a single
    parsed C block implement the corresponding Core instruction. -/
inductive Rule (proc : CheckedProc) (vars : Places) : Instr → Block → Prop where
  | ret : Rule proc vars (.ret ok) (.ret ok)
  | jump : Rule proc vars (.jump pc) (.control none (C.label pc))
  | clear : Rule proc vars (.step (.clear i) yes no) (.control none (C.label yes))
  | drop : Rule proc vars (.step (.drop i) yes no) (.control none (C.label yes))
  | copy (take : Bool) (src : vars i = some x) (dst : vars j = some y) (carrier : y.ty = x.ty) :
      Rule proc vars (.step (transfer take i j) yes no) (assignment y (.load (.outer x.place)) yes)
  | bits (sign : Bool) (src : vars i = some x) (dst : vars j = some y)
      (source : x.ty = .fixed ⟨!sign,.u64⟩) (target : y.ty = .fixed ⟨sign,.u64⟩) :
      Rule proc vars (.step (bitTransfer sign i j) yes no) (assignment y (bitCast x y) yes)
  | reflexive : Rule proc vars (.step (.cmp cmp x x) yes no) (.control none (C.label (if cmp.eval 0 0 then yes else no)))
  | test (left : (homes vars).arg x = some a) (right : (homes vars).arg y = some b) :
      Rule proc vars (.step (.cmp cmp x y) yes no) (branch cmp a b yes no)
  | ignore {f : Formula} (dead : vars dst = none) : Rule proc vars (.step (f.source dst) yes no) (.control none (C.label yes))
  | assign {f : Formula} (target : Computation proc vars f e)
      (place : vars dst = some out) (type_ : out.ty = .u64) :
      Rule proc vars (.step (f.source dst) yes no) (assignment out e yes)
  | div (lhs : (homes vars).arg x = some a) (rhs : (homes vars).arg y = some b)
      (first : Full (vars q)) (second : Full (vars r)) :
      Rule proc vars (.step (.divmod q r x y) yes no)
        (.compound (ScalarC.Workers.Division.workerBlock (ScalarC.Workers.Division.check y) a b (vars q) (vars r) (C.label yes) (C.label no)))
  | table (place : vars i = some var) (word : var.ty = .u64) (size : t.words.size < 2^64) :
      Rule proc vars (.step (.lookup i t) yes no) (.transfer (tabulation var t yes no stored))
  | fp (named : Named vars op) (floating : op.floating) (place : vars dst = some out) (type_ : resultType op = some out.ty)
      (same : Match (homes vars) dst op (C.label yes) (C.label no) statement) :
      Rule proc vars (.step (.scalar dst op) yes no) (.transfer statement)

private def assigned : Block → Option Expr
  | .transfer ⟨_,_,.integer e,_⟩ => some e
  | _ => none

private def assign? (lo : Limits proc) (vars : Places) (f : Formula) (dst y z : Nat) (b : Block) :
    Option (PLift (Rule proc vars (.step (f.source dst) y z) b)) := do
  if dead : vars dst = none ∧ Block.control none (C.label y) = b then
    return ⟨dead.2 ▸ Rule.ignore dead.1⟩
  let e ← assigned b
  let ⟨v, place⟩ ← (vars dst).attach
  if same : v.ty = .u64 ∧ assignment v e y = b then
    let valid ← computation lo vars f e
    return ⟨same.2 ▸ Rule.assign valid.down place same.1⟩
  else none

private def copy? (vars : Places) (take : Bool) (i j y z : Nat) (b : Block) :
    Option (PLift (Rule proc vars (.step (transfer take i j) y z) b)) := do
  let ⟨v, src⟩ ← (vars i).attach
  let ⟨u, dst⟩ ← (vars j).attach
  if h : u.ty = v.ty ∧ assignment u (.load (.outer v.place)) y = b then
    return ⟨h.2 ▸ Rule.copy take src dst h.1⟩
  else none

def checkRule (lo : Limits proc) (vars : Places) (i : Instr) (b : Block) : Option (PLift (Rule proc vars i b)) :=
  match i, b with
  | .ret ok, b => if h : Block.ret ok = b then some ⟨h ▸ Rule.ret⟩ else none
  | .jump pc, b => if h : Block.control none (C.label pc) = b then some ⟨h ▸ Rule.jump⟩ else none
  | .step (.clear _) y _, b => if h : Block.control none (C.label y) = b then some ⟨h ▸ Rule.clear⟩ else none
  | .step (.drop _) y _, b => do
    if h : Block.control none (C.label y) = b then return ⟨h ▸ Rule.drop⟩ else none
  | .step (.move i j) y z, b => copy? vars true i j y z b
  | .step (.scalar j (.copy i)) y z, b => copy? vars false i j y z b
  | .step (.scalar j (.integer ⟨.bits,src,dst⟩ (.reg i) (.lit z))) y n, b => do
    let ⟨v,input⟩ ← (vars i).attach
    let ⟨u,output⟩ ← (vars j).attach
    let sign := dst.rep.signed
    let from_ := IntRep.mk (!sign) .u64
    let to_ := IntRep.mk sign .u64
    if h : src = from_ ∧ dst = IntDomain.full to_ ∧ z = 0 ∧
        v.ty = .fixed from_ ∧ u.ty = .fixed to_ ∧ assignment u (bitCast v u) y = b then
      return ⟨by
        obtain ⟨a,d,rfl,l,r,t⟩ := h
        rw [a,d,←t]
        exact Rule.bits sign input output l r⟩
    none
  | .step (.cmp op x y) a z, b => do
    if h : x = y ∧ Block.control none (C.label (if op.eval 0 0 then a else z)) = b then
      return ⟨by cases h.1; cases h.2; exact .reflexive⟩
    let ⟨l, hl⟩ ← ((homes vars).arg x).attach
    let ⟨r, hr⟩ ← ((homes vars).arg y).attach
    if same : branch op l r a z = b then return ⟨same ▸ Rule.test hl hr⟩ else none
  | .step (.set dst x) y z, b => assign? lo vars (.word x) dst y z b
  | .step (.countZeros side dst x) y z, b => assign? lo vars (.zeros side x) dst y z b
  | .step (.bin op dst u v) y z, b => assign? lo vars (.binary op u v) dst y z b
  | .step (.lookup slot table) y n, b => do
    let ⟨v,place⟩ ← (vars slot).attach
    if h : v.ty = .u64 ∧ table.words.size < 2^64 ∧ ∃ stored, Block.transfer (tabulation v table y n stored) = b then
      return ⟨by
        obtain ⟨ty,size,_,rfl⟩ := h
        exact Rule.table place ty size⟩
    else none
  | .step (.divmod q r x y) yes no, b => do
    let ⟨l, left⟩ ← ((homes vars).arg x).attach
    let ⟨t, right⟩ ← ((homes vars).arg y).attach
    let out := vars q
    let mod_ := vars r
    let block := ScalarC.Workers.Division.workerBlock (ScalarC.Workers.Division.check y) l t out mod_ (C.label yes) (C.label no)
    if h : Full out ∧ Full mod_ ∧ Block.compound block = b then
      return ⟨h.2.2 ▸ Rule.div left right h.1 h.2.1⟩
    else none
  | .step (.select op dst u v t f) y z, b => assign? lo vars (.select op u v t f) dst y z b
  | .step (.scalar d op) y z, .transfer s => do
    let ⟨out, place⟩ ← (vars d).attach
    if h : Named vars op ∧ op.floating ∧ resultType op = some out.ty ∧ Match (homes vars) d op (C.label y) (C.label z) s then
      return ⟨Rule.fp h.1 h.2.1 place h.2.2.1 h.2.2.2⟩
    else none
  | _, _ => none

abbrev ExactPoint (q : CheckedProc) (w : Worker) (pcs : List Nat) (pc : Nat) :=
  ∃ i b, q.code[pc]? = some i ∧ w.fetch (C.label pc) = some b ∧ Rule q (locations q w) i b ∧ (∀ j ∈ Instr.successors i, j ∈ pcs)

namespace Projection

def mask (q : CheckedProc) (vars : Places) :=
  WordDemand.localMask q (q.decl.slots.toArray.mapIdx fun i _ => !(vars i).any (·.ty == .u32))

def wide (q : CheckedProc) (vars : Places) := { homes vars with widen := WordDemand.narrow (mask q vars) }

abbrev ExprMatches (q : CheckedProc) (vars : Places) (dst : Nat) (f : Formula) (e : Expr) :=
  f.targetAt (wide q vars) = some e ∨ f.mask32At (homes vars) = some e ∨
    WordDemand.narrow (mask q vars) dst ∧ ScalarC.Low.reducedAt (homes vars) f = some e

inductive Rule (q : CheckedProc) (vars : Places) : Instr → Block → Prop where
  | ret : Rule q vars (.ret ok) (.ret ok)
  | jump : Rule q vars (.jump j) (.control none (C.label j))
  | test (left : (wide q vars).arg a = some x) (right : (wide q vars).arg b = some y) :
      Rule q vars (.step (.cmp cmp a b) yes no) (branch cmp x y yes no)
  | write {f : Formula} (place : vars dst = some x) (kind : x.ty = ScalarC.Low.ty (mask q vars) dst)
      (expr : ExprMatches q vars dst f e) : Rule q vars (.step (f.source dst) yes no) (assignment x e yes)

def check (q : CheckedProc) (vars : Places) (i : Instr) (b : Block) : Option (PLift (Rule q vars i b)) :=
  match i with
  | .ret ok => if eq : Block.ret ok = b then some ⟨eq ▸ .ret⟩ else none
  | .jump j => if eq : Block.control none (C.label j) = b then some ⟨eq ▸ .jump⟩ else none
  | .step (.cmp cmp a d) yes no => do
    let ⟨x,h⟩ ← ((wide q vars).arg a).attach
    let ⟨y,j⟩ ← ((wide q vars).arg d).attach
    if eq : branch cmp x y yes no = b then return ⟨eq ▸ Rule.test h j⟩
    none
  | .step op yes _ => do
    let ⟨dst,f,same⟩ ← ScalarC.Workers.writes op
    let e ← assigned b
    let ⟨out,hit⟩ ← (vars dst).attach
    if eq : out.ty = ScalarC.Low.ty (mask q vars) dst ∧ ExprMatches q vars dst f e ∧ assignment out e yes = b then
      return ⟨same ▸ eq.2.2 ▸ Rule.write hit eq.1 eq.2.1⟩
    none
  | _ => none

abbrev Point (q : CheckedProc) (w : Worker) (pcs : List Nat) (pc : Nat) :=
  ∃ i b, q.code[pc]? = some i ∧ w.fetch (C.label pc) = some b ∧ Rule q (locations q w) i b ∧ (∀ j ∈ Instr.successors i, j ∈ pcs)

def inspect (q : CheckedProc) (w : Worker) (pcs : List Nat) (pc : Nat) : Result (PLift (Point q w pcs pc)) :=
  match h : q.code[pc]?, j : w.fetch (C.label pc) with
  | some i,some b =>
    if ok : ∀ k ∈ Instr.successors i, k ∈ pcs then
      match check q (locations q w) i b with
      | some t => .ok ⟨i,b,h,j,t.down,ok⟩
      | none => .error "unknown word conversion"
    else .error "missing successor"
  | _,_ => .error "missing label"

structure Plan (q : CheckedProc) (w : Worker) (pcs : List Nat) : Prop where
  private_ : ¬Workers.Signature q w
  closed : ScalarC.Workers.hasCalls q = false
  valid : (List.range q.code.size).all (fun pc => WordDemand.valid (mask q (locations q w)) (StoredWord.analyze q true) pc q.code[pc]!) = true
  points : ∀ pc ∈ pcs, Point q w pcs pc

def Plan.demand (s : Plan q w pcs) : WordDemand.Certificate q (StoredWord.analyze q true) :=
  ⟨mask q (locations q w),⟨_,rfl⟩,s.valid⟩

def read (q : CheckedProc) (w : Worker) (pcs : List Nat) : Option (PLift (Plan q w pcs)) := do
  if h : ¬Workers.Signature q w ∧ ScalarC.Workers.hasCalls q = false then
    let m := mask q (locations q w)
    let bounds := StoredWord.analyze q true
    if valid : (List.range q.code.size).all (fun pc => WordDemand.valid m bounds pc q.code[pc]!) then
      let checks ← (ScalarC.Workers.each (inspect q w pcs) pcs).toOption
      return ⟨h.1,h.2,valid,checks.down⟩
  none

end Projection

abbrev Point (q : CheckedProc) (w : Worker) (pcs : List Nat) (pc : Nat) := ExactPoint q w pcs pc ∨ Projection.Plan q w pcs ∧ pc ∈ pcs

private def checkPoint (q : CheckedProc) (lo : Limits q) (w : Worker) (pcs : List Nat) (pc : Nat) :
    Option (PLift (Point q w pcs pc)) := do
  let ⟨i, ins⟩ ← (q.code[pc]?).attach
  let ⟨b, body⟩ ← (w.fetch (C.label pc)).attach
  let rule ← checkRule lo (locations q w) i b
  if h : ∀ j ∈ Instr.successors i, j ∈ pcs then return ⟨.inl ⟨i, b, ins, body, rule.down, h⟩⟩ else none

/-- A direct call paired with its concrete mixed C invocation. -/
structure Request where
  name : String
  args : List Nat
  yes : Nat
  no : Nat
  site : C.Floating.WorkerCall
  deriving DecidableEq

abbrev Request.key (r : Request) := (r.name, r.site.symbol)

def request? (q : CheckedProc) (w : Worker) (pc : Nat) : Option Request :=
  match q.code[pc]?, w.fetch (C.label pc) with
  | some (.step (.call n [] xs []) y z), some (.call site) => some ⟨n,xs,y,z,site⟩
  | _, _ => none

theorem request_spec (read : request? q w pc = some r) :
    q.code[pc]? = some (.step (.call r.name [] r.args []) r.yes r.no) ∧
      w.fetch (C.label pc) = some (.call r.site) := by
  unfold request? at read
  split at read
  · cases Option.some.inj read
    constructor <;> assumption
  · contradiction

abbrev Site (q : CheckedProc) (w : Worker) (pcs : List Nat) (pc : Nat) (openCalls : Bool) :=
  Point q w pcs pc ∨ (openCalls ∧ (request? q w pc).isSome)

private def checkSite (q : CheckedProc) (lo : Limits q) (w : Worker) (pcs : List Nat) (pc : Nat) (openCalls : Bool) :
    Option (PLift (Site q w pcs pc openCalls)) :=
  if h : openCalls ∧ (request? q w pc).isSome then some ⟨.inr h⟩
  else (checkPoint q lo w pcs pc).map (fun t => ⟨.inl t.down⟩)

private def checkPoints (q : CheckedProc) (lo : Limits q) (w : Worker) (pcs : List Nat) (openCalls : Bool) :
    (rest : List Nat) → Result (PLift (∀ pc ∈ rest, Site q w pcs pc openCalls))
  | [] => .ok ⟨by simp⟩
  | pc :: more => do
    let some site := checkSite q lo w pcs pc openCalls | throw s!"PC {pc}: unproved mixed operation or control label"
    let rest ← checkPoints q lo w pcs openCalls more
    return ⟨List.forall_mem_cons.mpr ⟨site.down, rest.down⟩⟩

abbrev Shape (q : CheckedProc) (w : Worker) (calls : Bool) :=
  Signature q w ∧ (calls = false → Workers.Signature q w)

structure Body (q : CheckedProc) (w : Worker) (openCalls := false) where
  pcs : List Nat
  shape : Shape q w openCalls
  entry : w.entry = C.label 0
  starts : 0 ∈ pcs
  sites : ∀ i ∈ pcs, Site q w pcs i openCalls

theorem Body.signature (h : Body q w) : Workers.Signature q w := h.shape.2 rfl

theorem Body.points (h : Body q w) (i : Nat) (pc : i ∈ h.pcs) : Point q w h.pcs i :=
  (h.sites i pc).resolve_right (fun x => Bool.false_ne_true x.1)

def certify (q : CheckedProc) (w : Worker) (openCalls := false) : Result (Body q w openCalls) := do
  let pcs := (← q.reachable).map Prod.snd
  if h : Shape q w openCalls ∧ w.entry = C.label 0 ∧ 0 ∈ pcs then
    if w.locals.any (·.ty == .u32) then
      if let some proj := Projection.read q w pcs then
        return ⟨pcs,h.1,h.2.1,h.2.2,fun _ at_ => .inl (.inr ⟨proj.down,at_⟩)⟩
    return ⟨pcs, h.1, h.2.1, h.2.2, (← checkPoints q (limits q) w pcs openCalls pcs).down⟩
  else throw "unsupported mixed worker parameter, local layout or entry label"

/-- A selected worker and its typed body in one emitted translation
    unit. The caller supplies the emitting expression and the C symbol. -/
structure Image (p : Checked) (name symbol : String) (output : Result C.TranslationUnit) (openCalls := false) where
  notes : Typing.Notes
  typed : Typing.WellTyped p name notes
  proc : CheckedProc
  selected : p.findProc? name = some proc
  unit : C.TranslationUnit
  rendered : output = .ok unit
  definition : Workers.Definition unit symbol
  body : Body proc definition.worker openCalls

abbrev Issued (p : Checked) (l : Lowering) (name : String) := Image p name (l.toModule.symbol name) l.render

abbrev Image.worker (c : Image p name symbol output openCalls) : Worker := c.definition.worker

/-- All entries in a group use one validation of the common graph and local annotations. -/
abbrev Typed (p : Checked) := (name : String) → Result { n // Typing.WellTyped p name n }

def types (p : Checked) : Typed p := fun name => (Typing.certify p name).mapError (fun err => err.reason)

def family (p : Checked) (root : String) : Typed p :=
  let initial := Thunk.mk fun _ => types p root
  fun name => do
    let evidence ← initial.get
    let some ⟨q,hit⟩ := (p.findProc? name).attach | throw s!"missing worker '{name}'"
    if h : Typing.body q then
      return ⟨evidence.val,{ evidence.property with entry := ⟨q,hit,h⟩ }⟩
    else throw s!"'{name}' has no ordinary worker"

def inspectImage (p : Checked) (name symbol : String) (unit : C.TranslationUnit)
    (rendered : output = .ok unit) (d : Workers.Definition unit symbol) (openCalls := false)
    (check : Typed p := types p) :
    Result (Image p name symbol output openCalls) := do
  let some ⟨q, selected⟩ := (p.findProc? name).attach | throw s!"missing worker '{name}'"
  let body ← certify q d.worker openCalls
  let t ← check name
  return ⟨t.val, t.property, q, selected, unit, rendered, d, body⟩

theorem worker_at {check : Typed p} {d : Workers.Definition unit symbol} {v : Image p name symbol output allow}
    (h : inspectImage p name symbol unit issued d allow check = .ok v) : v.worker = d.worker := by
  unfold inspectImage at h
  split at h
  · rename_i q hit
    simp only [bind, Except.bind] at h
    split at h <;> first | contradiction | skip
    split at h <;> first | contradiction | skip
    cases Except.ok.inj h
    rfl
  · contradiction

def inspectDefinition (p : Checked) (l : Lowering) (name : String) (unit : C.TranslationUnit)
    (rendered : l.render = .ok unit) (d : Workers.Definition unit (l.toModule.symbol name)) :
    Result (Issued p l name) :=
  inspectImage p name _ unit rendered d

def inspect (p : Checked) (l : Lowering) (name : String) : Result (Issued p l name) :=
  match rendered : l.render with
  | .error why => .error why
  | .ok unit => do
    let some d := Workers.locate? unit (l.toModule.symbol name)
      | throw s!"'{name}' has no complete C definition in the mixed worker grammar"
    inspectDefinition p l name unit rendered d

abbrev Image.places (c : Image p name symbol output openCalls) := locations c.proc c.worker

/-- Any such worker returns within its number of instruction sites. -/
abbrev Image.Forward (c : Image p name symbol output) :=
  ∀ pc ∈ c.body.pcs, ∀ j ∈ ((c.proc.code[pc]?).map Instr.successors).getD [], pc < j

def Image.primitives (cert : Image p name symbol output openCalls) := cert.worker.primitives

abbrev Link (cert : Image p name symbol output openCalls) :=
  C.Floating.Header.Binding cert.unit cert.definition.text cert.definition.worker

def Image.withHeader? (cert : Image p name symbol output openCalls) (header : C.Floating.Header.Certificate profile text) :
    Option (Link cert profile text) :=
  C.Floating.Header.bind? _ _ _ header

end Vive.Core.Native.FloatingC.Flow
