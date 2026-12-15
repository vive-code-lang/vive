-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Header
import Vive.Core.Native.FloatingC.Workers
import Vive.Core.Native.FloatingC.Flow.Locations
import Vive.Core.Truncation
import Vive.Core.Native.ScalarC.Low
import Vive.Core.Native.ScalarC.Boolean
import Vive.Core.Native.ScalarC.Division
import Vive.Core.Native.ScalarC.Tables
import Vive.Core.WordNarrow.Plan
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

def truncationWords : Truncation.Words Expr Expr where
  lit x := .literal .u64 x.toNat
  bin := C.Scalar.WordExpressions.wordBinary
  cmp := C.Scalar.WordExpressions.compare
  either := Expr.orElse
  andNot a b := .andAlso (.unary .logicalNot b) a
  select := Expr.cond

def truncated (p : IEEE.Precision) (d : IntDomain) (src dst : Variable) (yes no : Nat) : C.Scalar.Fragment :=
  let x := Expr.cast .u64 (.load (.outer src.place))
  let bounds := Truncation.range p d
  let low := Expr.load (.temp 0)
  ⟨[.int],[.initializeConst 0 (truncationWords.below p x bounds),
    .branch (truncationWords.outside p x low bounds) (C.label no),
    .assign (.outer dst.place) (truncationWords.result p x low d)],C.label yes⟩

def tabulation (v : Variable) (t : WordTable) (yes no : Nat) (stored : Bool) : Vive.C.Floating.Fragment :=
  let read := Vive.C.Scalar.Expr.load (.outer v.place)
  ⟨some (ScalarC.Workers.outside read t.words.size, Vive.C.label no),v.place,
    .integer (ScalarC.Workers.entry t read stored),Vive.C.label yes⟩

def branch (cmp : Cmp) (a b : Expr) (yes no : Nat) : Block :=
  .control (some (compare cmp a b, C.label yes)) (C.label no)

def transfer (take : Bool) (i j : Nat) : Op := if take then .move i j else .scalar j (.copy i)

private def integerFragment (b : Block) : Option {f // C.Floating.importFragment f = b} :=
  match b with
  | .control none next => some ⟨⟨[],[],next⟩,rfl⟩
  | .control (some (test,fail)) next => some ⟨⟨[],[.branch test fail],next⟩,rfl⟩
  | .transfer ⟨none,obj,.integer rhs,next⟩ => some ⟨⟨[],[.assign (.outer obj) rhs],next⟩,rfl⟩
  | .transfer ⟨some (test,fail),obj,.integer rhs,next⟩ =>
    some ⟨⟨[],[.branch test fail,.assign (.outer obj) rhs],next⟩,rfl⟩
  | .compound f => if eq : C.Floating.importFragment f = .compound f then some ⟨f,eq⟩ else none
  | _ => none

abbrev Full (v : Option Variable) := ∀ x ∈ v.toList, x.ty = Vive.C.Scalar.CType.u64

/-- Supported expressions whose exact word value depends only on the operands. -/
abbrev Exact (vars : Places) (f : Formula) (e : Expr) :=
  f.targetAt (homes vars) = some e ∨ f.expandedAt (homes vars) = some e ∨ f.mask32At (homes vars) = some e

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

abbrev DividesByZero (op : IntOp) (divisor : Arg) : Prop :=
  (op.fn matches .div | .rem) ∧ divisor = .lit 0

/-- The expression, target variable and successors of a single
    parsed C block implement the corresponding Core instruction. -/
inductive Rule (proc : CheckedProc) (vars : Places) : Instr → Block → Prop where
  | ret : Rule proc vars (.ret ok) (.ret ok)
  | jump : Rule proc vars (.jump pc) (.control none (C.label pc))
  | clear : Rule proc vars (.step (.clear i) yes no) (.control none (C.label yes))
  | drop : Rule proc vars (.step (.drop i) yes no) (.control none (C.label yes))
  | copy (take : Bool) (src : vars i = some x) (dst : vars j = some y) (carrier : y.ty = x.ty) :
      Rule proc vars (.step (transfer take i j) yes no) (assignment y (.load (.outer x.place)) yes)
  | divZero (refuses : DividesByZero op y) :
      Rule proc vars (.step (.scalar dst (.integer op x y)) yes no) (.control none (C.label no))
  | integer (types : ScalarC.Workers.TypesAt vars op dst x y)
      (cert : ScalarC.Certificate (rawHomes vars) op x y dst (C.label yes) (C.label no) (some f)) :
      Rule proc vars (.step (.scalar dst (.integer op x y)) yes no) (C.Floating.importFragment f)
  | plainInteger (types : ScalarC.Workers.PlainTypesAt vars op dst x y)
      (cert : ScalarC.Plain.Certificate (rawHomes vars) op x y dst (C.label yes) (some f)) :
      Rule proc vars (.step (.scalar dst (.integer op x y)) yes no) (C.Floating.importFragment f)
  | truncate {d : IntDomain} (src : vars i = some arg) (dst : vars j = some out)
      (input : arg.ty = C.Floating.carrier p) (result : out.ty = .fixed d.rep) (valid : ScalarC.Workers.ValidDomain d) :
      Rule proc vars (.step (.scalar j (.toInt p d i)) yes no) (C.Floating.importFragment (truncated p d arg out yes no))
  | reflexive : Rule proc vars (.step (.cmp cmp x x) yes no) (.control none (C.label (if cmp.eval 0 0 then yes else no)))
  | test (left : (homes vars).arg x = some a) (right : (homes vars).arg y = some b) :
      Rule proc vars (.step (.cmp cmp x y) yes no) (branch cmp a b yes no)
  | ignore {f : Formula} (dead : vars dst = none) : Rule proc vars (.step (f.source dst) yes no) (.control none (C.label yes))
  | assign {f : Formula} (target : Computation proc vars f e)
      (place : vars dst = some out) (type_ : out.ty = .u64) :
      Rule proc vars (.step (f.source dst) yes no) (assignment out e yes)
  | boolean (place : vars dst = some out) (expr : ScalarC.Boolean.Form (ScalarC.Boolean.sourceAt vars) op e out.ty) :
      Rule proc vars (.step (.scalar dst op) yes no) (assignment out e yes)
  | div (lhs : (homes vars).arg x = some a) (rhs : (homes vars).arg y = some b)
      (first : Full (vars q)) (second : Full (vars r)) {bounds : WordNarrow.Locals proc}
      (width : ScalarC.Workers.Division.Precision bounds.upper? small x y) :
      Rule proc vars (.step (.divmod q r x y) yes no)
        (C.Floating.importFragment (ScalarC.Workers.Division.workerBlock (ScalarC.Workers.Division.check y) a b (vars q) (vars r) (C.label yes) (C.label no) small))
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
  | .step (.scalar dst (.integer op x y)) yes no,b => do
    if h : DividesByZero op y ∧ Block.control none (C.label no) = b then return ⟨h.2 ▸ Rule.divZero h.1⟩
    let ⟨f,mixed⟩ ← integerFragment b
    if op.fn.checked then
      let cert ← ScalarC.certify? (rawHomes vars) op x y dst (C.label yes) (C.label no) (some f)
      if types : ScalarC.Workers.TypesAt vars op dst x y then return ⟨mixed ▸ Rule.integer types cert⟩
    else
      let cert ← ScalarC.Plain.certify? (rawHomes vars) op x y dst (C.label yes) (some f)
      if types : ScalarC.Workers.PlainTypesAt vars op dst x y then return ⟨mixed ▸ Rule.plainInteger types cert⟩
    none
  | .step (.scalar j (.toInt p d i)) yes no,b => do
    let ⟨arg,src⟩ ← (vars i).attach
    let ⟨out,dst⟩ ← (vars j).attach
    if h : arg.ty = C.Floating.carrier p ∧ out.ty = .fixed d.rep ∧
        ScalarC.Workers.ValidDomain d ∧ C.Floating.importFragment (truncated p d arg out yes no) = b then
      return ⟨h.2.2.2 ▸ Rule.truncate src dst h.1 h.2.1 h.2.2.1⟩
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
    let ⟨f,mixed⟩ ← integerFragment b
    let small := ScalarC.Workers.Division.small f
    let ⟨l, left⟩ ← ((homes vars).arg x).attach
    let ⟨t, right⟩ ← ((homes vars).arg y).attach
    let out := vars q
    let mod_ := vars r
    let block := ScalarC.Workers.Division.workerBlock (ScalarC.Workers.Division.check y) l t out mod_ (C.label yes) (C.label no) small
    if h : Full out ∧ Full mod_ ∧ ScalarC.Workers.Division.Precision lo.get.upper? small x y ∧ block = f then
      return ⟨mixed ▸ h.2.2.2 ▸ Rule.div left right h.1 h.2.1 h.2.2.1⟩
    else none
  | .step (.select op dst u v t f) y z, b => assign? lo vars (.select op u v t f) dst y z b
  | .step (.scalar d op) y z, .transfer s => do
    let ⟨out, place⟩ ← (vars d).attach
    if let some x := ScalarC.Boolean.expression? (ScalarC.Boolean.sourceAt vars) op then
      if ok : x.type = out.ty ∧ assignment out x.rhs y = .transfer s then
        return ⟨ok.2 ▸ Rule.boolean place (ok.1 ▸ x.proof)⟩
      none
    if h : Named vars op ∧ op.floating ∧ resultType op = some out.ty ∧ Match (homes vars) d op (C.label y) (C.label z) s then
      return ⟨Rule.fp h.1 h.2.1 place h.2.2.1 h.2.2.2⟩
    else none
  | _, _ => none

/-- A specialization can erase the last C jump to a refusal when the
    destination admits the whole source representation. -/
abbrev Widens (op : IntOp) :=
  (op.fn matches .cast) ∧ op.dst.lo ≤ op.src.lower ∧ op.src.upper ≤ op.dst.hi

def canRefuse : Op → Bool
  | .scalar _ (.integer op ..) => op.fn.checked && !decide (Widens op)
  | op => op.canTakeFailure

/-- Division by a literal zero reaches only its refusal label. -/
def CoversSuccess (pcs : List Nat) (yes : Nat) : Op → Prop
  | .divmod _ _ _ d => ScalarC.Workers.Division.check d ≠ .alwaysRefuse → yes ∈ pcs
  | .scalar _ (.integer op _ d) => ¬ DividesByZero op d → yes ∈ pcs
  | _ => yes ∈ pcs

instance [DecidablePred (· ∈ pcs)] (op : Op) : Decidable (CoversSuccess pcs y op) := by
  unfold CoversSuccess
  split <;> infer_instance

def Closed (pcs : List Nat) : Instr → Prop
  | .jump j => j ∈ pcs
  | .step op y n => CoversSuccess pcs y op ∧ (canRefuse op → n ∈ pcs)
  | _ => True

instance [DecidablePred (· ∈ pcs)] (i : Instr) : Decidable (Closed pcs i) := by
  cases i <;> unfold Closed <;> infer_instance

abbrev BlockAt (q : CheckedProc) (w : Worker) (pcs : List Nat) (rule : Instr → Block → Prop) (pc : Nat) :=
  ∃ i b, q.code[pc]? = some i ∧ w.fetch (C.label pc) = some b ∧ rule i b ∧ Closed pcs i

private def checkBlock (q : CheckedProc) {w : Worker} (targets : ScalarC.Workers.Targets w pcs)
    (check : (i : Instr) → (b : Block) → Option (PLift (rule i b))) (pc : Nat) :
    Option (PLift (BlockAt q w pcs rule pc)) :=
  letI := targets.present
  do
    let ⟨i,ins⟩ ← (q.code[pc]?).attach
    let ⟨b,body⟩ ← targets.blocks.read (C.label pc)
    let matched ← check i b
    if h : Closed pcs i then return ⟨i,b,ins,body,matched.down,h⟩ else none

abbrev ExactPoint (q : CheckedProc) (w : Worker) (pcs : List Nat) :=
  BlockAt q w pcs (Rule q (locations q w))

namespace Projection

open ScalarC.Low (mask)

def reduced (m : WordDemand.Mask) (vars : Places) :=
  let h := homes vars
  { h with widen := fun i => !WordDemand.narrow m i && h.widen i }

abbrev ExprMatches (m : WordDemand.Mask) (vars : Places) (dst : Nat) (f : Formula) (e : Expr) :=
  f.targetAt (homes vars) = some e ∨ f.mask32At (reduced m vars) = some e ∨
    WordDemand.narrow m dst ∧ ScalarC.Low.reducedAt (reduced m vars) f = some e

inductive Rule (m : WordDemand.Mask) (vars : Places) : Instr → Block → Prop where
  | ret : Rule m vars (.ret ok) (.ret ok)
  | jump : Rule m vars (.jump j) (.control none (C.label j))
  | test (left : (homes vars).arg a = some x) (right : (homes vars).arg b = some y) :
      Rule m vars (.step (.cmp cmp a b) yes no) (branch cmp x y yes no)
  | write {f : Formula} (place : vars dst = some x) (kind : x.ty = ScalarC.Low.ty m dst)
      (expr : ExprMatches m vars dst f e) : Rule m vars (.step (f.source dst) yes no) (assignment x e yes)

def check (m : WordDemand.Mask) (vars : Places) (i : Instr) (b : Block) : Option (PLift (Rule m vars i b)) :=
  match i with
  | .ret ok => if eq : Block.ret ok = b then some ⟨eq ▸ .ret⟩ else none
  | .jump j => if eq : Block.control none (C.label j) = b then some ⟨eq ▸ .jump⟩ else none
  | .step (.cmp cmp a d) yes no => do
    let ⟨x,h⟩ ← ((homes vars).arg a).attach
    let ⟨y,j⟩ ← ((homes vars).arg d).attach
    if eq : branch cmp x y yes no = b then return ⟨eq ▸ Rule.test h j⟩
    none
  | .step op yes no => write op yes no
  | _ => none
where
  write (op : Op) (yes no : Nat) : Option (PLift (Rule m vars (.step op yes no) b)) := do
    let ⟨dst,f,same⟩ ← ScalarC.Workers.writes op
    let e ← assigned b
    let ⟨out,hit⟩ ← (vars dst).attach
    if eq : out.ty = ScalarC.Low.ty m dst ∧ ExprMatches m vars dst f e ∧ assignment out e yes = b then
      return ⟨same ▸ eq.2.2 ▸ Rule.write hit eq.1 eq.2.1⟩
    none

abbrev Point (q : CheckedProc) (w : Worker) (pcs : List Nat) :=
  let vars := locations q w
  BlockAt q w pcs (Rule (mask q vars) vars)

structure Plan (q : CheckedProc) (w : Worker) (pcs : List Nat) : Prop where
  private_ : ¬Workers.Signature q w
  closed : ScalarC.Workers.hasCalls q = false
  valid : WordDemand.ValidMask (mask q (locations q w)) (StoredWord.analyze q true)
  points : ∀ pc ∈ pcs, Point q w pcs pc

def Plan.demand (s : Plan q w pcs) : WordDemand.Certificate q (StoredWord.analyze q true) :=
  ⟨mask q (locations q w),⟨_,rfl⟩,s.valid⟩

def read (q : CheckedProc) (w : Worker) (pcs : List Nat) : Option (PLift (Plan q w pcs)) := do
  if h : ¬Workers.Signature q w ∧ ScalarC.Workers.hasCalls q = false then
    let ⟨vars,layout⟩ := indexedLocations q w
    let m := mask q vars
    let bounds := StoredWord.analyze q true
    if valid : WordDemand.ValidMask m bounds then
      let targets := ScalarC.Workers.Targets.prepare w.labelIndex pcs
      let checks ← Certification.all (checkBlock q targets (check m vars)) pcs
      return ⟨h.1,h.2,by simpa only [m,layout] using valid, by simpa only [m,layout] using checks.down⟩
  none

end Projection

abbrev Point (q : CheckedProc) (w : Worker) (pcs : List Nat) (pc : Nat) := ExactPoint q w pcs pc ∨ Projection.Plan q w pcs ∧ pc ∈ pcs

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
  match q.code[pc]? with
  | some (.step (.call n [] xs []) y z) =>
    match w.fetch (C.label pc) with
    | some (.call site) => some ⟨n,xs,y,z,site⟩
    | _ => none
  | _ => none

theorem request_spec (read : request? q w pc = some r) :
    q.code[pc]? = some (.step (.call r.name [] r.args []) r.yes r.no) ∧
      w.fetch (C.label pc) = some (.call r.site) := by
  unfold request? at read
  split at read
  · split at read
    · cases Option.some.inj read
      constructor <;> assumption
    · contradiction
  · contradiction

abbrev Site (q : CheckedProc) (w : Worker) (pcs : List Nat) (pc : Nat) (openCalls : Bool) :=
  Point q w pcs pc ∨ (openCalls ∧ (request? q w pc).isSome)

private def checkPoints (q : CheckedProc) (w : Worker) (pcs : List Nat) (openCalls : Bool) :
    Result (PLift (∀ pc ∈ pcs, Site q w pcs pc openCalls)) :=
  let targets := ScalarC.Workers.Targets.prepare w.labelIndex pcs
  let ⟨vars,layout⟩ := indexedLocations q w
  let check := checkBlock q targets (checkRule (limits q) vars)
  Certification.all (fun pc => do
    if h : openCalls ∧ (request? q w pc).isSome then return ⟨.inr h⟩
    let some t := check pc | throw s!"PC {pc}: unproved mixed operation or control label"
    return ⟨.inl (.inl (by simpa only [layout] using t.down))⟩) pcs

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
  -- A dense worker needs no label parsing. Both paths check the
  -- actual block at each proposed PC and close every feasible edge.
  let pcs := if q.code.size = w.blocks.length then List.range q.code.size
    else w.blocks.filterMap fun (name,_) => (name.drop 1).toNat?
  if h : Shape q w openCalls ∧ w.entry = C.label 0 ∧ 0 ∈ pcs then
    if w.locals.any (·.ty == .u32) then
      if let some proj := Projection.read q w pcs then
        return ⟨pcs,h.1,h.2.1,h.2.2,fun _ at_ => .inl (.inr ⟨proj.down,at_⟩)⟩
    return ⟨pcs, h.1, h.2.1, h.2.2, (← checkPoints q w pcs openCalls).down⟩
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

abbrev Image.worker (c : Image p name symbol output openCalls) : Worker := c.definition.worker

def inspectImage (p : Checked) (name symbol : String) (unit : C.TranslationUnit)
    (rendered : output = .ok unit) (d : Workers.Definition unit symbol) (openCalls := false)
    (check : Typing.Entries p := Typing.typedEntry p) :
    Result (Image p name symbol output openCalls) := do
  let some ⟨q, selected⟩ := (p.findProc? name).attach | throw s!"missing worker '{name}'"
  let body ← certify q d.worker openCalls
  let t ← check name
  return ⟨t.val, t.property, q, selected, unit, rendered, d, body⟩

theorem worker_at {check : Typing.Entries p} {d : Workers.Definition unit symbol} {v : Image p name symbol output allow}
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
