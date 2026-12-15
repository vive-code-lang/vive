-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Core.Native.ScalarC.Tables
import Vive.Core.Native.ScalarC.Division
import Vive.Core.IR.BodyFlow
import Vive.Core.Native.ScalarC.Boolean
import Vive.C.Scalar.Worker.LabelIndex
import Std.Data.HashSet.Lemmas

/-!
# Translation validation for a scalar C worker

The parser supplies the function's real parameter and local declarations.
Parameter positions and local names determine logical slots. At every paired Core PC and C
label, the checker compares the operation, values, and both successors.
The table of pairs contains the entry and is closed under the required
successors. A loop needs one pair per label.
-/

namespace Vive.Core.Native.ScalarC.Workers
open Vive.C.Scalar

def copy (x y : Variable) (yes : Nat) : Block :=
  .transfer ⟨[],[.assign (.outer y.place) (.load (.outer x.place))],C.label yes⟩

inductive Copy : Op → Nat → Nat → Bool → Prop where
  | duplicate : Copy (.scalar dst (.copy src)) src dst false
  | move : Copy (.move src dst) src dst true

inductive Rule (proc : CheckedProc) (site : Nat) (w : Worker) (pcs : List Nat) : Instr → Block → Prop where
  | boolean (h : Boolean.Rule w pcs i b) : Rule proc site w pcs i b
  | division {plan : Bounds proc} (h : Division.Certifies plan site w pcs q r x y yes no b) : Rule proc site w pcs (.step (.divmod q r x y) yes no) b
  | word (h : WordRule proc site w pcs i b) : Rule proc site w pcs i b
  | ret : Rule proc site w pcs (.ret ok) (.ret ok)
  | jump (next : pc ∈ pcs) : Rule proc site w pcs (.jump pc) (jump pc)
  | integer (typed : Types w op dst x y) (c : ScalarC.Certificate (layout w) op x y dst
      (C.label yes) (C.label no) (some fragment)) (ok : yes ∈ pcs ∨ fragment.next ≠ C.label yes) (err : no ∈ pcs ∨ TotalCast op) :
      Rule proc site w pcs (.step (.scalar dst (.integer op x y)) yes no) (.transfer fragment)
  | plainInteger (typed : PlainTypes w op dst x y) (c : Plain.Certificate (layout w) op x y dst
      (C.label yes) (some fragment)) (ok : yes ∈ pcs) :
      Rule proc site w pcs (.step (.scalar dst (.integer op x y)) yes no) (.transfer fragment)
  | copy (op : Copy i src dst move) (left : binding w src = some x) (right : binding w dst = some y)
      (same : x.ty = y.ty) (ok : yes ∈ pcs) : Rule proc site w pcs (.step i yes no) (copy x y yes)
  | drop (plain : ∀ v ∈ proc.decl.args, v.ty.isWindow = false) (bound : (binding w i).isSome) (ok : yes ∈ pcs) :
      Rule proc site w pcs (.step (.drop i) yes no) (jump yes)
  | clear (ok : yes ∈ pcs) : Rule proc site w pcs (.step (.clear dst) yes no) (jump yes)
  | table (found : binding w i = some v) (typed : v.ty = .u64) (size : t.words.size < 2^64)
      (ok : yes ∈ pcs) (err : no ∈ pcs) : Rule proc site w pcs (.step (.lookup i t) yes no) (.transfer (lookup v t yes no stored))

/-- The block and successor lookups in one pass share their indexes.
    The proof for each successor still refers to the original PC list. -/
structure Targets (w : Worker B V) (pcs : List Nat) where
  blocks : w.LabelIndex
  present : DecidablePred (· ∈ pcs)

def Targets.prepare {w : Worker B V} (blocks : w.LabelIndex) (pcs : List Nat) : Targets w pcs :=
  if Worker.LabelIndex.short pcs then
    ⟨blocks,fun pc => decidable_of_iff (pcs.contains pc = true) List.contains_iff_mem⟩
  else
    let seen := Std.HashSet.ofList pcs
    ⟨blocks,fun pc => decidable_of_iff (seen.contains pc = true) (by
      simp only [seen, Std.HashSet.contains_ofList, List.contains_iff_mem])⟩

/-- Exact and projected storage use the same declared slots, labels and source bounds. -/
structure Frame (q : CheckedProc) (w : Worker) (pcs : List Nat) where
  signature : Signature q w
  entry : w.entry = C.label 0
  starts : 0 ∈ pcs
  vars : Bindings w
  targets : Targets w pcs
  plan : Bounds q

def Frame.prepare (labels : w.LabelIndex) (pcs : List Nat)
    (h : Signature q w ∧ w.entry = C.label 0 ∧ 0 ∈ pcs) : Frame q w pcs :=
  ⟨h.1,h.2.1,h.2.2,indexedBinding w,Targets.prepare labels pcs,bounds q⟩

private def checkCopy {w : Worker} (vars : Bindings w) (pcs : List Nat) [DecidablePred (· ∈ pcs)]
    (op : Copy i src dst move) (b : Block) (yes no : Nat) :
    Option (PLift (Rule proc site w pcs (.step i yes no) b)) :=
  match vars.read src, vars.read dst with
  | some ⟨x,left⟩,some ⟨y,right⟩ =>
    if h : x.ty = y.ty ∧ yes ∈ pcs ∧ copy x y yes = b then
      some ⟨h.2.2 ▸ Rule.copy op left right h.1 h.2.1⟩
    else none
  | _,_ => none

def checkRule (frame : Frame proc w pcs) (site : Nat) (i : Instr) (b : Block) :
    Option (PLift (Rule proc site w pcs i b)) :=
  let vars := frame.vars
  letI := frame.targets.present
  match i,b with
  | .step (.divmod q r x y) yes no,b =>
    if h : Division.Certifies frame.plan site w pcs q r x y yes no b then some ⟨.division h⟩ else none
  | .ret value,b =>
    if same : Block.ret value = b then some ⟨same ▸ Rule.ret⟩ else none
  | .jump j,b =>
    if h : j ∈ pcs ∧ jump j = b then some ⟨h.2 ▸ Rule.jump h.1⟩ else none
  | .step (.scalar dst (.integer op x y)) yes no,.transfer f => do
    if op.fn.checked then
      let c ← ScalarC.certify? vars.homes op x y dst (C.label yes) (C.label no) (some f)
      if h : TypesAt vars.val op dst x y ∧ (yes ∈ pcs ∨ f.next ≠ C.label yes) ∧ (no ∈ pcs ∨ TotalCast op) then
        return ⟨Rule.integer (by simpa only [vars.property] using h.1) (vars.homes_eq ▸ c) h.2.1 h.2.2⟩
      else none
    else
      let c ← Plain.certify? vars.homes op x y dst (C.label yes) (some f)
      if h : PlainTypesAt vars.val op dst x y ∧ yes ∈ pcs then
        return ⟨Rule.plainInteger (by simpa only [vars.property] using h.1) (vars.homes_eq ▸ c) h.2⟩
      else none
  | .step (.scalar _ (.copy _)) yes no,b => checkCopy vars pcs .duplicate b yes no
  | .step (.move ..) yes no,b => checkCopy vars pcs .move b yes no
  | .step (.drop i) yes _,b =>
    if h : (∀ v ∈ proc.decl.args, v.ty.isWindow = false) ∧ (vars.val i).isSome ∧ yes ∈ pcs ∧ jump yes = b then
      some ⟨h.2.2.2 ▸ Rule.drop h.1 (vars.property ▸ h.2.1) h.2.2.1⟩
    else none
  | .step (.clear _) yes _,b =>
    if h : yes ∈ pcs ∧ jump yes = b then some ⟨h.2 ▸ Rule.clear h.1⟩ else none
  | .step (.lookup i t) yes no,.transfer actual =>
    match vars.read i with
    | some ⟨v,found⟩ =>
      if h : v.ty = .u64 ∧ t.words.size < 2^64 ∧ yes ∈ pcs ∧ no ∈ pcs ∧
          ∃ stored, lookup v t yes no stored = actual then
        some ⟨by
          obtain ⟨ty,size,y,n,_,rfl⟩ := h
          exact Rule.table found ty size y n⟩
      else none
    | none => none
  | i,b =>
    (Boolean.check? vars pcs i b).map (fun h => ⟨.boolean h.down⟩) <|>
      (checkWord frame.plan site vars pcs i b).map (fun h => ⟨.word h.down⟩)

abbrev Point (q : CheckedProc) (w : Worker) (pcs : List Nat) (pc : Nat) :=
  ∃ i b, q.code[pc]? = some i ∧ w.fetch (C.label pc) = some b ∧ Rule q pc w pcs i b

private def checkPoint (frame : Frame q w pcs) (pc : Nat) : Option (PLift (Point q w pcs pc)) :=
  match a : q.code[pc]?, frame.targets.blocks.read (C.label pc) with
  | some i,some ⟨f,b⟩ => (checkRule frame pc i f).map fun r => ⟨i,f,a,b,r.down⟩
  | _,_ => none

structure Certificate (q : CheckedProc) (w : Worker) where
  signature : Signature q w
  pcs : List Nat
  entry : w.entry = C.label 0
  starts : 0 ∈ pcs
  sites : ∀ pc ∈ pcs, Point q w pcs pc

def positions (q : CheckedProc) (w : Worker) (labels : w.LabelIndex := w.labelIndex) :=
  let live := q.reachableMask.toOption
  (List.range q.code.size).filter fun pc => (live.all (·[pc]!)) && (labels.get (C.label pc)).isSome

@[inline] def readFrame (q : CheckedProc) (w : Worker)
    (read : (pcs : List Nat) → Frame q w pcs → Result α) : Result α :=
  let labels := w.labelIndex
  let pcs := positions q w labels
  if h : Signature q w ∧ w.entry = C.label 0 ∧ 0 ∈ pcs then
    read pcs (.prepare labels pcs h)
  else .error "unsupported C slot layout or entry label"

def certifyFrame (frame : Frame q w pcs) : Result (Certificate q w) := do
  let sites ← Certification.all (fun pc => match checkPoint frame pc with
    | some pair => .ok pair
    | none => .error s!"PC {pc}: unproved C block or successor") pcs
  return ⟨frame.signature,pcs,frame.entry,frame.starts,sites.down⟩

def certify (q : CheckedProc) (w : Worker) : Result (Certificate q w) :=
  readFrame q w fun _ frame => certifyFrame frame

def hasCalls (q : CheckedProc) := q.code.any fun i => match i with
  | .step (.call ..) .. => true
  | _ => false

/-- Find the first source form outside the scalar rules before paying
    to render a translation unit for a coverage query. -/
def outside? (q : CheckedProc) (calls := false) : Option (Option Nat × String) := Id.run do
  if q.decl.nativeLeaf.isSome then return some (none, "external worker")
  for s in q.decl.slots do
    if (storage s.ty).isNone then return some (none, s!"scalar C worker has a {s.ty.spelling} slot")
  for (ins,pc) in q.reachable.toOption.getD [] do
    let supported := match ins with
      | .ret _ | .jump _ | .step (.scalar _ (.copy _)) .. | .step (.move ..) .. | .step (.clear _) .. | .step (.drop _) .. => true
      | .step (.call _ _ _ []) .. => calls
      | .step (.lookup ..) .. | .step (.divmod ..) .. | .step (.countZeros ..) .. => true
      | .step (.set ..) .. | .step (.bin ..) .. | .step (.cmp ..) .. | .step (.select ..) .. => true
      | .step (.scalar _ (.integer ..)) .. => true
      | .step (.scalar _ op) .. => Boolean.supported op
      | _ => false
    if !supported then return some (some pc, "instruction outside the scalar C rules")
  return none

end Vive.Core.Native.ScalarC.Workers
