-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Checked
import Vive.Core.Instantiation.Callees
import Vive.C.Scalar.Worker

/-!
# Translation validation for a scalar C worker

The parser supplies the function's real parameter and local declarations.
Their order determines physical homes. At every paired Core PC and C
label, the checker compares the operation, values, and both successors.
The table of pairs contains the entry and is closed under the required
successors. A loop needs one pair per label.
-/

namespace Vive.Core.Native.ScalarC.Workers
open Vive.C.Scalar

def layout (w : Worker) : Homes :=
  ⟨fun i => (w.vars[i]?).map Variable.place, fun _ => false⟩

private def storage (ty : Ty) : Option CType :=
  ty.intDomain?.map fun d => .fixed d.rep

abbrev Signature (q : CheckedProc) (w : Worker) :=
  q.decl.args.map (storage ·.ty) = w.params.map (some ·.ty) ∧
  q.decl.locals.map (storage ·.ty) = w.locals.map (some ·.ty)

abbrev HasType (w : Worker) (i : Nat) (ty : CType) := (w.vars[i]?).map Variable.ty = some ty

def ArgType (w : Worker) (r : IntRep) : Arg → Prop
  | .lit n => intWord (r.decode n) = n
  | .reg i => HasType w i (.fixed r)

instance (w : Worker) (r : IntRep) (arg : Arg) : Decidable (ArgType w r arg) := by
  cases arg <;> unfold ArgType <;> infer_instance

abbrev ValidDomain (d : IntDomain) := d.rep.lower ≤ d.lo ∧ d.lo ≤ d.hi ∧ d.hi ≤ d.rep.upper

abbrev Types (w : Worker) (op : IntOp) (dst : Nat) (x y : Arg) :=
  ValidDomain op.dst ∧ (op.fn == .cast ∨ op.src = op.dst.rep) ∧
    HasType w dst (.fixed op.dst.rep) ∧ ArgType w op.src x ∧ ArgType w op.src y

def jump (pc : Nat) : Block := .transfer ⟨[],[],C.label pc⟩

def copy (x y : Variable) (yes : Nat) : Block :=
  .transfer ⟨[],[.assign (.outer y.place) (.load (.outer x.place))],C.label yes⟩

inductive Copy : Op → Nat → Nat → Bool → Prop where
  | duplicate : Copy (.scalar dst (.copy src)) src dst false
  | move : Copy (.move src dst) src dst true

inductive Rule (w : Worker) (pcs : List Nat) : Instr → Block → Prop where
  | ret : Rule w pcs (.ret ok) (.ret ok)
  | jump (next : pc ∈ pcs) : Rule w pcs (.jump pc) (jump pc)
  | integer (typed : Types w op dst x y) (c : ScalarC.Certificate (layout w) op x y dst
      (C.label yes) (C.label no) (some fragment)) (ok : yes ∈ pcs) (err : no ∈ pcs) :
      Rule w pcs (.step (.scalar dst (.integer op x y)) yes no) (.transfer fragment)
  | copy (op : Copy i src dst move) (left : w.vars[src]? = some x) (right : w.vars[dst]? = some y)
      (same : x.ty = y.ty) (ok : yes ∈ pcs) : Rule w pcs (.step i yes no) (copy x y yes)
  | clear (ok : yes ∈ pcs) : Rule w pcs (.step (.clear dst) yes no) (jump yes)

private def checkCopy (w : Worker) (pcs : List Nat) (op : Copy i src dst move) (b : Block) (yes no : Nat) :
    Option (PLift (Rule w pcs (.step i yes no) b)) :=
  match left : w.vars[src]?, right : w.vars[dst]? with
  | some x,some y =>
    if h : x.ty = y.ty ∧ yes ∈ pcs ∧ copy x y yes = b then
      some ⟨h.2.2 ▸ Rule.copy op left right h.1 h.2.1⟩
    else none
  | _,_ => none

def checkRule (w : Worker) (pcs : List Nat) (i : Instr) (b : Block) : Option (PLift (Rule w pcs i b)) :=
  match i,b with
  | .ret value,b =>
    if same : Block.ret value = b then some ⟨same ▸ Rule.ret⟩ else none
  | .jump j,b =>
    if h : j ∈ pcs ∧ jump j = b then some ⟨h.2 ▸ Rule.jump h.1⟩ else none
  | .step (.scalar dst (.integer op x y)) yes no,.transfer f => do
    let c ← ScalarC.certify? (layout w) op x y dst (C.label yes) (C.label no) (some f)
    if h : Types w op dst x y ∧ yes ∈ pcs ∧ no ∈ pcs then
      return ⟨Rule.integer h.1 c h.2.1 h.2.2⟩
    else none
  | .step (.scalar _ (.copy _)) yes no,b => checkCopy w pcs .duplicate b yes no
  | .step (.move ..) yes no,b => checkCopy w pcs .move b yes no
  | .step (.clear _) yes _,b =>
    if h : yes ∈ pcs ∧ jump yes = b then some ⟨h.2 ▸ Rule.clear h.1⟩ else none
  | _,_ => none

abbrev Point (q : CheckedProc) (w : Worker) (pcs : List Nat) (pc : Nat) :=
  ∃ i b, q.code[pc]? = some i ∧ w.fetch (C.label pc) = some b ∧ Rule w pcs i b

private def checkPoint (q : CheckedProc) (w : Worker) (pcs : List Nat) (pc : Nat) :
    Option (PLift (Point q w pcs pc)) :=
  match a : q.code[pc]?, b : w.fetch (C.label pc) with
  | some i,some f => (checkRule w pcs i f).map fun r => ⟨i,f,a,b,r.down⟩
  | _,_ => none

private def checkAll (q : CheckedProc) (w : Worker) (pcs : List Nat) :
    (rest : List Nat) → Result (PLift (∀ pc ∈ rest, Point q w pcs pc))
  | [] => .ok ⟨by simp⟩
  | pc :: tail => do
    let some pair := checkPoint q w pcs pc | throw s!"PC {pc}: unproved C block or successor"
    let rest ← checkAll q w pcs tail
    return ⟨List.forall_mem_cons.mpr ⟨pair.down,rest.down⟩⟩

structure Certificate (q : CheckedProc) (w : Worker) where
  signature : Signature q w
  pcs : List Nat
  entry : w.entry = C.label 0
  starts : 0 ∈ pcs
  sites : ∀ pc ∈ pcs, Point q w pcs pc

def certify (q : CheckedProc) (w : Worker) : Result (Certificate q w) := do
  let pcs := (List.range q.code.size).filter fun pc => (w.fetch (C.label pc)).isSome
  if h : Signature q w ∧ w.entry = C.label 0 ∧ 0 ∈ pcs then
    return ⟨h.1,pcs,h.2.1,h.2.2,(← checkAll q w pcs pcs).down⟩
  else throw "unsupported C slot layout or entry label"

/-- Find the first source form outside the scalar rules before paying
    to render a translation unit for a coverage query. -/
def outside? (q : CheckedProc) : Option (Option Nat × String) := Id.run do
  if q.decl.nativeLeaf.isSome then return some (none, "external worker")
  for s in q.decl.slots do
    if (storage s.ty).isNone then return some (none, s!"scalar C worker has a {s.ty.spelling} slot")
  for (ins,pc) in q.reachable.toOption.getD [] do
    let supported := match ins with
      | .ret _ | .jump _ | .step (.scalar _ (.copy _)) .. | .step (.move ..) .. | .step (.clear _) .. => true
      | .step (.scalar _ (.integer op ..)) .. => op.fn.checked
      | _ => false
    if !supported then return some (some pc, "instruction outside the scalar C rules")
  return none

end Vive.Core.Native.ScalarC.Workers
