-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.Optimize.BitDemand.Masks
import Vive.Core.Typing.Indexed

/-! A bit-demand certificate indexed by raw Core program counters
    and mutable slots. A caller needs the callee's entry bits and the
    suspended locals used on either continuation. Each callee exit
    publishes the bits required after the corresponding restoration. -/
namespace Vive.Core.BitDemand.Flow

/-- A slot query captures the common facts for one instruction or call. -/
@[ext] structure Need where
  bits : Nat → UInt64

instance : CoeFun Need (fun _ => Nat → UInt64) := ⟨Need.bits⟩

abbrev Row := Array UInt64
abbrev full : UInt64 := 0xffffffffffffffff
def total : Need := ⟨fun _ => full⟩
def empty : Need := ⟨fun _ => 0⟩
def Row.need (r : Row) : Need := ⟨fun i => r[i]?.getD full⟩

def union (a b : Need) : Need := ⟨fun i => a i ||| b i⟩

def keep (d : Need) (dst : Nat) : Need := ⟨fun i => if i = dst then 0 else d i⟩
def update (d : Need) (src : Nat) (bits : UInt64) : Need := ⟨fun i => if i = src then bits ||| d i else d i⟩
def read (d : Need) (arg : Arg) (bits : UInt64) := match arg with
  | .reg i => update d i bits
  | .lit _ => d

def known : Arg → SSA.WordFacts.Known
  | .lit n => SSA.WordFacts.literal n
  | .reg _ => {}

def inputs (f : Bin) (x y : Arg) (mask : UInt64) :=
  if mask = 0 then (0,0) else Id.run (operands (fun _ a => pure (known a)) f x y mask)

def uses (yes no : Need) : Op → Need
  | .endLoans _ => yes
  | .clear dst | .drop dst | .len dst _ => keep yes dst
  | .set dst a => read (keep yes dst) a (yes dst)
  | .bin f dst a b =>
    let (x,y) := inputs f a b (yes dst)
    read (read (keep yes dst) a x) b y
  | .select _ dst a b x y =>
    let values := read (read (keep yes dst) x (yes dst)) y (yes dst)
    read (read values a full) b full
  | .cmp _ a b => read (read (union yes no) a full) b full
  | .byteLoad dst _ i _ | .octetLoad dst _ i _ => read (union (keep yes dst) no) i full
  | .byteStore _ i v _ => read (read (union yes no) i full) v full
  | .scalar dst (.project src ⟨true,[]⟩) | .borrow dst src ⟨false,[]⟩ => update (keep yes dst) src (yes dst)
  | _ => total

/-- Several formals can observe the same caller slot. -/
def receive (entry : Need) (passed : Std.HashMap Nat UInt64) (pair : Nat × Nat) :=
  let (actual, formal) := pair
  passed.alter actual fun prior => some (entry formal ||| prior.getD 0)

/-- Transferred slots carry entry demands. Locals kept by the caller carry
    the union of the demands on its two continuations. -/
def Need.withInputs (rest : Need) (passed : Std.HashMap Nat UInt64) : Need :=
  ⟨fun i => match passed[i]? with | some bits => bits | none => rest i⟩

def passing (args : List Nat) (entry rest : Need) : Need :=
  rest.withInputs (args.zipIdx.foldl (receive entry) {})

def returning (args : List Nat) (need_ : Need) : Need :=
  let actuals := args.toArray
  ⟨fun i => actuals[i]?.elim 0 need_⟩

def public (decl : Proc) : Need :=
  let arity := decl.args.length
  ⟨fun i => if i < arity then full else 0⟩

structure Points where
  labels : Array Row := #[]
  success : Row := #[]
  refusal : Row := #[]
  deriving Inhabited, Repr, BEq

def Points.atPC (a : Points) (pc : Nat) := a.labels[pc]?.getD #[]
def Points.after (a : Points) (ok : Bool) := if ok then a.success else a.refusal

structure Table where
  procedures : Std.HashMap String Points

instance : CoeFun Table (fun _ => String → Points) := ⟨fun t name => t.procedures.getD name {}⟩

def Points.required (points : Points) (t : Table) (ins : Instr) : Need :=
  let d := fun pc => Row.need (points.atPC pc)
  match ins with
  | .fault => empty
  | .ret ok => Row.need (points.after ok)
  | .jump pc => d pc
  | .step (.call callee _ args []) yes no =>
    passing args (Row.need ((t callee).atPC 0)) (union (d yes) (d no))
  | .step op yes no => uses (d yes) (d no) op

abbrev required (t : Table) (name : String) := (t name).required t

abbrev Reads := String → Nat → ByteLayout → Footprint

abbrev whole : Reads := fun _ _ => Footprint.full

def loadSite : Op → Option (Nat × ByteLayout)
  | .byteLoad dst _ _ l | .octetLoad dst _ _ l => some (dst,l)
  | _ => none

def field : Instr → Option ByteLayout
  | .step op .. => (loadSite op).map Prod.snd
  | _ => none

abbrev original (pick : Reads) (name : String) (pc : Nat) (ins : Instr) :=
  ∀ l ∈ (field ins).toList, pick name pc l = Footprint.full l

def selected (plans : Std.HashMap String Plan) : Reads := fun name => (plans.getD name {}).read

def fits (l : ByteLayout) (mask : UInt64) (f : Footprint) :=
  let low := f.shift/8
  f.logical = l ∧ low + f.layout.bytes ≤ l.bytes ∧ (f.layout = .u8 ∨ f.layout.bigEndian = l.bigEndian) ∧
    f.shift = 8*low ∧ f.offset = (if l.bigEndian then l.bytes-low-f.layout.bytes else low) ∧
    ∀ i ∈ List.range l.bytes, (mask >>> (8*i).toUInt64).toUInt8 ≠ 0 → low ≤ i ∧ i < low+f.layout.bytes

instance : Decidable (fits l mask f) := by
  unfold fits
  repeat' first | exact Typing.decideRange _ _ | refine @instDecidableAnd _ _ inferInstance ?_

/-- Construct the demand once before checking all slots. Expanding this
    predicate in each caller would rebuild a call's index at every slot. -/
def supports (r : Row) (d : Need) := ∀ i ∈ List.range r.size, d i &&& r.need i = d i
instance : Decidable (supports r d) := Typing.decideRange r.size _

def effects (r : Reads) (t : Table) (name : String) (pc : Nat) : Instr → Prop
  | .step (.byteLoad dst _ _ l) y _ | .step (.octetLoad dst _ _ l) y _ =>
      fits l (Row.need ((t name).atPC y) dst) (r name pc l)
  | .step (.call callee _ args _) y n =>
      supports ((t callee).after true) (returning args (Row.need ((t name).atPC y))) ∧
      supports ((t callee).after false) (returning args (Row.need ((t name).atPC n)))
  | _ => True
instance : Decidable (effects r t name pc ins) := by unfold effects; split <;> infer_instance

abbrev site (r : Reads) (t : Table) (name : String) (ins : Instr) (pc : Nat) :=
  supports ((t name).atPC pc) (required t name ins) ∧ effects r t name pc ins

abbrev sound (r : Reads) (t : Table) (q : CheckedProc) :=
  ∀ pair ∈ q.code.toList.zipIdx, site r t q.decl.name pair.1 pair.2

abbrev exposed (t : Table) (q : CheckedProc) :=
  ∀ ok : Bool, supports ((t q.decl.name).after ok) (public q.decl)

structure Certificate (p : Checked) (root : String) (r : Reads) where
  table : Table
  covers : ∀ q ∈ p.procs, sound r table q
  result : ∀ q ∈ p.procs, q.decl.name = root → exposed table q

end Vive.Core.BitDemand.Flow
