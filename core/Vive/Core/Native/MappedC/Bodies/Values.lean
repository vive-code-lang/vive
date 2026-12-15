-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Premises
import Vive.Core.Native.MappedC.Bodies.Context

/-! Compare logical field ordinals, values and tests with their mapped
C selectors and expressions. Each rule states its input requirements. -/
namespace Vive.Core.Native.MappedC.Bodies
open Vive.C.Mapped.Body (Vars Expr Test Element)
open ScalarC.Workers (Formula)
open Analysis (Premises)

/-- A logical word operand loads the declared uint64_t object that
resolves to its slot in the parsed C function. -/
def destination (vs : Vars) (i : Nat) : Option Vive.C.Scalar.Variable := do
  let v ← vs.slot? i
  if v.ty = .word ∧ vs.id? v.place = some i then return ⟨.u64,v.name,v.pointer⟩
  else none

def home (vs : Vars) (i : Nat) := (destination vs i).map Vive.C.Scalar.Variable.place

def homes (vs : Vars) : ScalarC.Homes := ⟨home vs,fun _ => false⟩

def integerHome (vs : Vars) (i : Nat) : Option Vive.C.Scalar.Place := do
  let v ← vs.slot? i
  guard (vs.id? v.place = some i)
  return v.place

def integerHomes (vs : Vars) : ScalarC.Homes := ⟨integerHome vs,fun _ => false⟩

def plain (vs : Vars) (op : IntOp) (x y : Arg) : Option Vive.C.Scalar.Expr := do
  ScalarC.Plain.expression? op (← (integerHomes vs).arg x) (← (integerHomes vs).arg y)

def hasInteger (vs : Vars) (r : Row) (k : IntRep) : Arg → Prop
  | .lit w => intWord (k.decode w) = w
  | .reg i => vs.type? i = some (.integer k) ∧
      ((k = IntDomain.word.rep ∧ (i,.word) ∈ r) ∨
       (k = IntDomain.octet.rep ∧ (i,.octet) ∈ r) ∨ (i,.fixed k) ∈ r)

instance : Decidable (hasInteger vs r k x) := by cases x <;> unfold hasInteger <;> infer_instance

abbrev IntegerInputs (vs : Vars) (r : Row) (op : IntOp) (x y : Arg) :=
  ScalarC.Workers.ValidDomain op.dst ∧ hasInteger vs r op.src x ∧ hasInteger vs r op.rightRep y

abbrev PlainInputs (vs : Vars) (r : Row) (op : IntOp) (x y : Arg) :=
  IntegerInputs vs r op x y ∧ ScalarC.Plain.Compatible op ∧ (op.fn.compares → op.dst ≠ .octet)

abbrev CheckedInputs (vs : Vars) (r : Row) (d : Nat) (op : IntOp) (x y : Arg) :=
  IntegerInputs vs r op x y ∧ (op.fn ≠ .cast → op.src = op.dst.rep) ∧ vs.type? d = some (.integer op.dst.rep)

inductive Computes (w : Context) (pc : Nat) (s : Schema) (r : Row) : Op → Nat → Logical → Expr → Prop where
  | integer (inputs : PlainInputs w.worker.vars r op x y) (term : plain w.worker.vars op x y = some e) :
      Computes w pc s r (.scalar d (.integer op x y)) d (if op.fn.compares then .flag else .integer op.dst)
        (.assigned (if op.fn.compares then .flag else .integer op.dst.rep) e)
  | set (arg : hasWord r x) : Computes w pc s r (.set d x) d .word (.value x)
  | copy (arg : (i,t) ∈ r) : Computes w pc s r (.scalar d (.copy i)) d t (.value (.reg i))
  | tag (arg : (i,.product ty) ∈ r) (variant : s.members? ty = none) :
      Computes w pc s r (.scalar d (.tag i false)) d .word (.tag i)
  | flag (arg : (i,.flag) ∈ r) : Computes w pc s r (.scalar d (.wordOfBool i)) d .word (.fromFlag i)
  | literal : Computes w pc s r (.scalar d (.boolSet b)) d .flag (.literal b)
  | different (a : (x,.flag) ∈ r) (b : (y,.flag) ∈ r) :
      Computes w pc s r (.scalar d (.boolXor x y)) d .flag (.different x y)
  | mask32 (arg : (i,.lowWord) ∈ r) (small : k.toNat < 2^32) :
      Computes w pc s r (.bin .band d (.reg i) (.lit k)) d .word (.mask32 i k)
  | truncate (f : Formula) (reads : ∀ x ∈ f.args, hasWord r x)
      (target : ScalarC.Workers.Rendered w.proc pc (homes w.worker.vars) (homes w.worker.vars) f e) :
      Computes w pc s r (f.source d) d .lowWord (.numeric (.cast .u32 e))
  | numeric (f : Formula) (reads : ∀ x ∈ f.args, hasWord r x)
      (target : ScalarC.Workers.Rendered w.proc pc (homes w.worker.vars) (homes w.worker.vars) f e) :
      Computes w pc s r (f.source d) d .word (.numeric e)
  | length (arg : (i,t) ∈ r) (extent : hasLength t) : Computes w pc s r (.len d i) d .word (.length i)
  | field (arg : (i,.host (.record name)) ∈ r) (mapping : s.field name j = some f) :
      Computes w pc s r (.host (.field d i name f.name j)) d f.ty (.field i f.select)

structure Assignment (w : Context) (pc : Nat) (s : Schema) (r : Row) (op : Op) where
  dst : Nat
  sort : Logical
  rhs : Expr
  computes : Computes w pc s r op dst sort rhs

def typed (r : Row) (i : Nat) : Option {t // (i,t) ∈ r} := do
  let ⟨t,hit⟩ ← (r.lookup i).attach
  return ⟨t,by obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit; simp [eq]⟩

@[macro_inline] private def computed? (rule : p) [Premises p (Computes w pc s r op dst t rhs)] :
    Option (Assignment w pc s r op) := do
  let ok ← Premises.check? (conclusion := Computes w pc s r op dst t rhs) rule
  return ⟨dst,t,rhs,ok.down⟩

private def mask? (w : Context) (pc : Nat) (s : Schema) (r : Row) : (op : Op) → Option (Assignment w pc s r op)
  | .bin .band _ (.reg _) (.lit _) => computed? Computes.mask32
  | _ => none

def assignment? (w : Context) (pc : Nat) (actual : Vive.C.Mapped.Body.Block) (s : Schema) (r : Row) : (op : Op) → Option (Assignment w pc s r op)
  | .scalar d (.integer op x y) =>
    if h : PlainInputs w.worker.vars r op x y then
      match term : plain w.worker.vars op x y with
      | some _ => some ⟨d,_,_,.integer h term⟩
      | none => none
    else none
  | .set .. => computed? Computes.set
  | .scalar _ (.copy i) => do
    let ⟨_,h⟩ ← typed r i
    computed? (Computes.copy h)
  | .scalar _ (.tag i false) => do
    let .product ty ← w.sort i | none
    computed? (Computes.tag (ty := ty))
  | .scalar _ (.wordOfBool _) => computed? Computes.flag
  | .scalar _ (.boolSet _) => computed? Computes.literal
  | .scalar _ (.boolXor ..) => computed? Computes.different
  | .len _ i => do
    let ⟨_,h⟩ ← typed r i
    computed? (Computes.length h)
  | .host (.field d i name fld j) =>
    match mapping : s.field name j with
    | some f =>
      if h : (i,.host (.record name)) ∈ r ∧ f.name = fld then
        some ⟨d,f.ty,.field i f.select,h.2 ▸ .field h.1 mapping⟩
      else none
    | none => none
  | op => numeric op
where
  numeric (op : Op) : Option (Assignment w pc s r op) := do
    if let some entry := mask? w pc s r op then return entry
    let ⟨dst,f,original⟩ ← ScalarC.Workers.writes op
    if reads : ∀ x ∈ f.args, hasWord r x then
      let slots := homes w.worker.vars
      let term ← match actual with
        | .assign _ (.numeric e) _ => some e
        | _ => f.targetAt slots
      if let .cast .u32 inner := term then
        if Vars.type? w.worker.vars dst == some .u32 then
          let target ← ScalarC.Workers.checkTarget w.words pc slots slots f inner
          return ⟨dst,.lowWord,.numeric (.cast .u32 inner),original ▸ .truncate f reads target.down⟩
      let target ← ScalarC.Workers.checkTarget w.words pc slots slots f term
      return ⟨dst,.word,.numeric term,original ▸ .numeric f reads target.down⟩
    else none

inductive Decides (r : Row) : Op → Test → Prop where
  | cmp (a : hasWord r x) (b : hasWord r y) : Decides r (.cmp op x y) (.cmp op x y)
  | flagEq (a : (x,.flag) ∈ r) (b : (y,.flag) ∈ r) : Decides r (.boolEq x y) (.flagEq x y)
  | text (a : (x,.host .text) ∈ r) (b : (y,.host .text) ∈ r) : Decides r (.host (.textEq x y)) (.equal x y)

def condition? (r : Row) : (op : Op) → Option {test // Decides r op test}
  | .cmp .. => Premises.witness? Decides.cmp
  | .boolEq .. => Premises.witness? Decides.flagEq
  | .host (.textEq ..) => Premises.witness? Decides.text
  | _ => none

structure Access (s : Schema) (r : Row) (src : Nat) (idx : Arg) where
  kind : HostView.Element
  physical : Element
  member : (src,.host (.slice kind)) ∈ r
  expected : s.element kind = some physical
  index : hasWord r idx

def access? (s : Schema) (r : Row) (src : Nat) (idx : Arg) : Option (Access s r src idx) := do
  let ⟨.host (.slice e),read⟩ ← typed r src | none
  if valid : hasWord r idx then
    let ⟨elem,found⟩ ← (s.element e).attach
    return ⟨e,elem,read,found,valid⟩
  else none

end Vive.Core.Native.MappedC.Bodies
