-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Plain
import Vive.C.Scalar.Syntax
import Vive.Analysis.Associations
namespace Vive.Core.Native.ScalarC.Workers
open Vive.C.Scalar

/-- Lowering names the outer locals after their original slot number,
    and can omit an unobserved intermediate entirely. -/
def localIndex? (v : Variable) : Option Nat :=
  if v.name.startsWith "s" then (v.name.drop 1).toNat? else none

def binding (w : Worker B) (slot : Nat) : Option Variable :=
  w.params[slot]? <|> w.locals.find? (localIndex? · == some slot)

private theorem local_lookup (locals : List Variable) (i : Nat) :
    (locals.map fun v => (localIndex? v, v)).lookup (some i) = locals.find? (localIndex? · == some i) := by
  induction locals with
  | nil => rfl
  | cons v rest ih => simp only [List.map_cons,List.lookup_cons,List.find?_cons,Bool.beq_comm,ih]

abbrev Bindings (w : Worker B) := {read : Nat → Option Variable // read = binding w}

/-- Keep parameters positional and bind surviving locals by their original slot number. -/
def indexedBinding (w : Worker B) : Bindings w :=
  if h : w.locals = [] then
    ⟨(w.params[·]?),by funext i; simp [binding,h]⟩
  else
    let params := w.params.toArray
    let locals := Analysis.Associations.ofList (w.locals.map fun v => (localIndex? v, v))
    ⟨fun i => params[i]? <|> locals.lookup (some i), by
      funext i
      simp [params,locals,Analysis.Associations.ofList,binding,local_lookup]⟩

def layout (w : Worker) : Homes :=
  ⟨fun i => (binding w i).map Variable.place, fun _ => false⟩

def storage : Ty → Option CType
  | .boolean => some .boolean
  | ty => ty.intDomain?.map fun d => .fixed d.rep

private abbrev Parameters (slots : List Slot) (params : List Variable) :=
  slots.map (storage ·.ty) = params.map (some ·.ty)

/-- Compare the parameter types in place, without materializing two lists. -/
private def checkParameters : (slots : List Slot) → (params : List Variable) → Decidable (Parameters slots params)
  | [],[] => .isTrue rfl
  | [],_::_ | _::_,[] => .isFalse (by simp [Parameters])
  | arg::args,v::vs =>
    letI := checkParameters args vs
    decidable_of_iff (storage arg.ty = some v.ty ∧ Parameters args vs) (by simp [Parameters])

private abbrev Locals (arity slots : Nat) (locals : List Variable) :=
  ∀ v ∈ locals, (localIndex? v).any fun i => arity ≤ i && i < slots

abbrev Signature (q : CheckedProc) (w : Worker) :=
  Parameters q.decl.args w.params ∧ Locals w.params.length q.decl.slots.length w.locals

instance (q w) : Decidable (Signature q w) :=
  let arity := w.params.length
  let slots := q.decl.slotCount
  letI := checkParameters q.decl.args w.params
  decidable_of_iff (Parameters q.decl.args w.params ∧ Locals arity slots w.locals)
    (by simp only [Signature,arity,slots,Proc.slots_length])

abbrev HasType (w : Worker) (i : Nat) (ty : CType) := (binding w i).map Variable.ty = some ty

def ArgTypeAt (vars : Nat → Option Variable) (r : IntRep) : Arg → Prop
  | .lit n => intWord (r.decode n) = n
  | .reg i => (vars i).map Variable.ty = some (.fixed r)

instance (vars : Nat → Option Variable) (r : IntRep) (arg : Arg) : Decidable (ArgTypeAt vars r arg) := by
  cases arg <;> unfold ArgTypeAt <;> infer_instance

abbrev ArgType (w : Worker) := ArgTypeAt (binding w)

def Bindings.homes {w : Worker} (vars : Bindings w) : Homes :=
  ⟨fun i => (vars.val i).map Variable.place, fun _ => false⟩

theorem Bindings.homes_eq {w : Worker} (vars : Bindings w) : vars.homes = layout w := by
  simp only [homes,layout,vars.property]

def Bindings.read {w : Worker} (vars : Bindings w) (i : Nat) : Option {v // binding w i = some v} :=
  match h : vars.val i with
  | none => none
  | some v => some ⟨v,vars.property ▸ h⟩

def Bindings.hasType (vars : Bindings w) (i : Nat) (ty : CType) : Decidable (HasType w i ty) :=
  decidable_of_iff ((vars.val i).map Variable.ty = some ty) (by rw [vars.property])

def Bindings.argType (vars : Bindings w) (r : IntRep) (arg : Arg) : Decidable (ArgType w r arg) :=
  match arg with
  | .lit n => inferInstanceAs (Decidable (intWord (r.decode n) = n))
  | .reg i => vars.hasType i (.fixed r)

private def operandRep (lookup : Nat → Option Variable) (op : IntOp) (y : Arg) : IntRep :=
  if op.fn.shifts then
    match y with
    | .reg i => match (lookup i).map Variable.ty with
      | some (.fixed r) => r
      | _ => op.src
    | .lit _ => IntDomain.word.rep
  else op.src

abbrev RightTypeAt (vars : Nat → Option Variable) (op : IntOp) (y : Arg) :=
  ArgTypeAt vars (operandRep vars op y) y

abbrev RightType (w : Worker) := RightTypeAt (binding w)

theorem RightTypeAt.source (ok : RightTypeAt vars op y) :
    ∃ r, ArgTypeAt vars r y ∧ (op.rightRep = r ∨ op.rightRep = IntDomain.word.rep) := by
  refine ⟨_,ok,?_⟩
  by_cases count : op.fn.shifts
  · exact .inr (by simp [IntOp.rightRep,count])
  · exact .inl (by simp [IntOp.rightRep,operandRep,count])

theorem RightType.data (ok : RightType w op y) (data : ¬op.fn.shifts) : ArgType w op.src y := by
  simpa only [RightType,RightTypeAt,ArgType,operandRep,if_neg data] using ok

abbrev ValidDomain (d : IntDomain) := d.rep.lower ≤ d.lo ∧ d.lo ≤ d.hi ∧ d.hi ≤ d.rep.upper

abbrev TypesAt (vars : Nat → Option Variable) (op : IntOp) (dst : Nat) (x y : Arg) :=
  ValidDomain op.dst ∧ (op.fn == .cast ∨ op.src = op.dst.rep) ∧
    (vars dst).map Variable.ty = some (.fixed op.dst.rep) ∧ ArgTypeAt vars op.src x ∧ RightTypeAt vars op y

abbrev PlainTypesAt (vars : Nat → Option Variable) (op : IntOp) (dst : Nat) (x y : Arg) :=
  ValidDomain op.dst ∧ Plain.Compatible op ∧ (op.fn.compares → op.dst = .word) ∧
    (vars dst).map Variable.ty = some (Plain.resultType op) ∧ ArgTypeAt vars op.src x ∧ RightTypeAt vars op y

abbrev Types (w : Worker) := TypesAt (binding w)
abbrev PlainTypes (w : Worker) := PlainTypesAt (binding w)

end Vive.Core.Native.ScalarC.Workers
