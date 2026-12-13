-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Names
import Vive.C.Objects.Bindings
import Vive.C.Objects.Tables

namespace Vive.Core.Native.ObjectC
namespace ABI
open C.Objects (Worker Storage Lvalue binding)
open C.Objects.Declarations (Registry Table)
open Reference.ObjectCodec (Declaration)
open ScalarC (homes)

private def viewElem : Ty → Option Ty
  | .view _ t => some t
  | _ => none

def neededType (e : Emitter) : Op → Option Ty
  | .view d a _ _ l => viewElem ((types e).ty (if l.mode = .toBytes then a else d))
  | .project _ a .. => viewElem ((types e).ty a)
  | .beginPrefix .. | .openPrefix .. | .closePrefix .. | .pushPrefix .. | .popPrefix ..
  | .lend .. | .restore .. | .reborrow .. => none
  | .fill d .. | .read d .. | .write _ _ d _ => some ((types e).ty d)

def Same (s : ObjectShape) : Op → Prop
  | .view _ _ _ _ l => s.layout = l.layout
  | .project _ _ _ pr => s = pr.parent
  | .read _ _ _ t | .write _ _ _ t => s = t
  | .beginPrefix .. | .openPrefix .. | .closePrefix .. | .pushPrefix .. | .popPrefix ..
  | .lend .. | .restore .. | .reborrow .. => False
  | .fill _ _ n => match s with | .array m _ => n = m | _ => False

instance : Decidable (Same s op) := by unfold Same; split <;> (try split) <;> infer_instance

structure Description (reg : Registry) (e : Emitter) (op : Op) where
  ty : Ty
  selected : neededType e op = some ty
  shape : ObjectShape
  compiled : ObjectShape.ofType e.graph.records ty = .ok shape
  form : Same shape op
  represented : Physical reg (e.layout.ctype ty) shape

def describe (reg : Registry) (e : Emitter) (op : Op) : Option (Description reg e op) :=
  match selected : neededType e op with
  | none => none
  | some ty =>
    match h : ObjectShape.ofType e.graph.records ty with
    | .error _ => none
    | .ok s =>
      if ok : Same s op then
        (physical reg (e.layout.ctype ty) s).map fun rep => ⟨ty,selected,s,h,ok,rep.down⟩
      else none

theorem Description.parent (h : Description reg e (.project dst src idx pr))
    (input : (types e).ty src = .view perm outer) : Physical reg (e.layout.ctype outer) pr.parent := by
  have sel := h.selected
  simp only [neededType,input,viewElem,Option.some.injEq] at sel
  have shape : h.shape = pr.parent := h.form
  simpa only [←sel,shape] using h.represented

/-- Every reachable element of the projected field has the same
    type and displacement in the emitted C declaration tree. -/
theorem Description.projected (h : Description reg e (.project dst src idx pr))
    (spec : Declaration (types e) dst src pr) (hit : j < pr.count) :
    ∃ name, path reg (e.layout.ctype spec.outer) (spec.route.indices j) = some (name,pr.offset+j*pr.layout.size) ∧
      Physical reg name spec.element := (h.parent spec.input).selected spec.resolution j hit

structure Need where
  slot : Nat
  type_ : Option String
  edit : Bool

def typed (e : Emitter) (slot : Nat) (write : Bool) : Need := ⟨slot,some (e.layout.ctype ((types e).ty slot)),write⟩
def number (slot : Nat) : Need := ⟨slot,none,false⟩
def word : Arg → List Need
  | .lit _ => []
  | .reg i => [number i]

def needed (e : Emitter) : Op → List Need
  | .beginPrefix .. | .openPrefix .. | .closePrefix .. | .pushPrefix .. | .popPrefix ..
  | .lend .. | .restore .. => []
  | .reborrow d a | .fill d a _ => [typed e d true,typed e a false]
  | .view d a o n _ => typed e d true :: typed e a false :: word o ++ word n
  | .project d a i _ | .read d a i _ => typed e d true :: typed e a false :: word i
  | .write d i a s => typed e d false :: (if (stage s).isSome then number a else typed e a false) :: word i

def Need.accepts (n : Need) (v : Lvalue) :=
  (!n.edit || !v.constant) && match n.type_ with
    | some name => v.ty == name
    | none => (Storage.named v.ty).isSome

def Need.ready (n : Need) (e : Emitter) (w : Worker) (reg : Registry) :=
  (((homes e).place n.slot).bind (binding reg w)).any n.accepts

def FixedArray (table : Table) (e : Emitter) (dst src n : Nat) :=
  let name := e.layout.ctype ((types e).ty dst)
  table.array name = some ⟨name,e.layout.ctype ((types e).ty src),n⟩

instance : Decidable (FixedArray table e dst src n) := by unfold FixedArray; infer_instance

def lender (table : Table) (e : Emitter) (src : Nat) : Bool :=
  let ty := (types e).ty src
  let name := e.layout.ctype ty.referent
  (!(ty matches .ref _) || table.refs.get.lookup (e.layout.ctype ty) == some name) &&
    match ty.referent with
    | .array n t => table.array name == some ⟨name,e.layout.ctype t,n⟩
    | _ => true

def Spec (table : Table) (e : Emitter) : Op → Type
  | .reborrow _ a => PLift (lender table e a)
  | .fill d a n => PLift (FixedArray table e d a n)
  | op => Description table.objects e op

def specification (table : Table) (e : Emitter) : (op : Op) → Option (Spec table e op)
  | .beginPrefix .. | .openPrefix .. | .closePrefix .. | .pushPrefix .. | .popPrefix ..
  | .lend .. | .restore .. => none
  | .reborrow _ a => if h : lender table e a then some ⟨h⟩ else none
  | .fill d a n => if h : FixedArray table e d a n then some ⟨h⟩ else none
  | .read d a i s => describe table.objects e (.read d a i s)
  | .write d i a s => describe table.objects e (.write d i a s)
  | .view d a o n l => describe table.objects e (.view d a o n l)
  | .project d a i p => describe table.objects e (.project d a i p)

structure Profile (table : Table) (w : Worker) (e : Emitter) (op : Op) where
  aliases : Nominal table.objects e op
  description : Spec table e op
  variables : (needed e op).all (fun n => n.ready e w table.objects)

def profile (table : Table) (w : Worker) (e : Emitter) (op : Op) : Option (Profile table w e op) := do
  if aliases : Nominal table.objects e op then
    if ok : (needed e op).all (fun n => n.ready e w table.objects) then return ⟨aliases,← specification table e op,ok⟩
    else none
  else none

theorem Profile.variable (p : Profile table w e op) (use_ : n ∈ needed e op) :
    ∃ loc v, (homes e).place n.slot = some loc ∧ binding table.objects w loc = some v ∧ n.accepts v := by
  have h := List.all_eq_true.mp p.variables n use_
  unfold Need.ready at h
  cases slot : (homes e).place n.slot <;> simp only [slot,Option.bind] at h
  · contradiction
  rename_i pos
  cases b : binding table.objects w pos <;> simp only [b,Option.any] at h
  · contradiction
  exact ⟨_,_,rfl,b,h⟩

theorem Profile.typed (p : Profile table w e op) (use_ : ABI.typed e i write ∈ needed e op) :
    ∃ loc v, (homes e).place i = some loc ∧ binding table.objects w loc = some v ∧
      v.ty = e.layout.ctype ((types e).ty i) ∧ (write → v.constant = false) := by
  obtain ⟨l,v,found,type_,ok⟩ := p.variable use_
  refine ⟨l,v,found,type_,?_⟩
  cases write <;> simp [Need.accepts,ABI.typed] at ok ⊢
  · exact ok
  · exact ⟨ok.2,ok.1⟩

end ABI

end Vive.Core.Native.ObjectC
