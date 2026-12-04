-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Sparse.Access
import ViveProofs.CoreSyntax.StorageOp.Selection

/-! A direct field exchange selects the first visible record and
    the ordinal of its first matching field at the supplied type
    arguments. The replacement slot has that field's exact type. -/
namespace ViveProofs.CoreSyntax.StorageOp.Sparse
open Vive.Core (Record Op Field Ty)
open Vive.Core.Check (OperandScope)
open SystemOp (Typed)

def Open (scope : OperandScope) (r : Record) :=
  r.canOpenFrom (some scope.decl.origin) ∧ ¬r.isHostOwned ∧ r.cases = []

def Resident (rs : List Record) (s : OperandScope) (source field item : String) (table k value : Nat) :=
  ∃ name args r f, Typed s source (.slots (.named name args)) table ∧ First rs Record.name name r ∧ Open s r ∧
    First (r.fieldsAt args).zipIdx (fun v => v.1.name) field (f,k) ∧ Typed s item f.ty value ∧ table ≠ value

def Exchange (records : List Record) (s : OperandScope) (source index field item : String) (op : Op) :=
  ∃ table k value w, Resident records s source field item table k value ∧
    SystemOp.Word s index w ∧ op = .exchangeField table w k value

private theorem resident_roles (h : Resident records s source field item table k value) (src : Named s source) (dst : Named s item) (data : FieldsNamed records) :
    Place source ∧ Header.Name field ∧ Place item := by
  obtain ⟨_,args,r,f,slot,record_,visible,selected,transfer,_⟩ := h
  have valid := data.selected r record_.member visible.2.2 selected.member
  exact ⟨src.typed slot,selected.1 ▸ valid,dst.typed transfer⟩

theorem Resident.roles (h : Resident records s source field item table k value) (names : Names s) (data : FieldsNamed records) :
    Place source ∧ Header.Name field ∧ Place item :=
  resident_roles h (names source) (names item) data

theorem Exchange.roles_on (h : Exchange records s source index field item op)
    (names : NamesOn s ["slots.exchange_field",source,index,field,item]) (data : FieldsNamed records) : Place source ∧ Word index ∧ Header.Name field ∧ Place item := by
  obtain ⟨_,_,_,_,hit,pos,_⟩ := h
  obtain ⟨a,b,c⟩ := resident_roles hit (names.get _) (names.get _) data
  exact ⟨a,(names.get _).word pos,b,c⟩

theorem Exchange.roles (h : Exchange records s source index field item op)
    (names : Names s) (data : FieldsNamed records) : Place source ∧ Word index ∧ Header.Name field ∧ Place item :=
  Exchange.roles_on h (names.on _) data

end ViveProofs.CoreSyntax.StorageOp.Sparse
