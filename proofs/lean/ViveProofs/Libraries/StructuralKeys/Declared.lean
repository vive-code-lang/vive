-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Projection
import Vive.Core.Typing.Duties
import ViveProofs.Libraries.IndexedSort.Keys.Declared
import ViveProofs.Libraries.StructuralKeys.Model

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

open FrameOccupancy.Composition

inductive Use where
  | structural
  | ordering
  deriving DecidableEq, Repr

def Use.duty : Use → Requirements.Property
  | .structural => .key
  | .ordering => .order

def types (members : List Keys.Member) : List Ty := members.map fun m => m.1.ty

def Enabled (rs : List Record) (u : Use) (name : String) (args : List Ty) (r : Record) :=
  layout rs (.named name args) = .product ((r.fieldsAt args).map (·.ty)) ∧
  u.duty.children rs (.named name args) = some (types (Keys.positions r args))

instance : Decidable (Enabled rs u n ts r) := by unfold Enabled; infer_instance

mutual
  /-- A finite key assembled from the concrete type and nominal declaration
      table. Its children are the ones justified by the Core duty rule. -/
  inductive Declared (rs : List Record) (u : Use) : Ty → Plan → Prop
    | word : Declared rs u .word (.atom .word)
    | octet : Declared rs u .octet (.atom .octet)
    | integer : Declared rs u (.integer d) (.atom (.integer d.storage.rep))
    | owner : Declared rs u .owner .owner
    | record (found : rs.find? (·.name == name) = some r) (grant : Enabled rs u name args r)
        (parts : Fields rs u (Keys.positions r args) k) : Declared rs u (.named name args) k

  inductive Fields (rs : List Record) (u : Use) : List Keys.Member → Plan → Prop
    | nil : Fields rs u [] .empty
    | cons (first : Declared rs u field.ty k) (rest : Fields rs u xs tail) :
        Fields rs u ((field,idx)::xs) (.field idx k tail)
end

mutual
  /-- A type fixes a unique traversal, even when both the structural
      and the order-only authority admit it. -/
  theorem Declared.unique (a : Declared rs u t k) (b : Declared rs v t h) : k = h := by
    cases a <;> cases b <;> try rfl
    rename_i left _ af _ right _ bf
    cases Option.some.inj (left.symm.trans right)
    exact Fields.unique af bf
  termination_by sizeOf k*2+1

  theorem Fields.unique (a : Fields rs u ts k) (b : Fields rs v ts h) : k = h := by
    cases a <;> cases b
    · rfl
    · rename_i first rest _ _ head tail
      rw [Declared.unique first head,Fields.unique rest tail]
  termination_by sizeOf k*2
  decreasing_by all_goals subst k; simp; omega
end

abbrev Reader (rs : List Record) (use : Use) (ty : Ty) := Option {k // Declared rs use ty k}

private def members (read : (ty : Ty) → Reader rs u ty) (items : List Keys.Member) :
    Option {k // Fields rs u items k} :=
  match items with
  | [] => some ⟨.empty,.nil⟩
  | (f,i)::fs => do
    let key ← read f.ty
    let rest ← members read fs
    return ⟨.field i key.val rest.val,.cons key.property rest.property⟩

def infer (rs : List Record) (u : Use) (fuel : Nat) (ty : Ty) : Reader rs u ty :=
  match ty with
  | .word => some ⟨.atom .word,.word⟩
  | .octet => some ⟨.atom .octet,.octet⟩
  | .integer d => some ⟨.atom (.integer d.storage.rep),.integer⟩
  | .owner => some ⟨.owner,.owner⟩
  | .named name args =>
    match fuel with
    | 0 => none
    | n+1 =>
      match hit : rs.find? (·.name == name) with
      | none => none
      | some r =>
        if grant : Enabled rs u name args r then do
          let key ← members (infer rs u n) (Keys.positions r args)
          return ⟨key.val,.record hit grant key.property⟩
        else none
  | _ => none

/-- Bounds on precisely the owner lengths inspected by the operation. -/
def Plan.Sized : Plan → Value → Prop
  | .owner,v => (cells v).length < UInt64.size
  | .field i part tail,v => part.Sized (Keys.Field v i) ∧ tail.Sized v
  | _,_ => True

private theorem selected (m : Keys.Member) (h : m ∈ Keys.positions r args) :
    (r.fieldsAt args)[m.2]? = some m.1 := by
  apply List.mem_zipIdx_iff_getElem?.mp
  unfold Keys.positions at h
  split at h
  · exact (List.mem_filter.mp h).1
  · exact h

variable [Resources]

private theorem part (product : Shaped rs (.product (fs.map (·.ty))) v)
    (here : (fs : List Vive.Core.Field)[i]? = some field) :
    Keys.Present v i ∧ Shaped rs (layout rs field.ty) (Keys.Field v i) := by
  have h : (fs.map (·.ty))[i]? = some field.ty := by simp [here]
  cases product with
  | @product ts vs size parts =>
    have bound := size ▸ (List.getElem?_eq_some_iff.mp h).1
    have hit : vs[i]? = some (Keys.Field (.record vs) i) := by simp [Keys.Field,bound]
    exact ⟨⟨vs,rfl,hit⟩,Shaped.field (.product size parts) h hit⟩

mutual
  /-- The ordinary Reference shape of an operand supplies the entire
      declared traversal when its selected lengths fit in words. -/
  theorem Declared.ready (d : Declared rs u t k) (typed : Shaped rs (layout rs t) v)
      (fits : k.Sized v) : k.Ready v := by
    cases d with
    | word => cases typed; exact ⟨_,rfl⟩
    | octet => cases typed; exact ⟨_,rfl⟩
    | integer =>
      simp only [layout,Layout.integer] at typed
      split at typed <;> cases typed <;> constructor
    | owner =>
      cases typed
      exact ⟨_,_,rfl,by simpa [Plan.Sized,cells] using fits⟩
    | record _ grant parts =>
      rw [grant.1] at typed
      exact Fields.ready parts typed selected fits
  termination_by sizeOf k*2+1

  theorem Fields.ready (d : Fields rs u items k) (typed : Shaped rs (.product ((fs : List Vive.Core.Field).map (·.ty))) v)
      (pick : ∀ m ∈ items, fs[m.2]? = some m.1) (fits : k.Sized v) : k.Ready v := by
    cases d with
    | nil => exact True.intro
    | cons first rest =>
      obtain ⟨present,child⟩ := part typed (pick _ (.head _))
      exact ⟨present,Declared.ready first child fits.1,Fields.ready rest typed (fun m hit => pick m (.tail _ hit)) fits.2⟩
  termination_by sizeOf k*2
  decreasing_by all_goals subst k; simp; omega
end

end ViveProofs.Libraries.StructuralKeys
