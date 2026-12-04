-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Stored.Declarations

/-! A worker's declarations specify the possible payloads of its
    product, variant and slot-buffer operands. -/
namespace Vive.Core.Reference.Typed.Loans.Stored
open Typing
open FrameOccupancy.Composition (plain layout)
variable {g : Env} {i : Nat} {t : Ty}

def children (g : Env) : Ty → List Ty
  | .named n args | .slots (.named n args) =>
    match g.record n with
    | some r => (r.fieldsAt args).map Field.ty
    | none => []
  | .array _ t => [t]
  | _ => []

def Fields (names : List String) (g : Env) (t : Ty) := ∀ child ∈ children g t,
  ((readType child ∨ tracks names child) → tracks names t) ∧
  (tracks names t → readType child ∨ plain g.records (layout g.records child) ∨ tracks names child)
instance : Decidable (Fields names g t) := by unfold Fields; infer_instance

def Role (names : List String) (g : Env) (i : Nat) :=
  Fields names g (g.ty i) ∧
  ((readType (g.ty i) ∨ tracks names (g.ty i)) → (g.slot i).placeHome.isNone) ∧
  (tracks names (g.ty i) → Anchored names g i ∧ forgettable (g.slot i) = false ∧
    (match g.ty i with | .named n _ => g.record n | _ => none).any directParent)
instance : Decidable (Role names g i) := by unfold Role; infer_instance

def Schema (names : List String) (g : Env) := ∀ i ∈ List.range g.slots.size, Role names g i
instance : Decidable (Schema names g) := by unfold Schema; infer_instance

def Schemas (names : List String) (p : Checked) := ∀ q ∈ p.procs, Needs names q.decl → Schema names (env p q.decl {})
instance : Decidable (Schemas names p) := by unfold Schemas; infer_instance

theorem Schema.role (all : Schema names g) (i : Nat) : Role names g i := by
  by_cases h : i < g.slots.size
  · exact all i (List.mem_range.mpr h)
  have empty : g.slot i = default := by simp [Env.slot,h,Array.getElem?_eq_none (Nat.le_of_not_gt h)]
  unfold Role
  simp only [Env.ty,empty]
  refine ⟨?_,?_,?_⟩
  · intro _ member; contradiction
  · intro _; rfl
  · intro mark; contradiction

theorem Schema.anchored (all : Schema names g) (mark : tracks names (g.ty i)) : Anchored names g i :=
  ((all.role i).2.2 mark).1

theorem Schema.required (all : Schema names g) (mark : tracks names (g.ty i)) : forgettable (g.slot i) = false :=
  ((all.role i).2.2 mark).2.1

theorem Schema.outside (all : Schema names g) (member : i ∈ ids) (kind : readType (g.ty i) ∨ tracks names (g.ty i)) :
    Check.partition g.slot a ids = false := by
  have none_ := Option.isNone_iff_eq_none.mp ((all.role i).2.1 kind)
  obtain ⟨j,hit⟩ := List.getElem?_of_mem member
  cases h : Check.partition g.slot a ids
  · rfl
  obtain ⟨_,parts⟩ := Bool.and_eq_true_iff.mp h
  have home := List.all_eq_true.mp parts (i,j) (List.mem_zipIdx_iff_getElem?.mpr hit)
  simp [none_] at home

theorem product_children (fields : g.fields t = some ts) (mem : child ∈ ts) : child ∈ children g t := by
  cases t <;> try contradiction
  case named =>
    obtain ⟨_,lookup,rest⟩ := Option.bind_eq_some.mp fields
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp rest
    cases rest
    simpa only [children,lookup] using mem
  case array =>
    cases fields
    obtain rfl := (List.mem_replicate.mp mem).2
    exact .head _

theorem variant_children (fields : g.payload t tag opening false = some ts) (mem : child ∈ ts) : child ∈ children g t := by
  cases t <;> try contradiction
  obtain ⟨r,lookup,rest⟩ := Option.bind_eq_some.mp fields
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp rest
  cases rest
  obtain ⟨⟨f,k⟩,hit,rfl⟩ := List.mem_map.mp mem
  simp only [children,lookup]
  have at_ := List.mem_map_of_mem (f:=Prod.fst) hit
  simp only [Record.caseFields,List.zipIdx_map_fst] at at_
  exact List.mem_map_of_mem (List.mem_of_mem_drop (List.mem_of_mem_take at_))

def Members (g : Env) (owner : Nat) (ids : List Nat) := ∀ i ∈ ids, g.ty i ∈ children g (g.ty owner)

theorem Build.members (site : Build op owner ids) (shape : Shape g op) : Members g owner ids := by
  intro i mem
  cases site
  · exact product_children shape.2 (List.mem_map_of_mem mem)
  exact variant_children shape.2 (List.mem_map_of_mem mem)

theorem Opens.members (site : Opens op owner ids) (shape : Shape g op) : Members g owner ids := by
  intro i mem
  cases site
  · exact product_children shape.2 (List.mem_map_of_mem mem)
  exact variant_children shape.2 (List.mem_map_of_mem mem)

theorem Schema.wrapper (all : Schema names g) (members : Members g owner ids) (mem : i ∈ ids)
    (kind : readType (g.ty i) ∨ tracks names (g.ty i)) : tracks names (g.ty owner) :=
  ((all.role owner).1 _ (members i mem)).1 kind

theorem Schema.same (all : Schema names g) (outer : tracks names (g.ty a)) (inner : tracks names (g.ty i))
    (product : Product g f a ids packing) (mem : i ∈ ids) : g.roots i = g.roots a := by
  obtain ⟨_,j,o,_⟩ := Stored.anchored (all.anchored outer)
  obtain ⟨_,k,c,_⟩ := Stored.anchored (all.anchored inner)
  have simple := ((all.role a).2.2 outer).2.2
  obtain ⟨idx,at_⟩ := List.getElem?_of_mem mem
  have duty := (product _ (Option.mem_toList.mpr o)).2.2 (i,idx) (List.mem_zipIdx_iff_getElem?.mpr at_)
  simp only [owned inner,Bool.false_eq_true,if_false,c,Option.isSome_some] at duty
  obtain ⟨own,root,r,found,parent,role,equal⟩ := (duty True.intro).1
  have ok : directParent r := (congrArg (Option.any directParent) found).symm.trans simple
  rw [if_pos ok] at equal
  simp only [c,Option.bind_some] at root
  cases Option.some.inj root
  cases Option.some.inj role
  rw [c,o,equal]

end Vive.Core.Reference.Typed.Loans.Stored
