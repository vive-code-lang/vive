-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.Producer
import Vive.Core.Typing.FieldSubstitution
import Vive.Core.KeyLower.Rechecked

/-! A checked product's physical fields follow the same parent indices
    when the corresponding generic worker is instantiated. -/
namespace Vive.Core.Check.Homes
open Typing Result

abbrev Records (rs : List Record) := ∀ r ∈ rs, FieldsTyped rs r

theorem records (hit : checkDeclarations src locals mode = .ok rs) : Records rs := by
  intro r mem f field_
  rw [← (declaration_lookup hit).field]
  obtain ⟨_,verified⟩ := records_checked hit
  have inside := (declaration_records hit).mem_iff.mp mem
  exact field_type ((record_fields (record_checked verified inside)).2.2 f field_)

abbrev Bindings := List (String × Ty)
def Cell.subst (bs : Bindings) (c : Cell) : Cell := {c with ty := c.ty.subst bs}

theorem Valid.substitution (h : Valid rs o xs) (lib : Records rs)
    (types : ∀ c ∈ xs, SlotType rs ps c.ty) (bs : Bindings) : Valid rs o (xs.map (Cell.subst bs)) := by
  intro i c hit parent home
  rw [List.getElem?_map] at hit
  obtain ⟨child,mem,rfl⟩ := Option.map_eq_some.mp hit
  obtain ⟨before,ok⟩ := h i child mem parent home
  refine ⟨before,?_⟩
  unfold read at ok ⊢
  obtain ⟨base,pos,project⟩ := Option.bind_eq_some.mp ok
  simp only [List.getElem?_map,pos,Option.map_some,Option.bind_some,Cell.subst]
  exact Env.projectField_subst (fun _ _ h => lib _ (findDecl?_member h).1)
    (types base (List.mem_of_getElem? pos)) project bs

def Located (rs : List Record) (d : Proc) := Free d.args ∧ Valid rs d.layoutSite (cells d)

theorem Clean.located (h : Clean d) : Located rs d := ⟨h.1,h.valid⟩

theorem free_normal (xs : List Slot) : Free (xs.map Signature.descriptor) ↔ Free xs := free_map _

private theorem uses (xs : List Slot) : Free (xs.map (Slot.resolveUses rs)) ↔ Free xs := free_map _

private theorem args (o : Admission.Origin) (ok : o.Produces program false excluded graph) (member : proc ∈ graph.procs) :
    Free proc.decl.args ∧ (proc.decl.nativeLeaf.isSome → Free proc.decl.locals) := by
  obtain ⟨bound_,made,eq,_⟩ := ok.bound
  have ctx := bound made (by simp)
  rw [eq] at ctx
  obtain ⟨d,mem,b,resolve,frame_⟩ := ok.frame member
  have source := ctx d mem
  have same := frame_.signature_frame
  have head := Admission.resolveBody_contract resolve
  have a := congrArg Proc.args same
  change proc.decl.args.map Signature.descriptor = b.decl.args.map Signature.descriptor at a
  rw [←free_normal,a,free_normal]
  have c := congrArg Proc.args head
  change b.decl.args = (Admission.declaredContract o.source.records d).args at c
  constructor
  · rw [c]
    simp only [Admission.declaredContract]; split
    · exact source.1
    · exact (uses _).mpr source.1
  intro native
  have src : d.nativeLeaf.isSome := by
    have eq := congrArg Proc.nativeLeaf head
    have n := (congrArg Proc.nativeLeaf same).trans eq
    change proc.decl.nativeLeaf = (Admission.declaredContract o.source.records d).nativeLeaf at n
    rw [n] at native
    unfold Admission.declaredContract at native
    split at native <;> exact native
  have leaf : (d.nativeLeaf.isSome || d.isMethod) = true := by simp [src]
  simp only [Admission.resolveBody,leaf,if_true] at resolve
  repeat' split at resolve
  all_goals
    cases Except.ok.inj resolve
    have eq := congrArg Proc.locals same
    change proc.decl.locals.map Signature.descriptor = d.locals.map Signature.descriptor at eq
    rw [←free_normal,eq,free_normal]
    exact source.2

private theorem emitted {o : Admission.Origin} (ok : o.Produces program mode excluded graph)
    (mem : proc ∈ graph.procs) : proc.decl.floatFamily = false := by
  obtain ⟨d,hit,shape⟩ := ok.contract mem
  obtain ⟨b,done,eq,_⟩ := ok.bound
  obtain ⟨trace⟩ := Admission.scope_trace done
  obtain ⟨src,_,pub⟩ := trace.owned (eq.symm ▸ hit)
  have family : d.floatFamily = false := by
    cases pub with
    | ordinary kind head => rw [head]; exact Bool.eq_false_iff.mpr kind
    | family _ _ made chosen =>
      obtain ⟨_,_,made⟩ := bind_ok made
      obtain ⟨_,_,made⟩ := bind_ok made
      cases made
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp chosen
      rfl
  have same := congrArg Proc.floatFamily shape
  unfold Admission.declaredContract at same
  split at same <;> exact same.trans family

def Ready (rs : List Record) (d : Proc) := Located rs d ∧ d.floatFamily = false

structure Materialized (g : Checked) (q : CheckedProc) : Prop where
  ready : Ready g.records q.decl
  native : q.decl.nativeLeaf.isSome → Free q.decl.locals
  types : ∀ c ∈ cells q.decl, SlotType g.records q.decl.params c.ty

theorem accepted (ok : check p = .ok g) : Records g.records ∧ ∀ q ∈ g.procs, Materialized g q := by
  obtain ⟨o,got⟩ := check_bodies ok
  have rs : o.raw.records = g.records := by rw [got.image,Methods.inherit_records,ByteLiterals.intern_records]
  refine ⟨rs ▸ records got.declarations,?_⟩
  intro q mem
  obtain ⟨clean,native⟩ := args o got mem
  have all := (check_signatures ok q mem {}).2.2.2.2.2.2.2
  have homes : Signature.Homes (env g q.decl {}) := fun slot h => (all slot h).2.2.1
  refine ⟨⟨⟨clean,(valid_iff _).mpr homes⟩,emitted got mem⟩,native,?_⟩
  intro c inside
  obtain ⟨s,slot,rfl⟩ := List.mem_map.mp inside
  obtain ⟨i,at_i⟩ := List.mem_iff_getElem?.mp slot
  exact (all (s,i) (List.mem_zipIdx_iff_getElem?.mpr at_i)).1

theorem Valid.append (h : Valid rs origin xs) (plain : Free ys) : Valid rs origin (xs ++ ys.map cell) := by
  have expansion : Appends rs origin xs (xs ++ ys.map cell) := Appends.plain xs _ (List.forall_mem_map.mpr plain)
  exact expansion.keeps h

theorem Ready.extended (h : Ready rs d) (more : Extended d q) : Ready rs q := by
  obtain ⟨xs,extra,free⟩ := more.locals
  refine ⟨⟨more.args.symm ▸ h.1.1,?_⟩,more.family.trans h.2⟩
  rw [more.origin]
  simp only [cells,Proc.slots,more.args,extra,←List.append_assoc]
  rw [List.map_append]
  exact h.1.2.append free

theorem ready_expand (done : Admission.expandInput true d = .ok r) (h : Ready rs d) : Ready rs r := by
  simp only [Admission.expandInput,Admission.initialFrame,↓reduceIte,h.2,Bool.false_eq_true] at done
  split at done
  · rename_i spec _
    cases done
    have plain := mapped spec d.name d.origin d.location d.isPrivate
    refine ⟨plain.located,?_⟩
    cases x : spec.inPlace <;> simp [MapSpec.elaborate,MapSpec.procedure,Id.run,x]
  exact h.extended (reused (of_mapError done) h.1.1)

abbrev Inventory (rs : List Record) (ds : List Proc) := ∀ d ∈ ds, Ready rs d

private theorem ready_parallel (input : Inventory rs p.procs) (done : parallelProviders p [] = .ok q) :
    Inventory rs q.procs := by
  intro v hit
  obtain ⟨d,mem,shape⟩ := parallel_origin done _ hit
  cases shape with
  | body eq => rw [eq]; exact input d mem
  | forward _ _ args locals =>
    have clear : Clean v := by simp [Clean,args,locals,(input d mem).1.1]
    exact ⟨clear.located,by assumption⟩

theorem ready_bound (done : Admission.bindBodies p true {} none = .ok unit)
    (initial : Inventory p.records p.procs) : Inventory p.records unit.source.procs := by
  obtain ⟨t⟩ := Admission.scope_trace done
  have ok : Inventory p.records t.expanded := by
    intro q hit
    obtain ⟨d,mem,read⟩ := mapM_produced t.expand hit
    exact ready_expand read (initial d mem)
  have bind_ := t.bind
  rw [t.rechecked.1] at bind_
  have before := ready_parallel ok t.providers
  intro d hit
  obtain ⟨src,mem,shape⟩ := t.owned hit
  have bound : Ready p.records src := by
    rw [(ProcedureScope.bind_lexical bind_).ordered] at mem
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp mem
    rw [ProcedureScope.installed_shape bind_ h]
    exact before v h
  cases shape with
  | ordinary _ eq => rw [eq]; exact bound
  | family kind _ _ _ => rw [bound.2] at kind; contradiction

end Vive.Core.Check.Homes

namespace Vive.Core.KeyLower
open Check.Homes Typing

theorem ConcreteImage.recheck_signatures {image : ConcreteImage} (done : image.recheck = .ok p)
    (before : Inventory image.program.records image.program.procs) :
    ∀ q ∈ p.procs, ∀ plan, Signature (env p q.decl plan) := by
  obtain ⟨o,ok⟩ := image.recheck_bodies done
  obtain ⟨b,match_,shape,_⟩ := ok.bound
  have inv := ready_bound match_ before
  have rs := (Admission.bound_records match_).1
  rw [←rs,shape] at inv
  exact fun q mem _ => ok.signature mem (produced ok (fun d h => (inv d h).1.2) mem)

end Vive.Core.KeyLower
