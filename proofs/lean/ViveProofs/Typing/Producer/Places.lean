-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Positions.Destruction
import ViveProofs.Typing.Producer.Allocated
import ViveProofs.Typing.Producer.ReadTable

/-! The issuer checks permissions before assigning SSA value names.
    In a scope with projected homes or exclusive views, selection
    preserves the original set of inspected operand roles. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open Check.Flow (Inspection)

private theorem addresses (d : Proc) :
    Slot.addresses (Admission.layout d).toArray = Slot.addresses d.slots.toArray := by
  simp [Slot.addresses,Id.run,Admission.layout,List.zipIdx_map,List.foldl_map]

private theorem places (d : Proc) :
    (Admission.layout d).toArray.any (·.placeHome.isSome) = d.slots.toArray.any (·.placeHome.isSome) := by
  simp [Admission.layout,Function.comp_def]

private theorem raw_indexed (cfg : Check.Flow.Configured c) (legal : Check.MergeableFrame c.slots f)
    (mem : v ∈ f.toList) (parent : i ∈ v.parents) : c.loanStates := by
  have held : SlotState.hasLoan f i := Array.any_eq_true'.mpr ⟨v,by simpa using mem,(Check.PlaceLoans.retained v).mpr parent⟩
  rw [←legal_holders cfg legal] at held
  cases enabled : c.loanStates
  · simp [Check.Flow.held,enabled] at held
  rfl

private theorem checked_places (made : Issued q c t) (links : Links p q c) (legal : Check.MergeableFrame c.slots f)
    (checked : Inspection c pc f op) : SeparatePlaces (env p q.decl plan) f op := by
  let g := env p q.decl plan
  have cfg := made.recorded.trace.configured
  have layout : c.places = Check.Places.ofSlots c.scope.decl.slots.toArray := by obtain ⟨_,_,_,_,_,rfl⟩ := cfg; rfl
  cases at_ : c.places
  · right; left
    change (!q.decl.slots.toArray.any (·.placeHome.isSome)) = true
    rw [←places q.decl,made.layout,places,←Check.Flow.places_present,←layout,at_]
    rfl
  rename_i ps
  rcases checked.places ps at_ with part | slots
  · left
    unfold Check.inPlace at part
    split at part <;> try contradiction
    all_goals exact ((made.products (plan:=plan) links.records).places _ _).symm.trans part
  right; right
  have overlap (i j) : ps.overlaps i j = placeOverlap (Slot.addresses g.slots) i j := by
    change _ = Check.overlaps (Slot.addresses q.decl.slots.toArray) i j
    rw [Check.Places.overlaps_eq (layout.symm.trans at_),←addresses q.decl,made.layout,addresses]
  change PlaceAccess (Slot.addresses g.slots) op _
  intro a m write
  obtain ⟨peers,loans⟩ := slots a m write
  refine ⟨fun b other => (overlap _ _).symm.trans (peers b other),fun v mem i parent => ?_⟩
  exact (overlap _ _).symm.trans (loans (raw_indexed cfg legal mem parent) v mem i parent)

private theorem explicit (op : Op) (k : Nat) (used : SSA.explicitRead op k) : (.read,k) ∈ (operands op).1 := by
  revert used
  apply Operation.foldOperands_rel op
    (fun (seen : Bool) (xs : List (IR.Role × Nat) × List Nat) => seen → (.read,k) ∈ xs.1)
  · simp
  · intro role i used xs ih hit
    rcases Bool.or_eq_true_iff.mp hit with prior | part
    · exact .tail _ (ih prior)
    obtain ⟨r,same⟩ := Bool.and_eq_true_iff.mp part
    cases eq_of_beq same
    cases role <;> first | exact List.mem_cons_self | contradiction
  intro x used xs ih
  cases x <;> exact ih

theorem Issued.roles {pc : Nat} (made : Issued q c t) (active : SSA.scopedReads q.decl.slots.toArray)
    (original : c.code[pc]? = some (.step raw y n)) (emitted : q.code[pc]? = some (.step op y n)) :
    (operands op).1 ⊆ (operands raw).1 := by
  have indexed : q.graph.Assignments q.decl.slots.toArray c.code := by rw [made.built]; exact SSA.build_assignments _ _ _ _
  obtain ⟨r,_,trusted,location⟩ := indexed pc
  rw [original] at trusted location
  have eq : op = r.operation raw := (IR.Instruction.step.inj (Option.some.inj (emitted.symm.trans location))).1
  rw [eq,Allocated.slots]
  intro a mem
  obtain ⟨⟨role,i⟩,src,rfl⟩ := List.mem_map.mp mem
  cases role <;> try exact src
  rcases trusted active i with same | named
  · simpa [ReadMap.operand,same] using src
  exact explicit raw _ named

private theorem unguarded (off : SSA.scopedReads g.slots = false) : Separates g f op := by
  have clear := Array.any_eq_false.mp off
  have limits (i) (hi : i < g.slots.size) :
      g.slots[i].placeHome.isSome = false ∧ g.slots[i].ty.isExclusiveView = false := by
    simpa using clear i hi
  constructor
  · right
    rintro ⟨_,i⟩ _ e
    unfold Env.ty Env.slot at e
    by_cases hi : i < g.slots.size
    · rw [getElem?_pos g.slots i hi,Option.getD_some,(limits i hi).2] at e
      contradiction
    rw [getElem?_neg g.slots i hi] at e
    contradiction
  right; left
  have flat : g.slots.any (·.placeHome.isSome) = false := Array.any_eq_false.mpr fun i h => by simp [(limits i h).1]
  simp [flat]

private theorem partitioned_map (r : ReadMap) (op : Op) : partitioned g (r.operation op) = partitioned g op := by
  cases op <;> try rfl
  case destination v | object v | host v | protocol v | bank v => cases v <;> rfl
  all_goals simp [ReadMap.operation,Operation.mapOperands,Operation.traverse,Id.run,List.mapM_id,ReadMap.operand,partitioned]
  all_goals
    rename_i dst fields
    change Check.partition g.slot dst (List.map id fields) = _
    rw [List.map_id]

theorem Issued.separates {pc : Nat} {r : ReadMap} (made : Issued q c t) (links : Links p q c)
    (raw : c.code[pc]? = some (.step op y n)) (target : q.code[pc]? = some (.step (r.operation op) y n))
    (legal : Check.MergeableFrame (env p q.decl plan).slots f) (passed : Inspection c pc f op) :
    Separates (env p q.decl plan) f (r.operation op) := by
  cases flag : SSA.scopedReads (env p q.decl plan).slots
  · exact unguarded flag
  have sub := made.roles flag raw target
  constructor
  · rcases made.exclusiveReads legal.1 passed with ret | ok
    · exact .inl ((Allocated.restore _ _).trans ret)
    exact .inr (fun h mem exclusive a src => ok h mem exclusive a (sub src))
  rcases checked_places (plan:=plan) made links (made.form_iff.mp legal) passed with part | none_ | sites
  · exact .inl ((partitioned_map _ _).trans part)
  · exact .inr (.inl none_)
  right; right
  dsimp only [PlaceAccess]
  intro a src writing
  obtain ⟨peers,loans⟩ := sites a (sub src) writing
  exact ⟨fun b other => peers b (sub other),loans⟩

end ViveProofs.Typing.Producer
