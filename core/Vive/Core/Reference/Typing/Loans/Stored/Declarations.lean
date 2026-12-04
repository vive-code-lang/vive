-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Stored.Coverage

/-! Storable type arguments cannot introduce a reference or slice.
    The worker's own slot declarations therefore identify every
    nominal type from which it can open a stored descriptor. -/
namespace Vive.Core.Reference.Typed.Loans.Stored
open Typing
variable {g : Env} {t : Ty} {r : Record}

def readerNames (rs : List Record) := (rs.filter fun r => r.fields.any (fun f => readType f.ty)).map Record.name

private theorem declared_type {params : List String} {args : List Ty} (value : readType (t.subst (params.zip args)))
    (actual : ∀ a ∈ args, Formed lookup ps false a) : readType t := by
  cases t <;> first | rfl | rw [Ty.subst.eq_def] at value <;> try contradiction
  rename_i n
  change readType (((params.zip args).lookup n).getD (.var n)) at value
  cases hit : (params.zip args).lookup n <;> rw [hit] at value
  · contradiction
  rename_i v
  obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  have mem : (n,v) ∈ params.zip args := by simp [eq]
  have bad := (actual _ (List.of_mem_zip mem).2).noLoan
  exact Bool.noConfusion (bad.symm.trans (read_loan value))

private theorem selected {form : Bool} (known : Formed g.record ps form (.named n args))
    (found : g.record n = some r) (field : child ∈ (r.fieldsAt args).map Field.ty)
    (read : readType child) : tracks (readerNames g.records) (.named n args) := by
  cases known with
  | named _ _ _ _ _ actual =>
    obtain ⟨_,member,rfl⟩ := List.mem_map.mp field
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp member
    have yes : r.fields.any (fun f => readType f.ty) := List.any_eq_true.mpr ⟨f,mem,declared_type read actual⟩
    have hit : g.records.find? (·.name == n) = some r := by simpa [findDecl?] using found
    have picked := List.find?_some hit
    apply List.contains_iff_mem.mpr
    exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hit,yes⟩,eq_of_beq picked⟩

theorem product_reader (slot : SlotType g.records ps t) (fields : g.fields t = some ts)
    (member : child ∈ ts) (read : readType child) : tracks (readerNames g.records) t := by
  cases t <;> try contradiction
  case named =>
    obtain ⟨r,lookup,rest⟩ := Option.bind_eq_some.mp fields
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp rest
    cases rest
    exact selected slot lookup member read
  case array =>
    cases fields
    obtain rfl := (List.mem_replicate.mp member).2
    cases slot with | array elem => exact Bool.noConfusion (elem.noLoan.symm.trans (read_loan read))

theorem variant_reader (slot : SlotType g.records ps t) (fields : g.payload t tag opening false = some ts)
    (member : child ∈ ts) (read : readType child) : tracks (readerNames g.records) t := by
  cases t <;> try contradiction
  obtain ⟨r,lookup,rest⟩ := Option.bind_eq_some.mp fields
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp rest
  cases rest
  apply selected slot lookup ?_ read
  obtain ⟨⟨f,k⟩,hit,rfl⟩ := List.mem_map.mp member
  have mem := List.mem_map_of_mem (f:=Prod.fst) hit
  simp only [Record.caseFields,List.zipIdx_map_fst] at mem
  exact List.mem_map_of_mem (List.mem_of_mem_drop (List.mem_of_mem_take mem))

theorem direct_of_unused (sig : Signature (env p d plan)) (types : HasOperands (env p d plan) op)
    (none_ : ¬Uses (readerNames p.records) d) : Direct (env p d plan) op := by
  let g := env p d plan
  intro i field
  cases kind : readType (g.ty i)
  · rfl
  exfalso
  apply none_
  have bound := types.2.1
  have shape := types.1
  cases op <;> try contradiction
  case' caseOf a tag ids b => cases b <;> try contradiction
  case' pack =>
    simp only [payloads] at field
    split at field <;> try contradiction
  all_goals
    operand_facts at bound
    first
    | exact uses (product_reader (sig.declared bound.2).1 shape.2 (List.mem_map_of_mem field) kind)
    | exact uses (variant_reader (sig.declared bound.2).1 shape.2 (List.mem_map_of_mem field) kind)

/-- This condition consults only record and slot declarations. -/
def DirectFrames (p : Checked) := ∀ q ∈ p.procs, NamedResult q.decl → ¬Uses (readerNames p.records) q.decl
instance : Decidable (DirectFrames p) := by unfold DirectFrames; infer_instance

theorem DirectFrames.valid (only : DirectFrames p) (typed : WellTyped p root notes) : Valid [] p root notes := by
  intro q needed pc op y n reach site _ _ _ _ _
  have member := (Typing.reachable_typed typed reach).1
  have sig := (typed.atProc _ member).1.1
  exact Step.empty (direct_of_unused sig (local_operands typed reach site).1 (only q member needed.empty))

theorem DirectFrames.empty (none_ : readerNames p.records = []) : DirectFrames p := by
  intro q _ _ ⟨_,_,taken⟩
  rw [none_,tracks_empty] at taken
  contradiction

end Vive.Core.Reference.Typed.Loans.Stored
