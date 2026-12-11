-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Resolve.Data
import Vive.Core.Check.Nominals
import Vive.Core.Check.OperandTypes.Members
import Vive.Core.Result.Lists

/-! Lexical resolution fixes the complete layout of a record or array,
    and each variant's selected tag and payload. Borrowed inspection
    gives a reference to each member. -/
namespace Vive.Core.Check.OperandScope
open Typing (Env HasOperands)
open Result

variable {p : Program} {d : OperandScope} {g : Env} {i : Nat} {ids : List Nat}

private theorem layout (records : SameLookup p.records g.records) (read : findRecord p n = .ok r) : g.record n = some r := by
  unfold findRecord at read
  rw [records] at read
  cases got : g.record n <;> simp_all [Env.record]

private theorem indexed_list {xs : List α} {read : α → Result Nat} {kind : α → β} {key : Nat → β} {width : Nat}
    (aligned : ∀ x i, read x = .ok i → i < width ∧ key i = kind x) (done : xs.mapM read = .ok ids) :
    xs.map kind = ids.map key ∧ ∀ i ∈ ids, i < width := by
  induction xs generalizing ids with
  | nil => cases Except.ok.inj done; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at done
    obtain ⟨_,one,done⟩ := bind_ok done
    obtain ⟨_,rest,done⟩ := bind_ok done
    cases Except.ok.inj done
    obtain ⟨bound,ty⟩ := aligned _ _ one
    obtain ⟨eq,all⟩ := ih rest
    exact ⟨by simp [eq,ty],List.forall_mem_cons.mpr ⟨bound,all⟩⟩

private theorem map_left {xs : List α} {ys : List β} (width : xs.length ≤ ys.length) (key : α → γ) :
    (xs.zip ys).map (fun p => key p.1) = xs.map key := by
  change (xs.zip ys).map (key ∘ Prod.fst) = _
  rw [←List.map_map,List.map_fst_zip width]

private theorem member_types (keys : List Nat) (ts : List Field) (len : keys.length = ts.length)
    (all : ∀ pair ∈ keys.zip ts, g.ty pair.1 = pair.2.ty) : ts.map Field.ty = keys.map g.ty := by
  induction keys generalizing ts with
  | nil => cases ts <;> first | rfl | contradiction
  | cons i keys ih =>
    cases ts <;> try contradiction
    rename_i x xs
    have same := all (i,x) List.mem_cons_self
    have later := ih xs (Nat.succ.inj len) (fun p h => all p (.tail _ h))
    simp only [List.map_cons,same,later]

theorem Matched.fields (m : Matched d g) (rs : SameLookup p.records g.records) (home : d.decl.layoutSite = g.caller.layoutSite)
    (bound : i < g.slots.size) (resolved : fieldsFor p d i names = .ok ids) :
    Members g (g.fields (g.ty i)) i ids := by
  simp only [fieldsFor,pure_bind] at resolved
  split at resolved
  · rename_i n elem eq
    split at resolved <;> try contradiction
    rename_i size
    obtain ⟨_,members,resolved⟩ := bind_ok resolved
    obtain ⟨_,uniq,resolved⟩ := bind_ok resolved
    cases Except.ok.inj resolved
    obtain ⟨types,indices⟩ := indexed_list (key:=g.ty) (kind:=fun _ => elem) (fun _ _ h => m.typed h) members
    refine ⟨Identifier.distinct_iff.mp uniq,?_,List.forall_mem_cons.mpr ⟨bound,indices⟩⟩
    rw [←m.ty,eq,←types]
    rw [←eq_of_beq size]
    simp only [Env.fields]
    exact congrArg some (List.map_eq_replicate_iff.mpr (by intros; rfl)).symm
  split at resolved <;> try contradiction
  rename_i n args eq
  obtain ⟨r,found,resolved⟩ := bind_ok resolved
  repeat' first | contradiction | split at resolved
  rename_i _ visible ordinary size
  obtain ⟨_,members,resolved⟩ := bind_ok resolved
  obtain ⟨_,uniq,resolved⟩ := bind_ok resolved
  obtain ⟨_,loop,resolved⟩ := bind_ok resolved
  cases Except.ok.inj resolved
  obtain ⟨keys,indices⟩ := indexed_list (key:=fun j => (d.slot j).name) (kind:=id) (fun _ _ h => m.index h) members
  have count := congrArg List.length keys
  have width : ids.length = (r.fieldsAt args).length := by simpa [Record.fieldsAt,eq_of_beq size] using count.symm
  have all : ∀ pair ∈ ids.zip (r.fieldsAt args), g.ty pair.1 = pair.2.ty := by
    apply Result.each (p:=fun pair : Nat × Field => g.ty pair.1 = pair.2.ty) loop
    rintro ⟨i,field⟩ prev reply checked
    obtain ⟨_,has,done⟩ := bind_ok checked
    cases Except.ok.inj done
    exact ⟨⟨_,rfl⟩,m.expected has⟩
  refine ⟨Identifier.distinct_iff.mp uniq,?_,List.forall_mem_cons.mpr ⟨bound,indices⟩⟩
  rw [home] at visible
  rw [←m.ty,eq,←member_types _ _ width all]
  simp [guard,Env.fields,layout rs found,List.isEmpty_iff.mp ordinary,visible]

theorem Matched.product (m : Matched d g) (rs : SameLookup p.records g.records) (home : d.decl.layoutSite = g.caller.layoutSite)
    (resolved : resolveProduct p d opening name names = .ok op) : HasOperands g op := by
  obtain ⟨_,root,resolved⟩ := bind_ok resolved
  obtain ⟨_,fields,resolved⟩ := bind_ok resolved
  cases Except.ok.inj resolved
  have items := m.fields rs home (m.bound root) fields
  cases opening
  · exact items.pack
  exact items.unpack

private def borrowedMode (opening : Bool) (t : Ty) := opening && (t matches .ref _)
private def payloadType (borrowed : Bool) (f : Field × Nat) := if borrowed then Ty.ref f.1.ty else f.1.ty

private theorem payload {t : Ty} {opening : Bool}
    (found : (if borrowedMode opening t then t.referent else t) = .named n args)
    (lookup : g.record n = some r) (tag_ : tag < r.cases.length)
    (visible : r.canOpenFrom (some g.caller.origin) || opening && r.openCases) :
    g.payload t tag opening (borrowedMode opening t) = some ((r.caseFields args tag).map (payloadType (borrowedMode opening t))) := by
  cases t <;> cases opening <;> try contradiction
  all_goals
    cases found
    simp_all [Env.payload,Ty.referent,borrowedMode,payloadType,guard]

theorem Matched.variant (m : Matched d g) (rs : SameLookup p.records g.records) (home : d.decl.layoutSite = g.caller.layoutSite)
    (resolved : resolveVariant p d opening name arm names = .ok op) : HasOperands g op := by
  obtain ⟨root,index,resolved⟩ := bind_ok resolved
  let t := g.ty root
  let borrowed := borrowedMode opening t
  simp only [pure_bind] at resolved
  rw [m.ty,show d.decl.origin = g.caller.origin from congrArg LayoutSite.file home] at resolved
  split at resolved <;> try contradiction
  rename_i n args eq
  obtain ⟨r,found,resolved⟩ := bind_ok resolved
  split at resolved <;> try contradiction
  rename_i visible
  split at resolved <;> try contradiction
  rename_i tag present
  split at resolved <;> try contradiction
  rename_i size
  let ts := r.caseFields args tag
  let expected := payloadType borrowed
  obtain ⟨ids,members,resolved⟩ := bind_ok resolved
  obtain ⟨_,uniq,resolved⟩ := bind_ok resolved
  have tag_ : tag < r.cases.length := by
    obtain ⟨inside,rfl⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp present
    exact inside
  have inputs : (ts.zip names).mapM (fun member => d.typed member.2 (expected member.1)) = .ok ids := members
  obtain ⟨types,indices⟩ := indexed_list (key:=g.ty) (kind:=fun pair : (Field × Nat) × String => expected pair.1) (fun _ _ h => m.typed h) inputs
  rw [map_left (Nat.le_of_eq (eq_of_beq size).symm) expected] at types
  have position : Members g (g.payload t tag opening borrowed) root ids := by
    refine ⟨Identifier.distinct_iff.mp uniq,?_,List.forall_mem_cons.mpr ⟨m.bound index,indices⟩⟩
    exact (payload eq (layout rs found) tag_ visible).trans (congrArg some types)
  cases Except.ok.inj resolved
  cases opening
  · exact position.inject
  exact position.inspect

end Vive.Core.Check.OperandScope
