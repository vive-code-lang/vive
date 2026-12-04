-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Stored.Schema
import Vive.Core.Typing.Positions.Carrier
import Vive.Core.Typing.Positions.Effects

/-! Declarations and the ordinary typing judgment provide the
    transfer rules of a nominal family at reached instructions. -/
namespace Vive.Core.Reference.Typed.Loans.Stored
open Typing
variable {g : Env} {i : Nat} {f : Frame} {op : Op} {names : List String}

theorem Schema.reader (all : Schema names g) (shape : Shape g op) : Direct g op ∨ reads names g op := by
  by_cases no : Direct g op
  · exact .inl no
  have some_ : ∃ i ∈ payloads g op, readType (g.ty i) := by
    apply Classical.byContradiction
    intro none_
    apply no
    intro i mem
    cases read : readType (g.ty i)
    · rfl
    exact (none_ ⟨i,mem,read⟩).elim
  obtain ⟨i,mem,read⟩ := some_
  apply Or.inr
  cases op <;> try contradiction
  · rename_i a ids
    simp only [payloads] at mem
    split at mem <;> try contradiction
    rename_i part
    have bad := all.outside (a:=a) mem (.inl read)
    exact Bool.noConfusion (part.symm.trans bad)
  · rename_i a ids
    have mark := all.wrapper (Opens.record.members shape) mem (.inl read)
    exact Bool.and_eq_true_iff.mpr ⟨by simpa [partitioned] using all.outside (a:=a) (ids:=ids) mem (.inl read),all.anchored mark⟩
  · rename_i a tag ids b
    cases b <;> try contradiction
    exact all.anchored (all.wrapper (Opens.variant.members shape) mem (.inl read))

theorem Schema.packable (all : Schema names g) (mark : tracks names (g.ty i))
    (types : Members g i ids) (prod : Product g f i ids true) : Packable names g i ids := by
  intro j mem
  rcases ((all.role i).1 _ (types j mem)).2 mark with read | plain | child
  · exact .inl read
  · exact .inr (.inl plain)
  exact .inr (.inr ⟨child,all.same mark child prod mem⟩)

theorem Schema.extractable (all : Schema names g) (mark : tracks names (g.ty i)) (site : Opens op owner ids)
    (types : Members g owner ids) (prod : Product g f owner ids false) (mem : i ∈ ids) :
    Extractable names g op owner i := by
  have outer := all.wrapper types mem (.inr mark)
  have sep : partitioned g op = false := by cases site <;> first | rfl | exact all.outside mem (.inr mark)
  exact ⟨outer,(all.same outer mark prod mem).symm,sep,all.required mark⟩

private theorem Schema.writes (all : Schema names g) (rule : Rule g f op) (active : ActiveOrigins g f)
    (copies : NoScopedCopies g op) (port : (.write,i) ∈ (operands op).1)
    (mark : tracks names (g.ty i)) : Edit names g op i := by
  obtain ⟨_,j,root,_⟩ := Stored.anchored (all.anchored mark)
  have shape := rule.types.1
  have duty := rule.reads.2.2.2
  cases position_write rule.sig rule.fields copies shape (owned mark) root port with
  | claim =>
    have dest := shape.1
    split at dest <;> try contradiction
    rename_i eq
    rw [eq] at mark
    contradiction
  | pack => exact .inr ⟨rfl,all.packable mark (Build.record.members shape) duty.1⟩
  | inject => exact .inr ⟨rfl,all.packable mark (Build.variant.members shape) duty.1⟩
  | move =>
    rename_i src
    have other : tracks names (g.ty src) := shape.2.1 ▸ mark
    obtain ⟨_,k,source,_⟩ := Stored.anchored (all.anchored other)
    have live := duty _ (Option.mem_toList.mpr root)
    have equal := active _ _ (owned other) source ⟨_,live,rfl⟩
    cases SlotState.loan.inj (Option.some.inj (equal.symm.trans live))
    exact .inr ⟨rfl,source.trans root.symm⟩
  | unpack field => exact .inr ⟨field,all.extractable mark .record (Opens.record.members shape) duty field⟩
  | branch field => exact .inr ⟨field,all.extractable mark .variant (Opens.variant.members shape) duty field⟩

private theorem Schema.storable (all : Schema names g) (shape : Shape g (.exchangeField a ix field i))
    (mark : tracks names (g.ty i)) : False := by
  obtain ⟨_,ty,hit⟩ := shape
  split at ty <;> try contradiction
  rename_i n args eq
  rw [eq] at hit
  change (g.fields (.named n args)).bind (·[field]?) = some (g.ty i) at hit
  obtain ⟨_,fields,value⟩ := Option.bind_eq_some.mp hit
  have child := product_children fields (List.mem_of_getElem? value)
  have spec := (all.role a).1
  rw [eq] at spec
  have bad := (spec _ child).1 (.inr mark)
  contradiction

private theorem Schema.takes (all : Schema names g) (rule : Rule g f op) (ran : runOp policy s m op = .ok out)
    (port : (.take,i) ∈ (operands op).1 ∨ (.update,i) ∈ (operands op).1 ∧ mutates op .update)
    (mark : tracks names (g.ty i)) : Edit names g op i := by
  obtain ⟨_,_,root,_⟩ := Stored.anchored (all.anchored mark)
  have dep := rule.sig.scoped (roots_bound root) (by simp [root]) (owned mark)
  have ty : depends g.records (g.ty i) := by
    cases e : g.ty i <;> rw [e] at mark dep <;> try contradiction
    exact dep
  obtain cap | move := consuming rule.sig ty rule.types ran port
  · unfold Captures at cap
    split at cap <;> first | contradiction | exact cap | exact .inl cap
  unfold Transfers at move
  split at move <;> first | contradiction | exact .inl move | subst i; exact (all.storable rule.types.1 mark).elim

private theorem Schema.kept (all : Schema names g) (rule : Rule g f op)
    (clear : (.clear,i) ∈ (operands op).1) (mark : tracks names (g.ty i)) : False := by
  rcases (rule.reads.2.1 _ clear).1 with end_ | ⟨forgot,_⟩
  · cases op <;> try contradiction
    operand_facts at clear
    have bad := (rule.types.1 i (by simpa using clear)).2
    rw [owned mark] at bad
    contradiction
  rw [all.required mark] at forgot
  contradiction

theorem Schema.step (all : Schema names g) (rule : Rule g f op) (active : ActiveOrigins g f)
    (copies : NoScopedCopies g op) (ran : runOp policy s m op = .ok out) : Step names g op := by
  refine ⟨all.reader rule.types.1,?_⟩
  rintro ⟨r,i⟩ port change mark
  cases r <;> try contradiction
  case write => exact all.writes rule active copies port mark
  case take => exact all.takes rule ran (.inl port) mark
  case update => exact all.takes rule ran (.inr ⟨port,change⟩) mark
  case clear => exact (all.kept rule port mark).elim

theorem Schemas.valid (all : Schemas names p) (typed : WellTyped p root notes) : Valid names p root notes := by
  intro q needed pc op y z reach site policy s m out ran
  have meta : Schema names (env p q.decl notes.plan) := all _ (Typing.reachable_typed typed reach).1 needed
  exact meta.step (Rule.ofSite typed reach site) (typed.activeOrigins reach).retire (typed.noScopedCopies reach site) ran

end Vive.Core.Reference.Typed.Loans.Stored
