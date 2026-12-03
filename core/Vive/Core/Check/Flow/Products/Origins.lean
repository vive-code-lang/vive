-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.RecordLookup
import Vive.Core.Check.Flow.Lending
import Vive.Core.Check.Nominals
import Vive.Core.Requirements.Closure
import Vive.Core.Result.Lists

/-! The product producer and declarative frame agree on names, record
    selection and the origin of every loan-bearing member. -/
namespace Vive.Core.Check.Flow.Product
open Typing (Env Roots)
open Result

variable {c : TransferScope} {g : Env} {s : Live} {src : Roots} {i : Nat}

structure Matched (c : TransferScope) (g : Env) : Prop extends Parents c g, Products c g where
  origins : ∀ i, (c.slot i).origins = (g.slot i).origins
  live : ∀ i, (c.slot i).live = (g.slot i).live
  indexed : g.slots = g.caller.slots.toArray
  width : g.slots.size = c.decl.slots.length

theorem Matched.records (h : Matched c g) : SameLookup c.program.records g.records := funext h.record

theorem Matched.typeAt (h : Matched c g) (i : Nat) : (slotAt c.decl i).ty = g.ty i := by rw [←h.slots,h.ty]

theorem Matched.has (h : Matched c g) (present : (g.roots i).isSome) : (slotAt c.decl i).origins.isSome := by
  rw [← h.slots]
  cases eq : (c.slot i).origins <;> try rfl
  rw [h.none_ i eq] at present
  contradiction

theorem exact_name {x : Slot} (eq : x.exactRoot? = some n) : x.origins = some (.exact n ()) := by
  obtain ⟨v,root,found⟩ := Option.bind_eq_some.mp eq
  cases v <;> cases found
  exact root

theorem Matched.exact (h : Matched c g) (named : (slotAt c.decl i).exactRoot? = some key)
    (found : slotIndex c.decl key = .ok j) : g.roots i = some (.exact j none) := by
  rw [← h.slots] at named
  apply h.named i _ _ (exact_name named)
  simp [declaredLoan,LoanOrigin.mapM,found,pure,bind,Except.bind,Except.pure]

theorem state (known : s[i]! = .loan src) : s[i]? = some (.loan src) := by
  cases eq : s[i]? <;> simp only [getElem!_def,eq] at known
  · contradiction
  · rw [known]

private theorem projection (h : Matched c g) (r : Record) :
    r.rootProjection? c.program.records = r.rootProjection? g.records := by
  unfold Record.rootProjection?
  cases r.anchorField <;> cases r.anchor <;> try rfl
  rename_i field root
  cases root <;> try rfl
  rename_i n args
  change (findDecl? c.program.records Record.name n).bind _ = (findDecl? g.records Record.name n).bind _
  rw [h.records]

theorem Matched.payloads (h : Matched c g) (ok : checkPayloads c s root fields kind = .ok ())
    (member : i ∈ fields) (loan : (g.ty i).isLoan) :
    CoveredBy (fun j => (g.ty j).isLoan) s [root] i := by
  unfold checkPayloads at ok
  obtain ⟨_,loop,_⟩ := bind_ok ok
  have checked := each (p := fun k => (g.ty k).isLoan → CoveredBy (fun j => (g.ty j).isLoan) s [root] k) loop ?_ i member
  · exact checked loan
  intro k old value check
  simp only [h.ty] at check
  split at check <;> try contradiction
  rename_i notBad
  cases check
  refine ⟨⟨_,rfl⟩,fun borrow => CoveredBy.accepts_sound ?_⟩
  simpa [borrow] using notBad

theorem Matched.nested (h : Matched c g) (layout : g.fields (g.ty dst) = some ts)
    (built : nestedPositions c.program c.decl s dst root fields = .ok bindings)
    (member : (i,ix) ∈ fields.zipIdx) (loan : (g.ty i).isLoan = false) (named : (g.roots i).isSome) :
    ∃ child, (i,child) ∈ bindings ∧ g.roots i = some (.exact child none) ∧
      Typing.Position g s dst ix i (.exact root none) := by
  have needed : i ∈ fields.filter (fun j => (slotAt c.decl j).origins.isSome && !(slotAt c.decl j).ty.isLoan) :=
    List.mem_filter.mpr ⟨List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member),by simp [h.has named,h.typeAt,loan]⟩
  unfold nestedPositions at built
  dsimp only at built
  split at built
  · rename_i empty
    simp only [List.isEmpty_iff] at empty
    rw [empty] at needed
    contradiction
  split at built <;> try contradiction
  rename_i n args ty
  simp only [pure_bind] at built
  obtain ⟨r,read,map⟩ := bind_ok built
  obtain ⟨pair,hit,out⟩ := Requirements.mapM_member map needed
  try dsimp only at out
  split at out <;> try contradiction
  rename_i name declared
  obtain ⟨child,lookup,validated⟩ := bind_ok out
  have own := h.exact declared lookup
  have shape : g.ty dst = .named n args := by rw [←h.typeAt,ty]
  have same := h.toProducts.lookup read
  have ordinary : r.cases.isEmpty := by
    simp [Env.fields,shape,same,Option.bind_eq_some,guard] at layout
    simp [layout.1.1]
  have position : (if r.anchorField.isNone then child = root
    else Typing.Found (r.rootProjection? g.records) fun j => s[child]? = some (.borrowed root j.1)) →
      Typing.Position g s dst ix i (.exact root none) := by
    intro valid
    refine ⟨child,by rw [own]; rfl,r,by rw [shape]; exact same,root,rfl,?_⟩
    simpa [Typing.directParent,ordinary] using valid
  split at validated
  · rename_i plain
    obtain ⟨_,approved,done⟩ := bind_ok validated
    cases done
    have same := ScopedRecords.checkSource_ok.mp approved
    exact ⟨child,hit,own,position (by rw [if_pos plain]; cases same; rfl)⟩
  rename_i projected
  split at validated <;> try contradiction
  rename_i field decl place
  obtain ⟨_,approved,done⟩ := bind_ok validated
  cases done
  refine ⟨child,hit,own,position ?_⟩
  rw [if_neg projected,←projection h]
  exact ⟨_,place,state (ScopedRecords.checkField_ok.mp approved)⟩

private theorem pair_member {α : Type} {a : α} {xs : List (Nat × α)} (read : xs.lookup i = some a) : (i,a) ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons hd tl ih =>
    obtain ⟨j,b⟩ := hd
    by_cases same : i = j
    · subst j
      have eq : b = a := by simpa using read
      simp [eq]
    have no : (i == j) = false := by simp [same]
    exact .tail _ (ih (by simpa [List.lookup,no] using read))

theorem Matched.roles (h : Matched c g) (built : pairedMembers c.program c.decl dst left right fields = .ok bindings) :
    ∃ n args r, g.ty dst = .named n args ∧ g.record n = some r ∧ (r.productBindings left right).isSome ∧
      ∀ ix parent, r.fieldOrigin? ix (.product left right : Roots) = some parent →
        ∃ i, fields[ix]? = some i ∧ (i,parent) ∈ bindings ∧ g.roots i = some (.exact parent none) := by
  unfold pairedMembers at built
  split at built <;> try contradiction
  rename_i n args ty
  obtain ⟨r,read,built⟩ := bind_ok built
  split at built <;> try contradiction
  rename_i roles selects
  refine ⟨n,args,r,by rw [←h.typeAt,ty],h.toProducts.lookup read,by simp [selects],?_⟩
  intro ix parent hit
  simp only [Record.fieldOrigin?,selects,Option.bind_some] at hit
  obtain ⟨pair,member,out⟩ := Requirements.mapM_member built (pair_member hit)
  dsimp only at out
  split at out <;> try contradiction
  rename_i i name picked
  obtain ⟨loc,idx,out⟩ := bind_ok out
  split at out <;> try contradiction
  rename_i eq
  have same := beq_iff_eq.mp eq
  cases out
  obtain ⟨k,pos,pick⟩ := Option.bind_eq_some.mp picked
  obtain ⟨v,named,eq⟩ := Option.bind_eq_some.mp pick
  cases eq
  exact ⟨_,pos,member,h.exact named (same ▸ idx)⟩


end Vive.Core.Check.Flow.Product
