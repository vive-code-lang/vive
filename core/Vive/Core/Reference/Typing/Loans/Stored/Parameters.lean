-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Stored.Carriers
import Vive.Core.Reference.Typing.Loans.Actuals

/-! For a stored parameter, the type and named parent in the public
    signature identify the slots used by a fresh activation. -/
namespace Vive.Core.Reference.Typed.Loans.Stored
open Typing
open FrameOccupancy.Composition (Attached)
variable {g : Env} {d : Proc} {dst : Slot} {i j : Nat}

def Bound (names : List String) (d : Proc) (args values : Slots) :=
  ∀ {i : Nat} {dst : Slot}, d.args[i]? = some dst → tracks names dst.ty →
    ∀ {name parent}, dst.origins = some (.exact name ()) → d.args[index d name]? = some parent → readType parent.ty →
      ∀ v, values[i]! = some v → Attached args[index d name]! v

theorem Bound.empty : Bound [] d args values := by
  intro _ _ _ h
  rw [tracks_empty] at h
  contradiction

theorem source_name {names : List String} {where_ : Nat → Nat}
    (origin : origins names where_ dst = some (.exact j none)) :
    ∃ n, dst.origins = some (.exact n ()) ∧ j = where_ (names.idxOf n) := by
  obtain ⟨s,found,raw⟩ := Option.map_eq_some.mp origin
  cases s with
  | exact name unit_ =>
    cases unit_
    exact ⟨name,found,(LoanOrigin.exact.inj raw).1.symm⟩
  | alternatives | product => contradiction

theorem argument (sig : Signature (g.withProc d)) (slot : dst ∈ d.args) (name : dst.origins = some (.exact n ())) :
    ∃ parent, d.args[index d n]? = some parent ∧ parent.live ∧ (d.slots.map (·.name)).idxOf n = index d n := by
  have mem : n ∈ dst.roots := by simp [Slot.roots,name,LoanOrigin.roots]
  obtain ⟨parent,h,rfl,live,_⟩ := (sig.formal slot).2.2.2 n mem
  have names : ((d.args.map (·.name)) ++ (d.locals.map (·.name))).Nodup := by simpa [Env.withProc,Proc.slots] using sig.2.1
  refine ⟨parent,named_index (List.pairwise_append.mp names).1 h,live,?_⟩
  have member : parent.name ∈ d.args.map (·.name) := List.mem_map_of_mem h
  simp [Proc.slots,index,List.idxOf_append,member]

theorem declared_root (sig : Signature (g.withProc d)) (slot : d.args[i]? = some dst)
    (name : dst.origins = some (.exact n ())) : (g.withProc d).roots i = some (.exact (index d n) none) := by
  obtain ⟨_,_,_,idx⟩ := argument sig (List.mem_of_getElem? slot) name
  rw [Env.roots,argument_slot slot]
  change origins (d.slots.map (·.name)) id dst = _
  simp [origins,name,LoanOrigin.mapM,idx,bind,pure,Id.run]

theorem input {g : Env} (sig : Signature (g.withProc d)) (mark : tracks names ((g.withProc d).ty i))
    (active : Holds (entry (g.withProc d)) i true) :
    d.args[i]? = some ((g.withProc d).slot i) := by
  have bound : i < (g.withProc d).slots.size := by
    obtain ⟨_,hit,_⟩ := active
    simpa [Typing.entry] using (Array.getElem?_eq_some_iff.mp hit).1
  by_cases inside : i < d.args.length
  · simp [Env.slot,Env.withProc,Proc.slots,List.getElem?_append_left inside,inside]
  have live := (entrant bound).mp active
  have local_ := (sig.2.2.2.2.2.2.2 _ ((g.withProc d).member bound)).2.2.2
  simp only [Env.withProc,if_neg inside] at local_
  obtain ⟨_,found⟩ := Option.isSome_iff_exists.mp (local_.1.trans live)
  have byte := (local_.2 _ (Option.mem_toList.mpr found)).2
  change ((g.withProc d).ty i).isByteView = true at byte
  cases h : (g.withProc d).ty i <;> rw [h] at byte mark <;> contradiction

theorem Bound.initial (sig : Signature (g.withProc d)) (claimed : Bound names d args args) :
    Carriers names (g.withProc d) (entry (g.withProc d)) args := by
  intro i mark j read origin state v held
  have formal := input sig mark ⟨_,state,rfl⟩
  obtain ⟨n,name,idx⟩ := source_name origin
  obtain ⟨parent,hit,_,ordinal⟩ := argument sig (List.mem_of_getElem? formal) name
  have eq : j = index d n := idx.trans ordinal
  rw [eq] at read ⊢
  have kind : readType parent.ty := by simpa [Env.ty,argument_slot hit] using read
  exact claimed formal mark name hit kind v held

theorem entry_at {q : CheckedProc} {args : Slots} (arity : args.size = q.decl.args.length) (arg : q.decl.args[i]? = some dst) :
    (entrySlots q args)[i]! = args[i]! := by
  have bound := arity.symm ▸ (List.getElem?_eq_some_iff.mp arg).1
  simp only [CallInventory.value_eq_join,entrySlots,Array.getElem?_append_left bound]

theorem Bound.enter {q : CheckedProc} {args : Slots} (from_ : Bound names q.decl args args)
    (arity : args.size = q.decl.args.length) : Bound names q.decl (entrySlots q args) (entrySlots q args) := by
  intro i dst hit mark name parent eq src read v held
  rw [entry_at arity src]
  rw [entry_at arity hit] at held
  exact from_ hit mark eq src read v held

theorem Bound.result {q : CheckedProc} {args : Slots} (from_ : Bound names q.decl (entrySlots q args) out)
    (arity : args.size = q.decl.args.length) : Bound names q.decl args out := by
  intro i dst hit mark name parent eq src read v held
  rw [←entry_at arity src]
  exact from_ hit mark eq src read v held

end Vive.Core.Reference.Typed.Loans.Stored
