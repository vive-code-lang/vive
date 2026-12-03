-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallBoundary
import Vive.Core.Check.Flow.Access

/-! Recover the formal obligations of a call from its checked
    actuals. The caller has no named positions; a callee can
    publish borrowed results and carry mutable descriptors. -/
namespace Vive.Core.Check.Flow.Arguments

open Result
open Typing (Env Formal Described)
open AccessFacts (Present Free Word)

private theorem no_windows (h : caller.childWindows = []) : ChildLoans.callWindows? caller d args = none := by
  simp [ChildLoans.callWindows?,h,guard,Bind.bind,Option.bind]

private theorem unscoped (plain : (c.slot i).origins = none) (h : callLoan c s free d args i formal ns = .ok v) :
    formal.ty.scopedRoots? c.program.records = none := by
  unfold callLoan at h
  obtain ⟨_,_,h⟩ := bind_ok h
  dsimp only at h
  by_cases bare : (formal.ty.scopedRoots? c.program.records).isNone
  · exact Option.isNone_iff_eq_none.mp bare
  simp [bare,plain] at h

private def Allowed (rs : List Record) (bindings : List (Nat × Slot)) (s : Live) (i : Nat) :=
  ∀ cell ∈ s.toList.zipIdx, i ∈ cell.1.parents →
    ∃ pair ∈ bindings, pair.1 = cell.2 ∧ pair.2.live ∧ (pair.2.ty.scopeRoot? rs == some .mutbytes)

private theorem hasLoan {s : Live} {i j : Nat} {v : SlotState} (slot : s[j]? = some v) (parent : i ∈ v.parents) : SlotState.hasLoan s i := by
  obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp slot
  exact Array.any_eq_true.mpr ⟨_,bound,(PlaceLoans.retained _).mpr parent⟩

private theorem allowed (records : SameLookup c.program.records rs) (ty : formal.ty == .mutbytes)
    (ok : mutableLoans c pc s bindings i formal = .ok ()) : Allowed rs bindings s i := by
  rintro ⟨v,j⟩ hit parent
  have slot : s[j]? = some v := by simpa using List.mem_zipIdx_iff_getElem?.mp hit
  obtain ⟨bound,at_⟩ := Array.getElem?_eq_some_iff.mp slot
  have retained : s[j]!.retains i := by
    rw [getElem!_pos s j bound,at_]
    exact (PlaceLoans.retained _).mpr parent
  have owner := hasLoan slot parent
  unfold mutableLoans at ok
  simp only [ty,owner,Bool.true_and,if_true] at ok
  split at ok <;> try contradiction
  rename_i all
  have permitted := ScopedRecords.covered_mutable_position all bound retained
  obtain ⟨⟨k,t⟩,arg,selected⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp permitted)
  split at selected <;> try contradiction
  rename_i condition
  obtain ⟨live,root⟩ := Bool.and_eq_true_iff.mp condition
  rw [records.root] at root
  exact ⟨(k,t),arg,Option.some.inj selected,live,root⟩

theorem window_available (granted : ChildLoans.allows s i ws) : Typing.Available s i (some ws) := by
  intro cell mem held
  have ok : s.any (ChildLoans.conflicts i ws) = false := by simpa [ChildLoans.allows] using granted
  have no := Array.any_eq_false.mp ok
  obtain ⟨j,hj,eq⟩ := Array.mem_iff_getElem.mp (show cell ∈ s by simpa using mem)
  have free := no j hj
  rw [eq] at free
  have retains := (PlaceLoans.retained _).mpr held
  cases cell <;> try exact (free retains).elim
  rename_i owner first
  refine ⟨ws,rfl,first,List.mem_cons_self,fun h => ?_⟩
  apply free
  have same := List.mem_singleton.mp held
  simp [ChildLoans.conflicts,same,h]

private theorem windows_eq (same : a.childWindows = b.childWindows) :
    ChildLoans.callWindows? a d args = ChildLoans.callWindows? b d args := by
  simp only [ChildLoans.callWindows?,ChildLoans.window?,same]

private theorem head_actual {d : Proc} {args : List Nat} (unique : (d.args.map (·.name)).Nodup) (used : (i,slot) ∈ args.zip d.args)
    (first : d.args.head?.any (·.name == slot.name)) : args.head? = some i := by
  cases xs : d.args with
  | nil => simp [xs] at first
  | cons x rest =>
    have name : x.name = slot.name := by simpa [xs] using first
    cases args with
    | nil => simp at used
    | cons first_ more =>
      rw [xs,List.zip_cons_cons] at used
      rcases List.mem_cons.mp used with here | tail
      · exact congrArg some (Prod.mk.inj here).1.symm
      have bad : slot.name ∈ rest.map (·.name) := List.mem_map_of_mem (List.of_mem_zip tail).2
      simp only [xs,List.map_cons,List.nodup_cons,name] at unique
      exact (unique.1 bad).elim

private structure Actual (c : TransferScope) (pc : Nat) (s : Live) (args : List Nat) (d : Proc) (i : Nat) (formal : Slot) : Prop where
  present : Present s i formal.live
  mutable_ : mutableLoans c pc s (args.zip d.args) i formal = .ok ()
  named : formal.origins.isSome → formal.ty.scopedRoots? c.program.records = none
  free : formal.origins = none → formal.ty.isBorrowed = false → Free s i ∨
    ∃ ws, d.args.head?.any (·.name == formal.name) ∧ ChildLoans.callWindows? c.decl d args = some ws ∧ Typing.Available s i (some ws)

def Matching (c : TransferScope) (g : Env) (d : Proc) :=
  c.decl.childWindows = [] ∨ (c.decl.childWindows = g.caller.childWindows ∧ (d.args.map (·.name)).Nodup)

private theorem Actual.formal (h : Actual c pc s args d i slot) (inside : i < s.size)
    (law : Typing.InputLaw c.program.records d slot) (records : SameLookup c.program.records g.records)
    (roots : Typing.Plain.Unbound g) (use_ : (i,slot) ∈ args.zip d.args) (matching_ : Matching c g d) : Formal g s d args i slot := by
  have borrowed : slot.origins.isSome → slot.ty.isBorrowed := fun named => law.bare (h.named named) named
  refine ⟨(AccessFacts.holds_iff inside).mpr h.present,?_,fun ty => allowed records ty h.mutable_,?_⟩
  · intro no
    have plain : slot.origins = none := by
      cases ns : slot.origins
      · rfl
      have impossible := borrowed (by rw [ns]; rfl)
      rw [no] at impossible
      contradiction
    rcases h.free plain no with free | ⟨ws,first,range,ok⟩
    · exact free.available
    rcases matching_ with empty | ⟨same,names⟩
    · rw [no_windows empty] at range
      contradiction
    rw [if_pos (head_actual names use_ first),←windows_eq same,range]
    exact ok
  intro src found
  cases ns : slot.origins
  · simp [Typing.formalRoots,Typing.origins,ns] at found
  have yes := borrowed (by rw [ns]; rfl)
  rw [if_pos yes]
  simp [Typing.From,roots i]

private theorem examined (plain : ∀ i, (c.slot i).origins = none)
    (checked : transfer c pc (SlotState.hasLoan s) s (.call name ts args ws) = .ok result) :
    ∃ d, findProc c.program name = .ok d ∧ ∀ pair ∈ args.zip d.args, Actual c pc s args d pair.1 pair.2 := by
  dsimp only [transfer] at checked
  obtain ⟨_,_,checked⟩ := bind_ok checked
  obtain ⟨d,found,checked⟩ := bind_ok checked
  obtain ⟨_,run,_⟩ := bind_ok checked
  refine ⟨d,found,each run ?_⟩
  rintro ⟨i,slot⟩ ⟨no,yes⟩ ack h
  dsimp only at h
  obtain ⟨_,present,h⟩ := bind_ok h
  obtain ⟨_,mutable_,h⟩ := bind_ok h
  constructor
  · repeat' first
      | exact ⟨_,(Except.ok.inj h).symm⟩
      | obtain ⟨_,_,h⟩ := bind_ok h
      | split at h
      | contradiction
  refine ⟨AccessFacts.required present,mutable_,?_,?_⟩
  · intro some_
    cases named : slot.origins
    · simp [named] at some_
    simp only [named] at h
    obtain ⟨_,borrow,_⟩ := bind_ok h
    exact unscoped (plain i) borrow
  intro nil take
  change slot.origins = none at nil
  rw [nil] at h
  simp only [take,Bool.not_false,if_true] at h
  by_cases head : d.args.head?.any (·.name == slot.name)
  all_goals
    simp only [head,↓reduceIte] at h
    obtain ⟨_,free,_⟩ := bind_ok h
  · cases range : ChildLoans.callWindows? c.decl d args <;> simp only [range] at free
    · exact .inl (AccessFacts.unheld free)
    split at free <;> try contradiction
    exact .inr ⟨_,head,rfl,window_available (by assumption)⟩
  exact .inl (AccessFacts.unheld free)

theorem formal_windows (plain : ∀ i, (c.slot i).origins = none)
    (windows_ : ∀ d, findProc c.program name = .ok d → Matching c g d)
    (records : SameLookup c.program.records g.records) (roots : Typing.Plain.Unbound g)
    (described : ∀ d, findProc c.program name = .ok d → Described c.program.records d)
    (bound : ∀ i ∈ args, i < s.size)
    (checked : transfer c pc (SlotState.hasLoan s) s (.call name ts args ws) = .ok result) :
    ∃ d, findProc c.program name = .ok d ∧ Admission.Actuals g s d args := by
  obtain ⟨d,found,query⟩ := examined plain checked
  refine ⟨d,found,fun pair mem => ?_⟩
  obtain ⟨actual,formal⟩ := List.of_mem_zip mem
  exact (query pair mem).formal (bound _ actual) (described _ found _ formal) records roots mem (windows_ _ found)

theorem formals (plain : ∀ i, (c.slot i).origins = none) (windows_ : c.decl.childWindows = [])
    (records : SameLookup c.program.records g.records) (roots : Typing.Plain.Unbound g)
    (described : ∀ d, findProc c.program name = .ok d → Described c.program.records d)
    (bound : ∀ i ∈ args, i < s.size)
    (checked : transfer c pc (SlotState.hasLoan s) s (.call name ts args ws) = .ok result) :
    ∃ d, findProc c.program name = .ok d ∧ Admission.Actuals g s d args :=
  formal_windows plain (fun _ _ => Or.inl windows_) records roots described bound checked

private theorem touched (notAll : refreshAll op = false) (h : touches op i) :
    ∃ role, (role,i) ∈ (Typing.operands op).1 := by
  rw [touches,notAll,Bool.false_or] at h
  revert h
  apply Operation.foldOperands_rel op (fun (seen : Bool) (xs : List (IR.Role × Nat) × List Nat) =>
    seen → ∃ role, (role,i) ∈ xs.1)
  · simp
  · intro role j old xs prior hit
    rcases Bool.or_eq_true_iff.mp hit with yes | new_
    · obtain ⟨r,here⟩ := prior yes
      exact ⟨r,List.mem_cons_of_mem _ here⟩
    cases eq_of_beq (Bool.and_eq_true_iff.mp new_).2
    exact ⟨role,List.mem_cons_self⟩
  intro w old xs prior
  cases w <;> exact prior

theorem bound (h : Typing.HasOperands g (.call name ts args ws)) (hi : i ∈ args) : i < g.slots.size := by
  have changed : touches (.call name ts args ws) i := by simpa using hi
  obtain ⟨r,mem⟩ := touched rfl changed
  exact h.2.1 (r,i) mem

end Vive.Core.Check.Flow.Arguments
