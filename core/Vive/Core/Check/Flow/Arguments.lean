-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallBoundary
import Vive.Core.Check.Flow.Access
import Vive.Core.Check.Flow.Lending

/-! Recover the formal obligations of a call from its checked
    actuals, including exact single and paired positions and
    alternative sources for borrowed results. -/
namespace Vive.Core.Check.Flow.Arguments

open Result
open Typing (Env Formal Described)
open AccessFacts (Present Free Word)

private theorem no_windows (h : caller.childWindows = []) : ChildLoans.callWindows? caller d args = none := by
  simp [ChildLoans.callWindows?,h,guard,Bind.bind,Option.bind]

private def Allowed (rs : List Record) (bindings : List (Nat × Slot)) (s : Live) (i : Nat) :=
  ∀ cell ∈ s.toList.zipIdx, i ∈ cell.1.parents →
    ∃ pair ∈ bindings, pair.1 = cell.2 ∧ pair.2.live ∧ pair.2.ty.mutablePosition rs

private theorem hasLoan {s : Live} {i j : Nat} {v : SlotState} (slot : s[j]? = some v) (parent : i ∈ v.parents) : SlotState.hasLoan s i := by
  obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp slot
  exact Array.any_eq_true.mpr ⟨_,bound,(PlaceLoans.retained _).mpr parent⟩

private theorem allowed (records : SameLookup c.program.records rs) (ty : formal.ty.byteCarrier == .mutbytes)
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
  rw [Ty.mutablePosition,records.root] at root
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

private def OriginLaw (g : Env) (s : Live) (d : Proc) (args : List Nat) (i : Nat) (slot : Slot) :=
  ∀ src ∈ (Typing.formalRoots d args slot).toList,
    if slot.ty.isBorrowed then Typing.From g s i src
    else g.roots i = some src ∧ (slot.live → s[i]? = some (.loan src))

private def Supplied (c : TransferScope) (s : Live) (d : Proc) (args : List Nat) (i : Nat) (slot : Slot) (ns : LoanOrigin String) :=
  ∃ (free : Nat → Result Unit) (v : SlotState), (free i = .ok () → Free s i) ∧ callLoan c s free d args i slot ns = .ok v

private theorem selected (specific : slot.exactRoot?.isSome ∨ slot.productRoots?.isSome)
    (origin : Typing.formalRoots d args slot = some src) :
    (∃ a, src = .exact a none) ∨ ∃ a b, src = .product a b := by
  cases named : slot.origins <;> simp only [Typing.formalRoots,Typing.origins,named] at origin
  · contradiction
  rename_i roots
  cases roots <;> cases Option.some.inj origin
  · exact .inl ⟨_,rfl⟩
  · simp [Slot.exactRoot?,Slot.productRoots?,named,LoanOrigin.exact?,LoanOrigin.product?] at specific
  · exact .inr ⟨_,_,rfl⟩

/-- Either the caller has no declared positions, or it publishes
    the same positions used by the issuer and supplies all actuals. -/
def Alignment (c : TransferScope) (g : Env) (d : Proc) (args : List Nat) :=
  ((∀ i, (c.slot i).origins = none) ∧ Typing.Plain.Unbound g) ∨ (Parents c g ∧ args.length = d.args.length)

private theorem Supplied.supplies (supply : Supplied c s d args i slot ns) (inside : i < s.size)
    (align : Alignment c g d args) (law : Typing.InputLaw c.program.records d slot) (named : slot.origins = some ns) :
    (slot.ty.isBorrowed = false → Free s i) ∧ OriginLaw g s d args i slot := by
  obtain ⟨free,v,unheld,hit⟩ := supply
  have present : slot.origins.isSome := by rw [named]; rfl
  unfold callLoan at hit
  obtain ⟨roots,found,hit⟩ := bind_ok hit
  dsimp only at hit
  by_cases plain : (slot.ty.scopedRoots? c.program.records).isNone
  · have borrowed := law.bare (Option.isNone_iff_eq_none.mp plain) present
    refine ⟨by simp [borrowed],?_⟩
    intro src mem
    simp only [if_pos borrowed]
    rcases align with ⟨_,empty⟩ | ⟨same,arity⟩
    · simp [Typing.From,empty i]
    have at_ := formal_origins law arity named found
    have eq : src = roots := by simpa [at_] using mem
    subst src
    rw [←formal_union (law.product (Option.isNone_iff_eq_none.mp plain)) at_]
    exact same.sources (by simpa only [if_pos plain,bind_pure] using hit)
  simp only [if_neg plain,pure_bind] at hit
  split at hit <;> try contradiction
  rename_i actual eq
  rcases align with ⟨empty,_⟩ | ⟨same,arity⟩
  · rw [empty] at eq
    contradiction
  obtain ⟨own,declared,hit⟩ := bind_ok hit
  by_cases ne : own != roots
  · simp only [if_pos ne] at hit
    contradiction
  have coincide := loan_eq (show (own == roots) = true by simpa [bne] using ne)
  have into := same.named i actual own eq declared
  rw [coincide] at into
  have at_ := formal_origins law arity named found
  have anchored : (slot.ty.scopedRoots? c.program.records).isSome := by
    cases eq_ : slot.ty.scopedRoots? c.program.records <;> simp_all only [Option.isNone_none,Option.isSome_some,not_true_eq_false]
  have kind := selected (law.position anchored) at_
  have owner : slot.ty.isBorrowed = false := by
    cases ty : slot.ty <;> rw [ty] at anchored <;> first | rfl | contradiction
  simp only [if_neg ne,pure_bind] at hit
  have both : Free s i ∧ (slot.live → s[i]? = some (.loan roots)) := by
    by_cases live : slot.live
    · rcases kind with ⟨a,rfl⟩ | ⟨a,b,rfl⟩
      all_goals
        simp only [if_pos live] at hit
        obtain ⟨_,position,hit⟩ := bind_ok hit
        obtain ⟨_,ok,_⟩ := bind_ok hit
        refine ⟨unheld ok,fun _ => ?_⟩
        rw [getElem?_pos s i inside,←getElem!_pos s i inside]
        first | exact congrArg some (ScopedRecords.checkSource_ok.mp position)
              | exact congrArg some (ScopedRecords.checkPair_ok.mp position)
    simp only [if_neg live,pure_bind] at hit
    obtain ⟨_,ok,_⟩ := bind_ok hit
    exact ⟨unheld ok,fun yes => (live yes).elim⟩
  refine ⟨fun _ => both.1,?_⟩
  simpa [OriginLaw,at_,owner] using And.intro into both.2

private structure Actual (c : TransferScope) (pc : Nat) (s : Live) (args : List Nat) (d : Proc) (i : Nat) (formal : Slot) : Prop where
  present : Present s i formal.live
  mutable_ : mutableLoans c pc s (args.zip d.args) i formal = .ok ()
  named : ∀ ns, formal.origins = some ns → Supplied c s d args i formal ns
  free : formal.origins = none → formal.ty.isBorrowed = false → Free s i ∨
    ∃ ws, d.args.head?.any (·.name == formal.name) ∧ ChildLoans.callWindows? c.decl d args = some ws ∧ Typing.Available s i (some ws)

def Matching (c : TransferScope) (g : Env) (d : Proc) :=
  c.decl.childWindows = [] ∨ (c.decl.childWindows = g.caller.childWindows ∧ (d.args.map (·.name)).Nodup)

private theorem Actual.formal (h : Actual c pc s args d i slot) (inside : i < s.size)
    (law : Typing.InputLaw c.program.records d slot) (records : SameLookup c.program.records g.records)
    (align : Alignment c g d args) (use_ : (i,slot) ∈ args.zip d.args) (matching_ : Matching c g d) : Formal g s d args i slot := by
  refine ⟨(AccessFacts.holds_iff inside).mpr h.present,?_,fun ty => allowed records ty h.mutable_,?_⟩
  · intro no
    cases plain : slot.origins
    case some ns => exact ((h.named ns plain).supplies inside align law plain).1 no |>.available
    rcases h.free plain no with free | ⟨ws,first,range,ok⟩
    · exact free.available
    rcases matching_ with empty | ⟨same,names⟩
    · rw [no_windows empty] at range
      contradiction
    rw [if_pos (head_actual names use_ first),←windows_eq same,range]
    exact ok
  cases ns : slot.origins
  · simp [Typing.formalRoots,Typing.origins,ns]
  exact ((h.named _ ns).supplies inside align law ns).2

private theorem examined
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
  · intro ns named
    change slot.origins = some ns at named
    simp only [named] at h
    obtain ⟨_,borrow,_⟩ := bind_ok h
    exact ⟨_,_,fun free => AccessFacts.unheld free,borrow⟩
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

theorem formal_aligned (same : ∀ d, findProc c.program name = .ok d → Alignment c g d args)
    (windows_ : ∀ d, findProc c.program name = .ok d → Matching c g d)
    (records : SameLookup c.program.records g.records)
    (described : ∀ d, findProc c.program name = .ok d → Described c.program.records d)
    (bound : ∀ i ∈ args, i < s.size)
    (checked : transfer c pc (SlotState.hasLoan s) s (.call name ts args ws) = .ok result) :
    ∃ d, findProc c.program name = .ok d ∧ Admission.Actuals g s d args := by
  obtain ⟨d,found,query⟩ := examined checked
  refine ⟨d,found,fun pair mem => ?_⟩
  obtain ⟨actual,formal⟩ := List.of_mem_zip mem
  exact (query pair mem).formal (bound _ actual) (described _ found _ formal) records (same _ found) mem (windows_ _ found)

theorem formal_windows (plain : ∀ i, (c.slot i).origins = none)
    (windows_ : ∀ d, findProc c.program name = .ok d → Matching c g d)
    (records : SameLookup c.program.records g.records) (roots : Typing.Plain.Unbound g)
    (described : ∀ d, findProc c.program name = .ok d → Described c.program.records d)
    (bound : ∀ i ∈ args, i < s.size)
    (checked : transfer c pc (SlotState.hasLoan s) s (.call name ts args ws) = .ok result) :
    ∃ d, findProc c.program name = .ok d ∧ Admission.Actuals g s d args :=
  formal_aligned (fun _ _ => .inl ⟨plain,roots⟩) windows_ records described bound checked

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

