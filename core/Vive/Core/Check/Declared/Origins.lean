-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared
import Vive.Core.Result.Lists
import Vive.Core.Typing.Delta.Inputs

/-! Every named origin of a formal can be resolved within the formal
    prefix. This includes both positions in an anchored product. -/
namespace Vive.Core.Check

open Result Typing

private theorem passed {flag : Bool} {work : Result α} (ok : (if flag then work else .error e) = .ok x) :
    flag ∧ work = .ok x := by
  split at ok <;> first | exact ⟨by assumption,ok⟩ | contradiction

private def Root (d : Proc) (n : String) := ∃ t ∈ d.args, t.name = n ∧ t.live ∧ n ∈ d.yes ∧ n ∈ d.no

private theorem anchor {d : Proc} {s : Slot}
    (named : d.args.any (·.name == s.name) → (d.args.any (fun a => a.name == n && a.live) && d.yes.contains n && d.no.contains n) = true)
    (formal : s ∈ d.args) : Root d n := by
  have h := named (List.any_eq_true.mpr ⟨s,formal,by simp⟩)
  simp only [Bool.and_eq_true,List.any_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  obtain ⟨⟨⟨t,member,name,live⟩,yes⟩,no⟩ := h
  exact ⟨t,member,name,live,yes,no⟩

private def AllRoots (d : Proc) (s : Slot) := ∀ n ∈ s.roots, Root d n

private theorem exact_name {s : Slot} (h : s.exactRoot? = some n) : s.origins = some (.exact n ()) := by
  obtain ⟨o,origin,exact_⟩ := Option.bind_eq_some.mp h
  cases o <;> first | contradiction | cases Option.some.inj exact_; exact origin

private theorem pair_names {s : Slot} (h : s.productRoots? = some (a,b)) : s.origins = some (.product a b) := by
  obtain ⟨o,origin,exact_⟩ := Option.bind_eq_some.mp h
  cases o <;> first | contradiction | cases Option.some.inj exact_; exact origin

abbrev declarationEnv (p : Program) (d : Proc) := env {records := p.records,procs := []} d {}

private theorem hasAnchor {ty : Ty} {d : Proc} (hit : d.slots.find? (·.name == n) = some slot) (typed : slot.ty = ty.anchorView) :
    (d.slots.find? (·.name == n)).any (fun s => s.ty == ty.anchorView) := by
  simp [hit,typed]

private def PositionLaw (p : Program) (d : Proc) (s : Slot) :=
  if (s.ty.scopedRoots? p.records).isNone then s.productRoots? = none
  else s.origins.isSome ∧ RootsMatch (declarationEnv p d) s ∧ (s ∈ d.args → AllRoots d s)

private theorem checked_positions (hit : checkPositions p d xs = .ok ()) : ∀ s ∈ xs, PositionLaw p d s := by
  unfold checkPositions at hit
  obtain ⟨_,ok,_⟩ := bind_ok hit
  refine each (p := PositionLaw p d) ok ?_
  intro s prev ack ran
  dsimp only at ran
  constructor
  · repeat' first | exact ⟨_,(Except.ok.inj ran).symm⟩ | obtain ⟨_,_,ran⟩ := bind_ok ran | split at ran | contradiction
  unfold PositionLaw
  split at ran
  · rename_i left right eq
    simp only [eq,Option.isNone_some,Bool.false_eq_true,↓reduceIte]
    split at ran <;> try contradiction
    rename_i a b refs
    obtain ⟨_,one,ran⟩ := bind_ok ran
    obtain ⟨_,two,_⟩ := bind_ok ran
    obtain ⟨_,left,lt,x⟩ := admitted_anchor_view one
    obtain ⟨_,right,rt,y⟩ := admitted_anchor_view two
    have root := pair_names refs
    refine ⟨by simp [root],?_,fun mem n name => ?_⟩
    · unfold RootsMatch
      change s.ty.scopedRoots? (declarationEnv p d).records = _ at eq
      rw [eq]
      exact ⟨_,refs,hasAnchor left lt,hasAnchor right rt⟩
    have found : n = a ∨ n = b := by simpa [Slot.roots,root,LoanOrigin.roots] using name
    rcases found with rfl | rfl
    · exact anchor x mem
    exact anchor y mem
  · rename_i target eq
    simp only [eq,Option.isNone_some,Bool.false_eq_true,↓reduceIte]
    split at ran <;> try contradiction
    rename_i n name
    obtain ⟨_,one,_⟩ := bind_ok ran
    obtain ⟨_,left,lt,x⟩ := admitted_anchor_view one
    have root := exact_name name
    refine ⟨by simp [root],?_,fun mem j found => ?_⟩
    · unfold RootsMatch
      change s.ty.scopedRoots? (declarationEnv p d).records = _ at eq
      rw [eq]
      exact ⟨_,name,hasAnchor left lt⟩
    have same : j = n := by simpa [Slot.roots,root,LoanOrigin.roots] using found
    subst j
    exact anchor x mem
  rename_i eq
  simp only [eq,Option.isNone_none,↓reduceIte]
  split at ran <;> try contradiction
  simpa using (show ¬s.productRoots?.isSome by assumption)

private theorem positions (hit : checkSlotDeclarations p d = .ok ()) : ∀ s ∈ d.slots, PositionLaw p d s :=
  checked_positions (declared_checks hit).1

private theorem compatible (t v : Ty) (ok : (if t.isTypedView then
    v == t || (if t.isExclusiveView then v.byteCarrier == .mutbytes else v.isByteView)
    else if t.isByteView then t.acceptsByteOrigin v else (v matches .ref _ | .slice _)) = true) : lends t v := by
  unfold lends
  split <;> rename_i typed
  · rw [if_pos typed] at ok
    cases h : t.isExclusiveView <;> simp [h] at *
    · rcases ok with eq | bytes
      · exact .inl (.inl eq)
      cases v <;> first | contradiction | exact .inl (.inr rfl) | exact .inr rfl | skip
      case packedBytes w f => cases w <;> first | exact .inl (.inr rfl) | exact .inr rfl
    exact ok
  · rw [if_neg typed] at ok
    exact ok

private def NamedRoot (p : Program) (d : Proc) (s : Slot) (n : String) :=
  Root d n ∧ Found (d.args.find? (·.name == n)) (fun parent => lends s.ty parent.ty ∨ d.regionLender p.records s parent)

private def BareInput (p : Program) (d : Proc) (s : Slot) :=
  (s.ty.isBorrowed → s.origins = none → s.live ∧ s.name ∈ d.yes ∧ s.name ∈ d.no) ∧ AllRoots d s ∧ (s.origins.isSome → s.ty.isBorrowed) ∧
    (s.productRoots? = none → RootsMatch (declarationEnv p d) s)

private theorem arguments (hit : checkSlotDeclarations p d = .ok ()) :
    ∀ s ∈ d.args, (s.ty.scopedRoots? p.records).isNone → BareInput p d s := by
  have hit := (declared_checks hit).2.1
  unfold checkFormalLoans at hit
  obtain ⟨_,ok,_⟩ := bind_ok hit
  refine each (p := fun s : Slot => (s.ty.scopedRoots? p.records).isNone → BareInput p d s) ok ?_
  intro s prev ack ran
  dsimp only at ran
  constructor
  · repeat' first | exact ⟨_,(Except.ok.inj ran).symm⟩ | obtain ⟨_,_,ran⟩ := bind_ok ran | split at ran | contradiction
  intro plain
  simp only [Option.isNone_iff_eq_none.mp plain,Option.isSome_none,Bool.false_eq_true,↓reduceIte,pure_bind] at ran
  have empty : s.ty.scopedRoots? (declarationEnv p d).records = none := Option.isNone_iff_eq_none.mp plain
  cases named : s.origins <;> simp only [named] at ran
  · refine ⟨?_,by simp [AllRoots,Slot.roots,named,RootsMatch,empty]⟩
    intro borrowed _
    split at ran <;> try contradiction
    rename_i keep
    simpa [borrowed,and_assoc] using keep
  rename_i origin
  obtain ⟨allowed,ran⟩ := passed ran
  simp only [Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem,Ty.isLoanResult] at allowed
  obtain ⟨⟨vacant,type_⟩,returns⟩ := allowed
  have loan : s.ty.isLoan ∧ s.ty.isBorrowed := by
    cases t : s.ty <;> rw [t] at type_ <;> first | exact ⟨rfl,rfl⟩ | rcases type_ with h|h <;> contradiction
  have all : ∀ n ∈ s.roots, NamedRoot p d s n := by
    simp only [Slot.roots,named,Option.map_some,Option.getD_some]
    obtain ⟨_,ok,_⟩ := bind_ok ran
    refine each (p := NamedRoot p d s) ok ?_
    intro n _ _ ran
    split at ran <;> try contradiction
    rename_i parent found
    obtain ⟨checks,ran⟩ := passed ran
    simp only [Bool.and_eq_true,List.contains_iff_mem] at checks
    obtain ⟨⟨⟨live,lends⟩,yes⟩,no⟩ := checks
    have eq := List.find?_some found
    exact ⟨⟨_,(Except.ok.inj ran).symm⟩,
      ⟨parent,List.mem_of_find?_eq_some found,eq_of_beq eq,live,yes,no⟩,
      parent,found,(Bool.or_eq_true_iff.mp lends).imp (compatible _ _) (fun h => (Bool.and_eq_true_iff.mp h).1)⟩
  refine ⟨by simp [named],fun n h => (all n h).1,fun _ => loan.2,?_⟩
  intro product
  unfold RootsMatch
  rw [empty]
  exact fun _ => ⟨loan.1,vacant,by simp [product],.inl returns,fun n h => (all n h).2⟩

theorem local_roots_match (ready : checkPositions p d xs = .ok ()) (member : s ∈ xs)
    (init : InitialLocal p.records d s) : RootsMatch (declarationEnv p d) s := by
  have pos := checked_positions ready s member
  unfold PositionLaw at pos
  split at pos
  · rename_i plain
    have empty : s.ty.scopedRoots? (declarationEnv p d).records = none := Option.isNone_iff_eq_none.mp plain
    rcases init.origin empty with missing | shared
    · simp [RootsMatch,empty,missing]
    unfold RootsMatch
    rw [empty]
    intro _
    have allowed := shared
    simp only [Slot.localWindow, Bool.and_eq_true] at allowed
    obtain ⟨⟨⟨bytes,vacant⟩,_⟩,inputs⟩ := allowed
    refine ⟨by rw [eq_of_beq bytes]; rfl,vacant,by simp [pos],.inr shared,?_⟩
    intro n here
    have read := List.all_eq_true.mp inputs n here
    cases get : d.args.find? (·.name == n) with
    | none => simp [get] at read
    | some a =>
      simp only [get,Option.any_some,Bool.and_eq_true] at read
      refine ⟨a,get,.inl ?_⟩
      rw [eq_of_beq bytes] at read ⊢
      exact read.2
  · exact pos.2.1

theorem roots_match (ran : checkSlotDeclarations p d = .ok ()) (member : s ∈ d.slots) :
    RootsMatch (declarationEnv p d) s := by
  have pos := positions ran s member
  unfold PositionLaw at pos
  split at pos
  · rename_i plain
    rcases List.mem_append.mp member with formal | local_
    · exact (arguments ran s formal plain).2.2.2 pos
    exact local_roots_match (declared_checks ran).1 member (initial_locals ran s local_)
  · exact pos.2.1

theorem formal_roots {d : Proc} (hit : checkSlotDeclarations p d = .ok ()) (mem : s ∈ d.args) :
    (s.ty.isBorrowed → s.origins = none → s.live ∧ s.name ∈ d.yes ∧ s.name ∈ d.no) ∧
    (∀ n ∈ s.roots, ∃ t ∈ d.args, t.name = n ∧ t.live ∧ n ∈ d.yes ∧ n ∈ d.no) ∧
    (s.ty.scopedRoots? p.records = none → s.productRoots? = none) := by
  have pos := positions hit s (List.mem_append_left _ mem)
  unfold PositionLaw at pos
  by_cases plain : (s.ty.scopedRoots? p.records).isNone
  · obtain ⟨borrow,name,_⟩ := arguments hit _ mem plain
    exact ⟨borrow,name,fun _ => by simpa [plain] using pos⟩
  simp only [if_neg plain] at pos
  exact ⟨fun _ empty => (by simp [empty] at pos),pos.2.2 mem,fun empty => (plain (by simp [empty])).elim⟩

theorem slot_origins (hit : checkSlotDeclarations p d = .ok ()) : Described p.records d := by
  intro s mem
  obtain ⟨held,names,product⟩ := formal_roots hit mem
  have shape (scoped_ : (s.ty.scopedRoots? p.records).isSome) : s.exactRoot?.isSome ∨ s.productRoots?.isSome := by
    have roots := roots_match hit (List.mem_append_left _ mem)
    obtain ⟨t,eq⟩ := Option.isSome_iff_exists.mp scoped_
    change s.ty.scopedRoots? (declarationEnv p d).records = some t at eq
    simp only [RootsMatch,eq] at roots
    cases t <;> obtain ⟨v,selected,_⟩ := roots <;> simp [selected]
  refine ⟨?_,?_,product,shape,fun h => (arguments hit _ mem (by simp [h])).2.2.1⟩
  · intro borrow empty
    simpa [Proc.liveOnExit] using (held borrow empty).2
  intro n name
  obtain ⟨a,h,eq,_⟩ := names n name
  exact List.mem_map.mpr ⟨a,h,eq⟩

theorem decl_origins (hit : checkDecl p d concrete = .ok ()) : Described p.records d := by
  unfold checkDecl at hit
  obtain ⟨_,_,hit⟩ := bind_ok hit
  obtain ⟨_,_,hit⟩ := bind_ok hit
  obtain ⟨_,_,hit⟩ := bind_ok hit
  obtain ⟨_,_,hit⟩ := bind_ok hit
  obtain ⟨_,s,_⟩ := bind_ok hit
  exact slot_origins s

theorem declaration_origins (hit : checkDeclarations p locals concrete = .ok rs) (mem : d ∈ locals.getD p.procs) :
    Described p.records d := decl_origins (local_decl (declaration_local hit mem)).1

end Vive.Core.Check

