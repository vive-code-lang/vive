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

private def PositionLaw (p : Program) (d : Proc) (s : Slot) :=
  if (s.ty.scopedRoots? p.records).isNone then s.productRoots? = none
  else s.origins.isSome ∧ (s.exactRoot?.isSome ∨ s.productRoots?.isSome) ∧ (s ∈ d.args → AllRoots d s)

private theorem positions (hit : checkSlotDeclarations p d = .ok ()) : ∀ s ∈ d.slots, PositionLaw p d s := by
  unfold checkSlotDeclarations at hit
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
    obtain ⟨_,_,_,x⟩ := admitted_anchor_view one
    obtain ⟨_,_,_,y⟩ := admitted_anchor_view two
    have root := pair_names refs
    refine ⟨by simp [root],by simp [refs],fun mem n name => ?_⟩
    have found : n = a ∨ n = b := by simpa [Slot.roots,root,LoanOrigin.roots] using name
    rcases found with rfl | rfl
    · exact anchor x mem
    exact anchor y mem
  · rename_i target eq
    simp only [eq,Option.isNone_some,Bool.false_eq_true,↓reduceIte]
    split at ran <;> try contradiction
    rename_i n name
    obtain ⟨_,one,_⟩ := bind_ok ran
    obtain ⟨_,_,_,x⟩ := admitted_anchor_view one
    have root := exact_name name
    refine ⟨by simp [root],by simp [name],fun mem j found => ?_⟩
    have same : j = n := by simpa [Slot.roots,root,LoanOrigin.roots] using found
    subst j
    exact anchor x mem
  rename_i eq
  simp only [eq,Option.isNone_none,↓reduceIte]
  split at ran <;> try contradiction
  simpa using (show ¬s.productRoots?.isSome by assumption)

private def BareInput (d : Proc) (s : Slot) :=
  (s.ty.isBorrowed → s.origins = none → s.live ∧ s.name ∈ d.yes ∧ s.name ∈ d.no) ∧ AllRoots d s ∧ (s.origins.isSome → s.ty.isBorrowed)

private theorem arguments (hit : checkSlotDeclarations p d = .ok ()) :
    ∀ s ∈ d.args, (s.ty.scopedRoots? p.records).isNone → BareInput d s := by
  unfold checkSlotDeclarations at hit
  obtain ⟨_,_,hit⟩ := bind_ok hit
  obtain ⟨_,ok,_⟩ := bind_ok hit
  refine each (p := fun s : Slot => (s.ty.scopedRoots? p.records).isNone → BareInput d s) ok ?_
  intro s prev ack ran
  dsimp only at ran
  constructor
  · repeat' first | exact ⟨_,(Except.ok.inj ran).symm⟩ | obtain ⟨_,_,ran⟩ := bind_ok ran | split at ran | contradiction
  intro plain
  simp only [Option.isNone_iff_eq_none.mp plain,Option.isSome_none,Bool.false_eq_true,↓reduceIte,pure_bind] at ran
  cases named : s.origins <;> simp only [named] at ran
  · refine ⟨?_,by simp [AllRoots,Slot.roots,named]⟩
    intro borrowed _
    split at ran <;> try contradiction
    rename_i keep
    simpa [borrowed,and_assoc] using keep
  rename_i origin
  obtain ⟨allowed,ran⟩ := passed ran
  have loan : s.ty.isBorrowed := by
    have type_ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1).2
    cases t : s.ty <;> rw [t] at type_ <;> first | rfl | contradiction
  refine ⟨by simp [named],?_,fun _ => loan⟩
  unfold AllRoots
  simp only [Slot.roots,named,Option.map_some,Option.getD_some]
  obtain ⟨_,ok,_⟩ := bind_ok ran
  refine each (p := Root d) ok ?_
  intro n _ _ ran
  split at ran <;> try contradiction
  rename_i parent found
  obtain ⟨checks,ran⟩ := passed ran
  have name := List.find?_some found
  refine ⟨⟨_,(Except.ok.inj ran).symm⟩,parent,List.mem_of_find?_eq_some found,eq_of_beq name,?_⟩
  simp only [Bool.and_eq_true,List.contains_iff_mem] at checks
  exact ⟨checks.1.1.1,checks.1.2,checks.2⟩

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
  have shape (named : (s.ty.scopedRoots? p.records).isSome) : s.exactRoot?.isSome ∨ s.productRoots?.isSome := by
    have pos := positions hit s (List.mem_append_left _ mem)
    obtain ⟨t,eq⟩ := Option.isSome_iff_exists.mp named
    simp only [PositionLaw,eq,Option.isNone_some,Bool.false_eq_true,↓reduceIte] at pos
    exact pos.2.1
  refine ⟨?_,?_,product,shape,fun h => (arguments hit _ mem (by simp [h])).2.2⟩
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
