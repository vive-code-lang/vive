-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Positions.Attribution
import Vive.Core.Typing.Positions.Calls

/-! A formal scoped position names live inputs in the argument list.
    Its actual retains those same parent slots on return. -/
namespace Vive.Core.Typing

variable {g : Env} {f : Frame} {d : Proc} {i : Nat} {s : Slot} {args : List Nat}

theorem RootsMatch.named (h : RootsMatch g s) (position : (s.ty.scopedRoots? g.records).isSome) : s.origins.isSome := by
  obtain ⟨root,owned⟩ := Option.isSome_iff_exists.mp position
  simp only [RootsMatch,owned] at h
  cases root <;> obtain ⟨_,hit,_⟩ := h
  all_goals obtain ⟨o,declared,_⟩ := Option.bind_eq_some.mp hit; simp [declared]

def Nominals (g : Env) := ∀ r ∈ g.records, Nominal g.records r

def Arguments (g : Env) (f : Frame) (d : Proc) (args : List Nat) :=
  ∀ pair ∈ args.zip d.args, Formal g f d args pair.1 pair.2

theorem Reads.arguments (reads : Reads g f (.call name ts args ws)) (target : g.callee name = some d) :
    Arguments g f d args := by
  obtain ⟨_,called,valid⟩ := reads.2.2.2
  cases Option.some.inj (called.symm.trans target)
  exact valid

private theorem formal_index (sig : Signature (g.withProc d)) (member : s ∈ d.args) :
    d.args[(d.args.map (·.name)).idxOf s.name]? = some s := by
  have names : ((d.args.map (·.name)) ++ (d.locals.map (·.name))).Nodup := by
    simpa [Env.withProc,Proc.slots] using sig.2.1
  exact named_index (List.pairwise_append.mp names).1 member

/-- A lent scalar can supply a retained read. In the concrete signature
    its formal belongs to the checked read-only forwarding plan. -/
theorem Formal.lent_scalar (actual : Formal g f q args i s)
    (boundary : Boundary (g.withProc q) notes) (member : s ∈ q.args) (scalar : s.ty.isScalar)
    (held : ¬Available f i (if args.head? = some i then ChildLoans.callWindows? g.caller q args else none)) :
    ScalarInputs.scalarType g.caller (g.ty i) ∧ s.live ∧ q.liveOnExit true s ∧ q.liveOnExit false s ∧
      (q.name,(q.args.map (·.name)).idxOf s.name) ∈ notes.shared := by
  have own : s.ty.isBorrowed = false := by cases ty : s.ty <;> rw [ty] at scalar <;> first | contradiction | rfl
  have ok := (actual.2.1 own).resolve_left held
  simp only [ScalarInputs.readsLent,slot_ordinal,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨t,live⟩,yes⟩,no⟩,role⟩ := ok
  have t : ScalarInputs.scalarType g.caller (g.ty i) := t.resolve_right (by
    intro array
    cases ty : s.ty <;> rw [ty] at scalar array <;> contradiction)
  refine ⟨t,live,yes,no,?_⟩
  let k := (q.args.map (·.name)).idxOf s.name
  have slot := formal_index boundary.1 member
  have requested : k ∈ ScalarInputs.readPositions q := by
    unfold ScalarInputs.readPositions
    split
    · rename_i empty
      rcases role with copied | read
      · simp [List.isEmpty_iff.mp empty] at copied
      exact read
    rcases role with copied | read
    · exact List.mem_append_right _ (List.mem_filterMap.mpr
        ⟨(s,k),List.mem_zipIdx_iff_getElem?.mpr slot,by simp [scalar,copied]⟩)
    exact List.mem_append_left _ read
  obtain ⟨entry,hit,_,keeps⟩ := boundary.2.2.1 k requested
  cases Option.some.inj (slot.symm.trans hit)
  exact keeps scalar

theorem Application.position (app : Application g d ts args ws) (sig : Signature g) (nom : Nominals g)
    (header : Signature (g.withProc d)) (arg : (i,s) ∈ args.zip d.args) (owns : (g.ty i).isLoan = false)
    (root : g.roots i = some src) : (formalRoots d args s).isSome ∧ s.ty.isBorrowed = false := by
  have anchored := sig.scoped (roots_bound root) (by simp [root]) owns
  obtain ⟨type_,roots,_⟩ := header.formal (zip_formal arg)
  have shift := type_.representation.scope nom (.zip app.1 app.2.2.1)
  rcases app.member arg with same | shared
  · rw [same,shift.2] at anchored
    have spec := roots.named anchored
    constructor
    · simpa [formalRoots,origins] using spec
    cases ty : s.ty <;> rw [ty] at anchored <;> first | rfl | contradiction
  have := Ty.window_loan (Ty.lends_windows shared).1
  rw [owns] at this
  contradiction

theorem capture_position (sig : Signature g) (nom : Nominals g) (header : Signature (g.withProc d))
    (app : Application g d ts args ws) (arg : (i,s) ∈ args.zip d.args) (owns : (g.ty i).isLoan = false)
    (name : g.roots i = some src) (made : capture g d args i s ok = some v) (active : occupied v) : v = .loan src := by
  obtain ⟨_,from_⟩ := Option.isSome_iff_exists.mp (app.position sig nom header arg owns name).1
  unfold capture at made
  rw [from_] at made
  split at made
  · cases Option.some.inj made; contradiction
  exact (Option.some.inj made).symm.trans (issued_position owns name)

theorem Arguments.parents (supplied : Arguments g f d args) (sig : Signature (g.withProc d))
    (len : args.length = d.args.length) (formal : s ∈ d.args) (source : formalRoots d args s = some src) :
    ∀ j ∈ src.roots, Holds f j true := by
  intro j parent
  rw [origin_indices source] at parent
  obtain ⟨name,mem,rfl⟩ := List.mem_map.mp parent
  obtain ⟨slot,member,rfl,live,_⟩ := (sig.formal formal).2.2.2 _ mem
  have at_ := formal_index sig member
  let k := (d.args.map (·.name)).idxOf slot.name
  have bound : k < args.length := len.symm ▸ (List.getElem?_eq_some_iff.mp at_).1
  have pair : (args[k],slot) ∈ args.zip d.args := by
    refine List.mem_iff_getElem.mpr ⟨k,by simp [len] at bound ⊢; exact bound,?_⟩
    rw [List.getElem_zip,(List.getElem?_eq_some_iff.mp at_).2]
  have active : Holds f args[k] slot.live := (supplied _ pair).1
  change Holds f (args[k]?.getD args.length) true
  simpa [bound,live] using active

theorem Arguments.position (supplied : Arguments g f d args) (sig : Signature g) (nom : Nominals g)
    (header : Signature (g.withProc d)) (app : Application g d ts args ws) (arg : (i,s) ∈ args.zip d.args)
    (owns : (g.ty i).isLoan = false) (root : g.roots i = some src) : ∀ j ∈ src.roots, Holds f j true := by
  obtain ⟨some_,kind⟩ := app.position sig nom header arg owns root
  obtain ⟨declared,eq⟩ := Option.isSome_iff_exists.mp some_
  have actual := (supplied _ arg).2.2.2 declared (Option.mem_toList.mpr eq)
  simp only [kind,Bool.false_eq_true,↓reduceIte] at actual
  cases Option.some.inj (actual.1.symm.trans root)
  exact supplied.parents header app.2.1 (zip_formal arg) eq


theorem call_descriptor {callee : Env} (sig : Signature (callee.withProc d)) (app : Application g d ts args ws)
    (found : g.callee name = some d) (reads : Reads g f (.call name ts args ws))
    (loan : (g.ty i).isLoan) (before : Holds f i true) :
    (result g f (.call name ts args ws) ok)[i]? = f[i]? := by
  apply result_untouched
  intro v hit
  simp only [updates,found,Option.getD_some] at hit
  obtain ⟨⟨j,s⟩,member,cap⟩ := List.mem_filterMap.mp hit
  obtain ⟨_,given,eq⟩ := Option.map_eq_some.mp cap
  cases eq
  rw [capture_descriptor sig app member (reads.arguments found _ member) loan before] at given
  contradiction

end Vive.Core.Typing
