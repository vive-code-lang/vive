-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Physical.Execution
import Vive.Core.Optimize.Elision.Provider
import Vive.Core.Reference.Provider.Frame

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

open Reference
abbrev Formals := Array (Option UInt64)
abbrev Seeds := String → Formals
abbrev usingFormals (args : Seeds) (q : CheckedProc) := contextOf q (args q.decl.name)

theorem entry_value {q : CheckedProc} (actual : prepareCall s args windows = .ok (some (a,parents)))
    (enters : Has (entrySlots q a) j x) : ∃ i, args[j]? = some i ∧ Has s i x := by
  rw [has_iff,entrySlots] at enters
  have within : j < a.size := by
    by_cases at_ : j < a.size
    · exact at_
    exact (entry_local_not_word q a j (Nat.le_of_not_gt at_) x enters).elim
  rw [Array.getElem?_append_left within] at enters
  obtain ⟨i,passed,cell⟩ := prepare_whole_source actual (by simp) enters
  refine ⟨i,passed,has_iff.mpr ?_⟩
  rw [CallInventory.value_eq_join] at cell
  cases hit : s[i]? <;> simp [hit] at cell
  rw [cell]

private theorem fromParent {j : Nat} (h : Has (restoreParents parents slots) j w) : Has slots j w := by
  induction parents generalizing slots with
  | nil => exact h
  | cons pair ps ih =>
    obtain ⟨i,view⟩ := pair
    have prev : (slots.set! i (some (.byteView view)))[j]? = some (some (.word w)) :=
      has_iff.mp (ih h)
    by_cases eq : i = j
    · subst i
      have bound : j < slots.size := by simpa using (Array.getElem?_eq_some_iff.mp prev).1
      simp [bound] at prev
    · exact has_iff.mpr (by simpa [Array.set!_eq_setIfInBounds,eq] using prev)

/-- On restoration the last formal mapped to a home supplies its value.
A window parent overwrites that value only with a byte view. -/
theorem received (q : CheckedProc) (pos : args[j]? = some i) (last : i ∉ args.drop (j+1))
    (value : Has (restoreArgs (moveArgs s args) args (restoreParents parents slots)) i w) : Has slots j w := by
  rw [has_iff] at value
  have bound : i < s.size := by simpa [restoreArgs_size,moveArgs_size] using (Array.getElem?_eq_some_iff.mp value).1
  have got := Provider.resume_at ⟨q,0,s⟩ args parents 0 0 ⟨true,slots,{}⟩ pos last bound
  simp only [Provider.resume,value,Option.some.injEq,CallInventory.value_eq_join] at got
  apply fromParent (parents := parents)
  rw [has_iff]
  cases hit : (restoreParents parents slots)[j]? <;> simp [hit] at got
  rw [←got]

def exactAt (c : Context) (pc i : Nat) (n : UInt64) :=
  let f := (slotAt c pc i).run' {}
  f.low == n && f.high == n

private def obligations (c : Context) (pc : Nat) (args : List Nat) (dest : Formals) : List Need :=
  args.zipIdx.filterMap fun (home,j) =>
    match dest[j]?.join with
    | none => none
    | some n => if exactAt c pc home n then none else some (Need.equal pc (.reg home) (.lit n))

/-- A constant that remains after a callee returns can justify a later
actual. Request its literal value through the intervening physical writes
when the local SSA query sees a fresh call result. -/
private def argumentNeeds (seeds : Seeds) (c : Context) (pc site : Nat) : List Need :=
  match c.p.code[site]? with
  | some (.step (.call target _ args _) ..) => obligations c pc args (seeds target)
  | _ => []

def required (seeds : Seeds) (c : Context) (pc : Nat) := argumentNeeds seeds c pc pc

/-- The second child of a fork reads the pre-fork frame. -/
def requiredWith (seeds : Seeds) (c : Context) (peers : Bool) (pc : Nat) :=
  let own := required seeds c pc
  if peers then match c.p.code[pc]? with
    | some (.step (.call _ _ _ []) i _) => own ++ argumentNeeds seeds c pc i
    | _ => own
  else own

def Started (peers : Bool) (q : CheckedProc) (pc i : Nat) :=
  i = pc ∨ peers = true ∧ Provider.LaunchPC q pc i

private theorem eligible {c : Context} (how : Started peers c.p pc i) (m : d ∈ argumentNeeds seeds c pc i) :
    d ∈ requiredWith seeds c peers pc := by
  have here (h : d ∈ required seeds c pc) : d ∈ requiredWith seeds c peers pc := by
    unfold requiredWith
    split
    · split <;> first | exact h | exact List.mem_append_left _ h
    · exact h
  rcases how with rfl | ⟨yes,launch⟩
  · exact here m
  cases launch with
  | current => exact here m
  | sibling site => simp [requiredWith,yes,site,m]

theorem arguments {q child : CheckedProc} (state : AtFrame (usingFormals seeds q) pc t)
    (held : Present (usingFormals seeds q) pc t (requiredWith seeds (usingFormals seeds q) peers pc))
    (how : Started peers q pc callPC) (call : q.code[callPC]? = some (.step (.call child.decl.name ts ids windows) y z))
    (actual : prepareCall t ids windows = .ok (some (a,parents))) :
    Admits (usingFormals seeds child) (entrySlots child a) := by
  intro j n x found hit
  change (seeds child.decl.name)[j]?.join = some n at found
  obtain ⟨i,passed,cell⟩ := entry_value actual hit
  let c := usingFormals seeds q
  by_cases h : exactAt c pc i n
  · simp only [exactAt,Bool.and_eq_true,beq_iff_eq] at h
    have f := AtFrame.slot state cell .empty
    exact (exact_of_eq f (h.1.trans h.2.symm)).trans h.1
  have want : Need.equal pc (.reg i) (.lit n) ∈ requiredWith seeds (usingFormals seeds q) peers pc := by
    apply eligible (c := c) how
    have asked : c.p.code[callPC]? = _ := call
    rw [argumentNeeds,asked]
    refine List.mem_filterMap.mpr ⟨(i,j),List.mem_zipIdx_iff_getElem?.mpr passed,?_⟩
    simp only [found]
    exact if_neg h
  exact held _ want rfl x n cell rfl

theorem Identity.extras {extras : Nat → List Need} (cert : Identity c plan extras) (init : Admits c s)
    (trace : Vive.Analysis.Visit (Step plan c.p) s pc t) : Present c pc t (extras pc) :=
  let ⟨live,known⟩ := cert.current init trace
  known.weaken (cert.extra pc live)

theorem Identity.argumentsWith {q child : CheckedProc} (cert : Identity (usingFormals seeds q) plan (requiredWith seeds (usingFormals seeds q) peers))
    (init : Admits (usingFormals seeds q) s) (trace : Vive.Analysis.Visit (Step plan q) s pc t)
    (how : Started peers q pc callPC) (call : q.code[callPC]? = some (.step (.call child.decl.name ts ids windows) y z))
    (actual : prepareCall t ids windows = .ok (some (a,parents))) :
    Admits (usingFormals seeds child) (entrySlots child a) :=
  Physical.arguments (cert.requested init trace) (cert.extras init trace) how call actual

theorem Identity.arguments {q child : CheckedProc} (cert : Identity (usingFormals seeds q) plan (required seeds (usingFormals seeds q)))
    (init : Admits (usingFormals seeds q) s) (trace : Vive.Analysis.Visit (Step plan q) s pc t)
    (call : q.code[pc]? = some (.step (.call child.decl.name ts ids windows) y z))
    (actual : prepareCall t ids windows = .ok (some (a,parents))) :
    Admits (usingFormals seeds child) (entrySlots child a) :=
  Identity.argumentsWith (peers := false) cert init trace (.inl rfl) call actual

theorem Admits.unrestricted {c : Context} (free : c.formals.all Option.isNone) : Admits c s := by
  intro i n x known _
  cases h : c.formals[i]? with
  | none => simp [h] at known
  | some w =>
    obtain ⟨hi,eq⟩ := Array.getElem?_eq_some_iff.mp h
    have none_ := Array.all_eq_true.mp free i hi
    rw [eq,Option.isNone_iff_eq_none] at none_
    simp [h,none_] at known

end ViveProofs.Optimization.WordFacts.Physical
