-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Physical.Execution

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

open Reference
abbrev Formals := Array (Option UInt64)
abbrev Seeds := String → Formals
abbrev usingFormals (args : Seeds) (q : CheckedProc) := contextOf q (args q.decl.name)

private theorem value {q : CheckedProc} (actual : prepareCall s args windows = .ok (some (a,parents)))
    (enters : Has (entrySlots q a) j x) : ∃ i, args[j]? = some i ∧ Has s i x := by
  rw [has_iff,entrySlots] at enters
  have within : j < a.size := by
    by_cases at_ : j < a.size
    · exact at_
    exact (entry_local_not_word q a j (Nat.le_of_not_gt at_) x enters).elim
  rw [Array.getElem?_append_left within] at enters
  obtain ⟨i,passed,cell⟩ := prepare_whole_source actual (by simp) enters
  refine ⟨i,passed,has_iff.mpr ?_⟩
  rw [slot_eq_join] at cell
  cases hit : s[i]? <;> simp [hit] at cell
  rw [cell]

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
def required (seeds : Seeds) (c : Context) (pc : Nat) : List Need :=
  match c.p.code[pc]? with
  | some (.step (.call target _ args _) ..) => obligations c pc args (seeds target)
  | _ => []

theorem Identity.arguments {q child : CheckedProc} (cert : Identity (usingFormals seeds q) plan (required seeds (usingFormals seeds q)))
    (init : Admits (usingFormals seeds q) s) (trace : Vive.Analysis.Visit (Step plan q) s pc t)
    (call : q.code[pc]? = some (.step (.call child.decl.name ts ids windows) y z))
    (actual : prepareCall t ids windows = .ok (some (a,parents))) :
    Admits (usingFormals seeds child) (entrySlots child a) := by
  intro j n x found hit
  change (seeds child.decl.name)[j]?.join = some n at found
  obtain ⟨i,passed,cell⟩ := value actual hit
  let c := usingFormals seeds q
  by_cases h : exactAt c pc i n
  · simp only [exactAt,Bool.and_eq_true,beq_iff_eq] at h
    have f := AtFrame.slot (cert.requested init trace) cell .empty
    exact (exact_of_eq f (h.1.trans h.2.symm)).trans h.1
  have want : Need.equal pc (.reg i) (.lit n) ∈ required seeds (usingFormals seeds q) pc := by
    have asked : (usingFormals seeds q).p.code[pc]? = _ := call
    rw [required,asked]
    refine List.mem_filterMap.mpr ⟨(i,j),List.mem_zipIdx_iff_getElem?.mpr passed,?_⟩
    simp only [found]
    exact if_neg h
  obtain ⟨live,known⟩ := cert.current init trace
  exact known _ (cert.extra pc live _ want) rfl x n cell rfl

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
