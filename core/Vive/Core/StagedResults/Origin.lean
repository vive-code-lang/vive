-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.StagedResults

/-! The directive disappears. Each remaining line contributes an ordered
    block. An OK return publishes the selected formal results before the
    original line, and jumps enter at the start of the block. -/
namespace Vive.Core.StagedResults
open Result

private def starts (base : Nat) : List (List Line) → List Nat
  | [] => []
  | block :: rest => base :: starts (base + block.length) rest

private abbrev State := MProd (Array Line) (Array Nat)

private theorem written {xs : List α} {step : (x : α) → x ∈ xs → State → Result (ForInStep State)}
    (run : forIn' xs initial step = .ok out) (emit : α → List Line)
    (advance : ∀ x mem a b, step x mem a = .ok b → ∃ c, b = .yield c ∧
      c.1.toList = a.1.toList ++ emit x ∧ c.2 = a.2.push a.1.size) :
    out.1.toList = initial.1.toList ++ xs.flatMap emit ∧
    out.2.toList = initial.2.toList ++ starts initial.1.size (xs.map emit) := by
  induction xs generalizing initial with
  | nil => cases run; simp [starts]
  | cons x xs ih =>
    rw [List.forIn'_cons] at run
    obtain ⟨_,head,rest⟩ := bind_ok run
    obtain ⟨next,rfl,rows,mark⟩ := advance _ _ _ _ head
    obtain ⟨lines,pcs⟩ := ih rest (fun y m => advance y (List.mem_cons_of_mem _ m))
    have size : next.1.size = initial.1.size + (emit x).length := by simpa using congrArg List.length rows
    simp [lines,pcs,rows,mark,size,starts]

def move (ln : Line) (s : Slot) : Line :=
  { location := ln.location, content := ["move",s.name,destination s.name] }

def selected (d : Proc) := d.args.filter fun s => s.ty.isScalar && d.isFreshSuccessResult s

theorem selected_args : selected d ⊆ d.args := fun _ m => (List.mem_filter.mp m).1

def publish (d : Proc) (ln : Line) : List Line :=
  if ln.words == ["return","ok"] then (selected d).map (move ln) ++ [ln] else [ln]

private theorem after_directive (ls : Array Line) :
    (List.range' 1 (ls.size - 1)).map (fun i => ls[i]!) = ls.toList.drop 1 := by
  apply List.ext_getElem
  · simp
  intro i a b
  have within : 1 + i < ls.size := by simp at a; omega
  simp [within,getElem!_pos ls (1+i) within,Nat.add_comm i 1]

/-- The directive and first block both begin at zero. Labels past
    the original body keep their displacement from the end. -/
def relocate (d : Proc) (pc : Nat) : Nat :=
  let rows := d.body.toList.drop 1
  (0 :: starts 0 (rows.map (publish d)))[pc]?.getD ((rows.flatMap (publish d)).length + (pc - d.body.size))

inductive Origin (d : Proc) : Proc → Prop where
  | unchanged : Origin d d
  | staged
      (checked : d.nativeLeaf = none) (ordinary : d.isMethod = false)
      (directive : (d.body[0]?).map (·.words) = some ["stage","results"]) :
      Origin d {d with
        body := ((d.body.toList.drop 1).flatMap (publish d)).toArray
        labels := d.labels.map fun (name,pc) => (name,relocate d pc)
        stagedResults := (selected d).map (·.name)
        locals := d.locals ++ (selected d).map fun s => {s with name := workingSlot s.name}}

private theorem branch {test : Prop} [Decidable test] {a b : Result α}
    (ok : (if test then a else b) = .ok v) : test ∧ a = .ok v ∨ ¬test ∧ b = .ok v := by
  split at ok <;> simp_all

theorem origin (run : expand d = .ok q) : Origin d q := by
  simp only [expand,pure_bind,Std.Range.forIn'_eq_forIn'_range'] at run
  split at run <;> try {cases run; exact .unchanged}
  rename_i directive first
  rcases branch run with ⟨words,run⟩|⟨_,run⟩ <;> try {cases run; exact .unchanged}
  rcases branch run with ⟨_,run⟩|⟨allowed,run⟩ <;> try contradiction
  have local_ : d.nativeLeaf = none ∧ d.isMethod = false := by simpa using allowed
  rcases branch run with ⟨_,run⟩|⟨_,run⟩ <;> try contradiction
  rcases branch run with ⟨_,run⟩|⟨_,run⟩ <;> try contradiction
  obtain ⟨state,loop,run⟩ := bind_ok run
  obtain ⟨lines,pcs⟩ := written loop (fun i => publish d d.body[i]!) (by
    rintro i hi ⟨body,starts⟩ next step
    have within : i < d.body.size := by simp [Std.Range.size] at hi; omega
    simp only [getElem!_pos d.body i within,publish]
    dsimp only at step
    split at step
    · rename_i success
      obtain ⟨added,moves,step⟩ := bind_ok step
      rw [List.forIn_pure_yield_eq_foldl] at moves
      have kept : body ++ ((selected d).map (move d.body[i])).toArray = added := by
        rw [←List.foldl_push, List.foldl_map]
        exact Except.ok.inj moves
      cases step
      exact ⟨_,rfl,by simp [success,←kept],rfl⟩
    · rename_i plain
      cases step
      exact ⟨_,rfl,by simp [plain],rfl⟩)
  have body : state.1 = ((d.body.toList.drop 1).flatMap (publish d)).toArray := by
    apply Array.toList_inj.mp
    rw [←after_directive,List.flatMap_map]
    simpa [Std.Range.size,Function.comp_def] using lines
  have marks : state.2.toList = 0 :: starts 0 ((d.body.toList.drop 1).map (publish d)) := by
    rw [←after_directive,List.map_map]
    simpa [Std.Range.size,Function.comp_def] using pcs
  cases run
  have has : (d.body[0]?).map (·.words) = some ["stage","results"] := by simp [first,eq_of_beq words]
  have evidence := Origin.staged local_.1 local_.2 has
  simp only [relocate,←marks,Array.getElem?_toList,←List.size_toArray,←body] at evidence
  exact evidence

end Vive.Core.StagedResults
