-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Generation

/-! Witness the projection initiated by an actual primitive step.
    Borrowing a tagged payload selects a resident after the tag. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing
open FrameOccupancy.Composition (Projection source_slot place_read resident_read)
variable {s : Slots} {i j : Nat} {v : Value}

theorem written_value (held : (s.set! i (some v))[i]! = some x) : v = x := by
  by_cases inside : i < s.size
  · simpa [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,inside] using held
  simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,inside,getElem!_neg] at held

def Child (s : Slots) (parent : Nat) (v : Value) := ∃ root, s[parent]! = some root ∧ Projection root v

private theorem slice_read (ran : runOp policy s mem (.openSlice i j a n) = .ok out)
    (ok : out.ok = true) (held : out.slots[i]! = some v) : Child s j v := by
  have run := ran
  obtain ⟨base,read,done⟩ := Result.bind_ok run
  have source := source_slot read
  have made : ∃ xs lo hi, v = .slice xs lo hi := by
    split at done <;> try contradiction
    all_goals
      simp only [pure_bind] at done
      obtain ⟨_,_,done⟩ := Result.bind_ok done
      obtain ⟨_,_,done⟩ := Result.bind_ok done
      split at done <;> cases done <;> try contradiction
      exact ⟨_,_,_,(written_value held).symm⟩
  obtain ⟨_,_,_,rfl⟩ := made
  exact ⟨base,source,.slice source ran ok held⟩

private theorem tag (read : variantAt s j true = .ok (active,payload)) :
    ∃ code, s[j]! = some (.reference (.record (.word code :: payload))) := by
  obtain ⟨root,found,done⟩ := Result.bind_ok read
  simp only [↓reduceIte] at done
  repeat' first
    | solve | cases done; exact ⟨_,source_slot found⟩
    | simp only [pure_bind] at done
    | split at done
    | contradiction

def putField (wrap : Value → Value) (s : Slots) (p : Nat × Value) := s.set! p.1 (some (wrap p.2))

theorem opened (wrap : Value → Value) {fields : List (Nat × Value)} (held : (fields.foldl (putField wrap) s)[i]! = some v) :
    s[i]! = some v ∨ ∃ u, (i,u) ∈ fields ∧ v = wrap u := by
  induction fields generalizing s with
  | nil => exact .inl held
  | cons x xs ih =>
    obtain ⟨k,u⟩ := x
    obtain old | ⟨w,mem,value⟩ := ih held
    · by_cases same : k = i
      · subst k
        exact .inr ⟨u,.head _,(written_value old).symm⟩
      exact .inl ((Ownership.set_other _ _ same).symm.trans old)
    exact .inr ⟨w,.tail _ mem,value⟩

private theorem payload (ran : runOp policy s mem (.caseOf j code ids true) = .ok out)
    (empty : s[i]! = none) (held : out.slots[i]! = some v) : Child s j v := by
  obtain ⟨⟨_,fields⟩,read,done⟩ := Result.bind_ok ran
  dsimp only at done
  split at done <;> cases done
  · rw [empty] at held
    contradiction
  obtain ⟨code,source⟩ := tag read
  obtain old | ⟨u,member,rfl⟩ := opened Value.reference (fields:=ids.zip fields) held
  · change s[i]! = some v at old
    rw [empty] at old
    contradiction
  obtain ⟨k,hit⟩ := List.getElem?_of_mem (List.of_mem_zip member).2
  exact ⟨_,source,.cell (index:=k+1) hit⟩

theorem Makes.child [Resources] (m : Makes op i j path) (frame : Realizes g f s) (shape : Shape g op) (read : readType (g.ty j))
    (ran : runOp policy s mem op = .ok out) (ok : out.ok = true) (empty : s[i]! = none)
    (held : out.slots[i]! = some v) : Child s j v := by
  cases m with
  | place =>
    obtain ⟨_,read_,done⟩ := Result.bind_ok ran
    cases done
    cases written_value held
    exact place_read read_
  | cell =>
    obtain ⟨no,_⟩ | ⟨root,k,val,source,at_,_,effect⟩ := resident_read ran
    · rw [no] at ok; contradiction
    rw [effect] at held
    cases written_value held
    exact ⟨root,source,.cell at_⟩
  | whole =>
    obtain ⟨_,window⟩ | ⟨_,span⟩ | ⟨_,_,ty⟩ := Ty.whole_types shape
    · rw [read_window read] at window; contradiction
    · rw [span] at read; contradiction
    have issued := ran
    obtain ⟨parent,old,done⟩ := Result.bind_ok ran
    cases done
    cases written_value held
    have input := source_slot old
    have item := ((frame.slot j).typed _ input).whole_resident (FrameOccupancy.Composition.whole_type ty)
    generalize eq : parent.whole = w at item
    cases item
    rw [eq] at issued held
    exact ⟨_,input,.whole input issued held⟩
  | slice => exact slice_read ran ok held
  | tag => exact payload ran empty held
  | compact =>
    have col := shape.1
    cases h : g.ty j <;> rw [h] at col read <;> contradiction

theorem Makes.derived [Resources] (m : Makes op i j path) (rule : Rule g f op)
    (frame : Realizes g f s) (kind : readType (g.ty i)) (empty : s[i]! = none)
    (ran : runOp policy s mem op = .ok out) (ok : out.ok = true) : Derived g s out.slots [j] i := by
  intro base support value held
  have parent := support j (.head _)
  have kind := m.kind kind rule.sig rule.types parent.1
  obtain ⟨root,source,edge⟩ := m.child frame rule.types.1 kind ran ok empty held
  exact projected (parent.2 kind root source) edge

theorem Links.primitive [Resources] (links : Links g f s) (rule : Rule g f op) (direct : Direct g op)
    (frame : Realizes g f s) (kept : KeptNames g s out.slots) (ran : runOp policy s mem op = .ok out) :
    Links g (result g f op out.ok) out.slots := by
  cases status : out.ok
  · rw [runOp_refused ran status]
    have same : result g f op false = f := by unfold result updates; split <;> first | contradiction | rfl
    rw [same]
    exact links
  intro i kind ne
  by_cases issue : Issues op i
  · obtain ⟨j,path,made⟩ | ⟨home,rows,rfl⟩ := direct.makes kind issue
    · have empty : s[i]! = none := by
        have no := frame.presence (b:=false) (rule.creation direct.independent kind issue).2
        simpa using no
      have from_ := ((rule.reads.2.1 _ issue.port).2 rfl _ (Option.mem_toList.mpr made.source)).1
      exact links.publish (src := .exact j path) kept (made.retained rule direct ran) (made.derived rule frame kind empty ran status) from_
        (rule.published direct.independent kind issue made.source ne) kind ne
    · let src := LoanOrigin.choices home rows (none : Option LoanField)
      have source : writeRoots g (.host (.table i home rows)) i = some src := rfl
      have roots : src.roots = home :: rows := by cases rows <;> rfl
      have shape := rule.types.1
      have keeps : Retains g s out.slots src.roots := by
        intro k hit read
        rw [roots] at hit
        rcases List.mem_cons.mp hit with rfl | row
        · rw [shape.2.1] at read
          contradiction
        rw [shape.2.2 k row] at read
        contradiction
      have frameLocal : Derived g s out.slots src.roots i := by
        intro base support
        have invalid := (support home (by simp [roots])).1
        rw [shape.2.1] at invalid
        contradiction
      have from_ := ((rule.reads.2.1 _ issue.port).2 rfl _ (Option.mem_toList.mpr source)).1
      exact links.publish (src := src) kept keeps frameLocal from_
        (rule.published direct.independent kind issue source ne) kind ne
  exact links.inherited rule direct.independent ran issue kind ne

end Vive.Core.Reference.Typed.Loans
