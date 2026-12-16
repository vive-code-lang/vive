-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Elaboration.Place
import ViveProofs.Execution.Specialization.Aliases
import ViveProofs.Execution.Specialization.Ground
import ViveProofs.Diagnostics.SourceRows.Actual

/-! A registered word is a whole operand. Preparing adjacent projected places retains the comparison and its word operand. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open Diagnostics.SourceRows (All Accepts introduced actualRows placed)
open PlaceOperands
variable {d : Proc} {site : Line}

def Holds (d : Proc) (row : Line) := Ground (Visible d) row.words

theorem inserts (d : Proc) (loc : String) : Accepts (Holds d) loc := by
  have disjoint : ∀ s ∈ introduced, s ∉ heads := by decide
  exact fun _ _ h => Ground.plain (disjoint _ h)

private inductive Retains (d : Proc) : List String → List String → Prop where
  | nil : Retains d [] []
  | cons (h : Whole d x → y = x) (rest : Retains d xs ys) : Retains d (x :: xs) (y :: ys)

private theorem stable (aliases : Aliases d) (read : CoreSyntax.Decode.operand x → Visible d x) : Whole d x := by
  by_cases arg : CoreSyntax.Decode.operand x
  · exact (read arg).whole aliases
  simp [CoreSyntax.Decode.operand] at arg
  by_cases arrow : x = "->"
  · subst x; exact .inl (by decide)
  cases arg arrow
  have one : "else".splitOn "." = ["else"] := (Text.splitOn_one "else" '.').mpr ⟨rfl,by decide⟩
  exact .inl (by simp [FieldProjection.path?,one])

private theorem Retains.ground (aliases : Aliases d) (h : Retains d xs ys) (ready : Ground (Visible d) (cmd :: xs)) :
    Ground (Visible d) (cmd :: ys) := by
  intro reserved
  specialize ready reserved
  split at ready
  · rename_i e
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    cases h with
    | cons _ more =>
      cases more with
      | cons same rest =>
        cases rest
        rw [same (ready.whole aliases)]
        exact ready
  · rename_i e
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    cases h with
    | cons left more =>
      cases more with
      | cons right _ =>
        rw [right (stable aliases (fun arg => (ready arg).2.1))]
        intro arg
        rw [left ((ready arg).1.whole aliases)]
        exact ready arg
  · contradiction

private theorem args (start : All (Holds d) b.before)
    (ok : (xs.zipIdx n).foldlM (resolveArg rs d site cmd) (b,seen) = .ok out) :
    ∃ ys, out.2 = ys.reverse ++ seen ∧ Retains d xs ys ∧ All (Holds d) out.1.before := by
  induction xs generalizing n seen b with
  | nil => cases ok; exact ⟨[],rfl,.nil,start⟩
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.foldlM_cons] at ok
    obtain ⟨_,single,run⟩ := bind_ok ok
    obtain ⟨⟨next,y⟩,one,done⟩ := bind_ok single
    cases done
    have prev := actualRows (inserts d _) start one
    obtain ⟨ys,shape,rest,final⟩ := ih prev run
    refine ⟨y::ys,by simpa using shape,.cons ?_ rest,final⟩
    intro here
    have same := Whole.actual (rs:=rs) (b:=b) (line:=site) (snap:=((cmd == "set" || cmd == "dup") && n == 1)) here
    exact (Prod.mk.inj (Except.ok.inj (one.symm.trans same))).2

private theorem rebuilt (aliases : Aliases d) (source : Holds d site) (start : All (Holds d) b.before)
    (old : site.words = cmd :: xs) (run : (xs.zipIdx).foldlM (resolveArg rs d site cmd) (b,[]) = .ok out) :
    All (Holds d) out.1.before ∧ Holds d {site with content := placedOp cmd xs out.2.reverse :: out.2.reverse} := by
  obtain ⟨ys,eq,kept,after⟩ := args start run
  unfold Holds at source
  rw [old] at source
  refine ⟨after,?_⟩
  change Ground (Visible d) (placedOp cmd xs out.2.reverse :: out.2.reverse)
  simp only [eq,List.append_nil,List.reverse_reverse]
  unfold placedOp borrowedOwnerRead?
  split
  · exact kept.ground aliases source
  split <;> first | exact kept.ground aliases source | apply Ground.plain; dsimp; decide

private theorem fresh_ (plain : cmd ∉ heads) : Holds d {site with content := cmd :: xs} := Ground.plain plain

private theorem projection (op : String) (xs : List String) :
    Holds d {site with content := (if op == "ref.local" then "borrow.place" else "read.place") :: xs} := by
  split <;> exact fresh_ (by decide)

private theorem resolvePlaces (aliases : Aliases d) (source : Holds d site) (start : All (Holds d) b.before)
    (ok : PlaceOperands.resolvePlaces records d site b = .ok pair) : All (Holds d) pair.1.before ∧ Holds d pair.2 := by
  cases resolvePlaces_cases ok with
  | same => exact ⟨start,source⟩
  | projection => exact ⟨start,projection _ _⟩
  | destination hit => exact ⟨(placed hit).symm ▸ start,source⟩
  | operands src ran => exact rebuilt aliases source start src ran

theorem operation (aliases : Aliases d) (source : Holds d site) (start : All (Holds d) b.before)
    (ok : PlaceOperands.operation records d site b = .ok pair) : All (Holds d) pair.1.before ∧ Holds d pair.2 := by
  obtain ⟨_,_,placed,opened⟩ := PlaceOperands.operation_cases ok
  obtain ⟨prior,kept⟩ := resolvePlaces aliases source start placed
  cases opened
  · exact ⟨prior,kept⟩
  · exact ⟨All.push.mpr ⟨prior,Ground.plain (show "lend elements" ∉ heads by decide)⟩,fresh_ (by decide)⟩
  · refine ⟨?_,fresh_ (by decide)⟩
    simp only [PlaceOperands.Builder.fieldRef]
    split
    · exact prior
    · exact All.push.mpr ⟨prior,Ground.plain (show "borrow.place" ∉ heads by decide)⟩

private theorem project (cmd : String) (h : (cmd == "read.place" || cmd == "borrow.place")) : cmd ∉ heads := by
  simp at h
  rcases h with rfl | rfl <;> decide

theorem normalized (h : All (Holds d) lines) : All (Holds d) (PlaceOperands.finish base b lines).decl.body := by
  simp only [PlaceOperands.finish,Id.run,pure]
  split
  · exact h
  intro row mem
  obtain ⟨site,used,eq⟩ := Array.mem_map.mp mem
  subst row
  repeat' first
    | exact h _ used
    | exact fresh_ (project _ (by assumption))
    | split

end ViveProofs.Execution.Specialization
