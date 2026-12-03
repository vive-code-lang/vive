-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Workers

/-! Every task binding comes from its exact launch, foreground or continuation statement. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Scheduling.Scope (Parsed Follows scope_iff statement_closed enter leave)

private theorem after_workers {body : Array Stmt} {spec : Concurrency.Scope} (h : Parsed group body spec) :
    spec.tail.toList = (body.toList.drop spec.children.toList.length).drop spec.foreground.toList.length := by
  rw [h.tail,Array.toList_extract,List.extract,←Array.length_toList,←List.length_drop,List.take_length,List.drop_drop]
  cases front : spec.foreground <;> simp [Concurrency.Scope.workers,front,Option.toArray]

private theorem after_children {body : Array Stmt} {spec : Concurrency.Scope} (h : Parsed group body spec) :
    Follows (body.toList.drop spec.children.toList.length).head? spec.foreground := by
  simpa using h.follows

theorem task {visit : Visit} (src : Covers r bs (.taskScope group body)) (ih : Smaller r (.taskScope group body) visit) :
    Checks r bs (Elaboration.statement (.taskScope group body) cap (fun xs _ => visit xs)) := by
  constructor
  intro q x z run ok
  have root := src.child (env := bs) (body := body) (by simp [scopes])
  obtain ⟨plan,a,b,final,parsed,owned,front,done,_,rfl⟩ := (statement_closed run).inferred
  have start : Agrees r bs (enter q) := ⟨ok.lookup,ok.sources⟩
  obtain ⟨child,yes,tail⟩ := children parsed.launches owned start root
  obtain ⟨after_,enter_,rest⟩ := foreground (after_children parsed) front yes tail
  rw [←after_workers parsed] at rest
  have lt := Concurrency.scope_tail_size ((scope_iff (path := q.path)).mpr parsed)
  have next := (ih plan.tail (by simp; omega) after_ rest).success done enter_
  exact ⟨ok.lookup,next.sources⟩

end ViveProofs.Inference.Origins
