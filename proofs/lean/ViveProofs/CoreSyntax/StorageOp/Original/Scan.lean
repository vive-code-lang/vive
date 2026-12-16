-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Original.Line
import ViveProofs.CoreSyntax.StorageOp.Original.Layout
import ViveProofs.CoreSyntax.Linked.Ordinary

/-! A literal row survives the entire body scan, including
    neighboring local declarations and statement expansions. -/
namespace ViveProofs.CoreSyntax.StorageOp.Original
open Vive.Core
open Vive.Source (statement)
open Result (bind_ok)

def Plain (words : List String) := Literal words ∧ Unadjusted words

private theorem no_site {ln : Line} (text : ln.content = .text ln.words) (raw : Literal (statement ln.words).2) :
    ¬Vive.Source.Targets.unwindSite ln.content := by
  rw [text]
  simp only [Vive.Source.Targets.unwindSite]
  generalize (statement ln.words).2 = ws at *
  split <;> simp [Literal,expansions] at raw
  simp_all [Vive.Source.Call.direct,Text.isPrefixOf_eq,Vive.Source.Targets.storageHandler,
    Vive.Source.Targets.storageHandler?,Vive.Source.Targets.handlerVerbs,List.lookup]
  repeat split <;> simp_all

theorem step (text : ln.content = .text ln.words) (raw : Plain (statement ln.words).2)
    (run : Vive.Frontend.Body.step resolve records fields r ln = .ok next) :
    next.proc.body = r.proc.body.push (Body.command ln) ∧ next.proc.priorityFields? = r.proc.priorityFields? := by
  cases Body.step_view run with
  | declaration _ eq _ =>
    rw [eq,Body.statement_plain (w := "locals") (by decide)] at raw
    simp [Plain,Literal,expansions] at raw
  | unwind _ eq _ _ _ =>
    rw [eq,Body.statement_plain (w := "unwind") (by decide)] at raw
    simp [Plain,Literal,expansions] at raw
  | command priorities site _ success =>
    have same := site.resolve_right (no_site text raw.1)
    subst priorities
    have fields : (Body.atLine r).priorityFields? = r.proc.priorityFields? := by
      unfold Body.atLine
      split <;> rfl
    rw [← Body.atLine_body r,←fields]
    split at success
    · exact append text raw.1 success
    · obtain ⟨_,fields,next⟩ := bind_ok success
      rw [layout text raw.2] at fields
      cases fields
      exact append text raw.1 next

private theorem scan (text : ln.content = .text ln.words) (raw : Plain (statement ln.words).2)
    (m : ln ∈ rows) (run : Body.scan resolve records fields r rows = .ok out) : Body.command ln ∈ out.proc.body := by
  induction rows generalizing r with
  | nil => cases m
  | cons x xs ih =>
    rw [Body.scan,List.foldlM_cons] at run
    obtain ⟨_,first,rest⟩ := bind_ok run
    rcases List.mem_cons.mp m with rfl | later
    · have code := (Body.scanned rest).code
      rw [(step text raw first).1] at code
      exact Array.mem_toList.mp (code.subset (by simp))
    · exact ih later rest

theorem emitted (text : ln.content = .text ln.words) (raw : Plain (statement ln.words).2)
    (m : ln ∈ rows) (run : Vive.Frontend.Body.read resolve records fields loc p rows = .ok q) :
    Body.command ln ∈ q.body := by
  obtain ⟨_,ok,_,_,rfl⟩ := Body.read_parts.mp run
  exact scan text raw (Array.mem_toList.mpr m) ok

end ViveProofs.CoreSyntax.StorageOp.Original
