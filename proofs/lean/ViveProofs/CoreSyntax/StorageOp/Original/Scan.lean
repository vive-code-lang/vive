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

theorem step (text : ln.content = .text ln.words) (raw : Plain (statement ln.words).2)
    (run : Vive.Frontend.Body.step resolve records fields r ln = .ok next) :
    next.proc.body = r.proc.body.push (Body.command ln) := by
  unfold Vive.Frontend.Body.step at run
  simp only [pure_bind,bind_pure] at run
  split at run
  case' isTrue =>
    split at run
    case h_1 words eq =>
      rw [eq,Body.statement_plain (w := "locals") (by decide)] at raw
      simp [Plain,Literal,expansions] at raw
  all_goals
    obtain ⟨⟨proc,labels⟩,go,end_⟩ := bind_ok run
    cases end_
    have success := Linked.problem_iff.mp go
    split at success
    · have old := append text raw.1 success
      exact old
    · obtain ⟨_,fields,next⟩ := bind_ok success
      rw [layout text raw.2] at fields
      cases fields
      have old := append text raw.1 next
      exact old

private theorem scan (text : ln.content = .text ln.words) (raw : Plain (statement ln.words).2)
    (m : ln ∈ rows) (run : Body.scan resolve records fields r rows = .ok out) : Body.command ln ∈ out.proc.body := by
  induction rows generalizing r with
  | nil => cases m
  | cons x xs ih =>
    rw [Body.scan,List.foldlM_cons] at run
    obtain ⟨_,first,rest⟩ := bind_ok run
    rcases List.mem_cons.mp m with rfl | later
    · have code := (Body.scanned rest).code
      rw [step text raw first] at code
      exact Array.mem_toList.mp (code.subset (by simp))
    · exact ih later rest

theorem emitted (text : ln.content = .text ln.words) (raw : Plain (statement ln.words).2)
    (m : ln ∈ rows) (run : Vive.Frontend.Body.read resolve records fields loc p rows = .ok q) :
    Body.command ln ∈ q.body := by
  obtain ⟨_,ok,_,_,rfl⟩ := Body.read_parts.mp run
  exact scan text raw (Array.mem_toList.mpr m) ok

end ViveProofs.CoreSyntax.StorageOp.Original
