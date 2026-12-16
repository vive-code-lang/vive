-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Original.Located

/-! A source criterion for untouched instructions. It is stated
    on word lists, before any name resolution or type checking. -/
namespace ViveProofs.CoreSyntax.StorageOp.Original
open Vive.Core
open Vive.Source (statement)
open Result (bind_ok)

private def sample (ws : List String) : Line := {location := "",content := .text ws}

structure Straight (ws : List String) : Prop where
  plain : Plain ws
  direct : Direct (sample ws)
  unstaged : ws ≠ ["stage","results"]

def Input (c : Vive.Source.Instruction) := c = .text c.words ∧ Straight (statement c.words).2

private theorem Straight.on (h : Straight ln.words) : Direct ln :=
  ⟨h.direct.early,h.direct.indexed,h.direct.parallel,h.direct.matching,h.direct.view,h.direct.paths,h.direct.literals⟩

def Output (xs : Array Line) := ∀ ln ∈ xs, Straight ln.words

theorem Output.profile (fresh : d.valueInputs = []) (h : Output d.body) (fields : d.priorityFields? = none) : Profile d := by
  refine ⟨fresh,?_,fun _ mem => (h _ mem).on,fields⟩
  cases site : d.body[0]? with
  | none => simp
  | some ln => simp [(h ln (Array.mem_of_getElem? site)).unstaged]

private theorem follow (h : Output r.proc.body) (all : ∀ ln ∈ rows, Input ln.content)
    (run : Body.scan resolve records layouts r rows = .ok out) : Output out.proc.body ∧ out.proc.priorityFields? = r.proc.priorityFields? := by
  induction rows generalizing r with
  | nil => cases run; exact ⟨h,rfl⟩
  | cons x xs ih =>
    rw [Body.scan,List.foldlM_cons] at run
    obtain ⟨_,op,tail⟩ := bind_ok run
    obtain ⟨⟨text,w⟩,next⟩ := List.forall_mem_cons.mp all
    obtain ⟨push,fields⟩ := step (ln := x) text w.plain op
    obtain ⟨last,same⟩ := ih (by
      rw [push]
      intro v mem
      rcases Array.mem_push.mp mem with old | rfl
      · exact h _ old
      · exact w) next tail
    exact ⟨last,same.trans fields⟩

theorem output (empty : p.body = #[]) (all : ∀ ln ∈ rows, Input ln.content)
    (run : Vive.Frontend.Body.read resolve records layouts loc p rows = .ok q) : Output q.body ∧ q.priorityFields? = p.priorityFields? := by
  obtain ⟨_,ok,_,_,rfl⟩ := Body.read_parts.mp run
  have start : Output (Vive.Frontend.Body.start p).proc.body := by
    change Output p.body; simp [empty,Output]
  exact follow start (fun _ m => all _ (Array.mem_toList.mp m)) ok

theorem linked (w : Linked.AuthoredWorker ms v m d p) (all : ∀ ln ∈ d.body, Input ln.content) : Output p.body ∧ p.priorityFields? = none := by
  have kept : w.declaration.body = d.body := by
    rcases w.mapped with e | ⟨_,_,_,_,_,_,_,run⟩
    · exact e.symm
    · exact Bound.idle_rows run (fun l m => same (line := l) (all _ m).1 (all _ m).2.plain.1)
  obtain ⟨_,hd,sig,read⟩ := w.typed
  have empty := congrArg Proc.body sig.result
  have src : ∀ ln ∈ Linked.locatedBody w.input.path w.declaration, Input ln.content := by
    intro ln mem
    obtain ⟨i,at_⟩ := Array.mem_iff_getElem?.mp mem
    rw [Linked.located_at,kept] at at_
    obtain ⟨line,hit,rfl⟩ := Option.map_eq_some'.mp at_
    exact all line (Array.mem_iff_getElem?.mpr ⟨i,hit⟩)
  obtain ⟨body,fields⟩ := output (p := Linked.entry v w.input w.declaration w.source hd) empty src read
  exact ⟨body,fields.trans (congrArg Proc.priorityFields? sig.result)⟩

end ViveProofs.CoreSyntax.StorageOp.Original
