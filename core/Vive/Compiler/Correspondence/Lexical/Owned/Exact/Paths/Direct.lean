-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths.Walk

/-!
# The direct replies preceding a query

A direct prefix stays in one invocation. Calls that have returned
contribute their parsed reply after the helper execution. The final
query can be a return or a prepared request awaiting its response.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
open Core Reference Marked

variable {g : Checked} {ctx : Session g σ} {p : Program}

inductive Reads (p : Program) (supply : Supply σ) : Focus σ → List Exchange → Observation → Memory → σ → Prop where
  | now {a : Focus σ} (signal : a.next p point) : Reads p supply a [] point a.mem a.host
  | reply (step : Move p supply a (.reply r tree m h) b) (rest : Reads p supply b calls point n k) :
      Reads p supply a (r :: calls) point n k

def exposePoint (p : Program) (name : String) : Observation → Observation
  | .returned b s => .returned b (p.publicSlots name s)
  | .request target args => .request target args

def Observed (p : Program) (ctx : Session g σ) (a : Location σ) (calls : List Exchange) (point : Observation) (n : Memory) (k : σ) :=
  ∃ raw last, Observes g ctx.policy ctx.oracle a.proc a.pc a.slots a.mem a.host raw last n k ∧
    p.history raw = calls ∧ exposePoint p a.name last = point

private theorem witness (bound : Boundary p name ctx q pc s m point) (h : σ) :
    ∃ raw, Observes g ctx.policy ctx.oracle q pc s m h [] raw m h ∧ exposePoint p name raw = point := by
  cases bound with
  | ret fetch => exact ⟨_,.ret fetch,rfl⟩
  | item fetch _ => exact ⟨_,.item fetch,rfl⟩
  | text fetch => exact ⟨_,.text fetch,rfl⟩
  | call fetch prep _ => exact ⟨_,.request fetch prep,rfl⟩
  | release fetch _ marked live _ _ =>
    exact ⟨_,.release fetch marked live,by simp [exposePoint,FrameOccupancy.Composition.source_slot live]⟩

theorem precede {policy : RunPolicy} {q : CheckedProc} (path : Approach policy q m dst t pc s)
    (run : Observes g policy oracle q dst t m h calls point n k) : Observes g policy oracle q pc s m h calls point n k := by
  induction path with
  | here => exact run
  | jump fetch _ ih => exact .jump fetch ih
  | op fetch ran no mem _ ih =>
    rw [←mem] at ih
    simpa [no] using Observes.op fetch ran ih

theorem Present.observed (site : Present p ctx a point) : Observed p ctx a [] point a.mem a.host := by
  obtain ⟨_,_,path,bound⟩ := site
  obtain ⟨raw,run,same⟩ := witness bound a.host
  exact ⟨[],raw,precede path run,rfl,same⟩

private theorem prependCall (r : Response ctx name actual m h bit raw n k tree)
    (fetch : q.code[pc]? = some (.step (.call name ts args ws) y z)) (prep : prepareCall s args ws = .ok (some (actual,parents)))
    (tail : Observes g ctx.policy ctx.oracle q (if bit then y else z) (restoreArgs (moveArgs s args) args (restoreParents parents raw))
      n k calls point after_ state) :
    Observes g ctx.policy ctx.oracle q pc s m h (answer name actual bit raw :: calls) point after_ state := by
  cases r with
  | worker found local_ run => exact .call fetch prep found local_ run.history tail
  | native found leaf reply => exact .native fetch prep found leaf reply tail

private theorem Action.prepend (run : Action ctx a event b) (visible : event.expose p = .reply r tree m h)
    (rest : Observed p ctx b calls point n k) : Observed p ctx a (r :: calls) point n k := by
  obtain ⟨trace,last,ran,rfl,eq⟩ := rest
  cases run with
  | enter => contradiction
  | op site step receipt =>
    cases visible
    exact ⟨_,last,.op site step ran,by rw [receipt]; rfl,eq⟩
  | reply site prep resp =>
    cases visible
    exact ⟨_,last,prependCall resp site prep ran,rfl,eq⟩

theorem Step.prepend (run : Step p ctx a (.reply r tree m h) b) (rest : Observed p ctx b calls point n k) :
    Observed p ctx a (r :: calls) point n k := by
  obtain ⟨_,_,_,path,action,_,pub⟩ := run
  obtain ⟨_,_,ran,vis,e⟩ := action.prepend pub rest
  exact ⟨_,_,precede path ran,vis,e⟩

theorem Reads.target (run : Reads p (p.environment ctx) state calls point n k) (family : Family p g)
    (active : Active p ctx a) (initial : a.expose p = state) : Observed p ctx a calls point n k := by
  induction run generalizing a with
  | now query =>
    cases initial
    exact ((active.next_iff family).mp query).observed
  | reply step _ ih =>
    rw [←initial] at step
    obtain ⟨_,actual,eq⟩ := forward family active step
    exact actual.prepend (ih (actual.active family active) eq)

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
