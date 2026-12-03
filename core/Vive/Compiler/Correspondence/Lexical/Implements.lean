-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Endpoints
import Vive.Compiler.Correspondence.Lexical.Knowledge

/-! Relate the lexical computation to the selected worker. Positions
    contain logical bindings and their physical homes. The procedure
    may take any finite number of machine steps between positions. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

def Endpoint.rep (w : Worker) (p : Checked) (policy : RunPolicy) (m : Memory) (host : σ) (end_ : Endpoint) (x : Region.Reference.State σ) :=
  ∃ site slots, end_.holds w site slots ∧ Reached p policy w.proc (site.target w.proc slots m) ∧ x = (site.target w.proc slots m, host)

def Implements (w : Worker) (start : α → Endpoint) (source : Region Empty α β) (post : β → Endpoint)
    (minimum := 0) :=
  ∀ (σ : Type) p policy (oracle : Provider.Oracle σ) m host,
    Region.Matches (Region.Reference.machine p policy oracle)
      (fun a x => (start a).rep w p policy m host x) source (fun b y => (post b).rep w p policy m host y) minimum

namespace Implements

variable {w : Worker} {pre : α → Endpoint} {mid : β → Endpoint} {post : γ → Endpoint}

theorem pure {f : α → β} (h : ∀ a, pre a = mid (f a)) : Implements w pre (.pure f) mid :=
  fun _ _ _ _ _ _ => Region.Matches.pure fun {a} _ ready => by rwa [←h a]

theorem seq (a : Implements w pre r mid k) (b : Implements w mid s post j) :
    Implements w pre (.seq r s) post (k+j) :=
  fun _ p policy oracle m h => (a _ p policy oracle m h).seq (b _ p policy oracle m h)

theorem cases (a : Implements w pre r post) (b : Implements w mid s post) :
    Implements w (Sum.elim pre mid) (.cases r s) post := by
  intro _ p policy oracle m h
  have relation := (a _ p policy oracle m h).cases (b _ p policy oracle m h)
  apply relation.consequence _ (fun x => x) (by omega)
  rintro (a|b) _ v <;> exact v

theorem loop (a : Implements w pre r (Sum.elim pre mid) 1) : Implements w pre (.Repeat r) mid := by
  intro _ p policy oracle m h
  have rel := a _ p policy oracle m h
  apply Region.Matches.consequence _ (fun x => x) (fun x => x) (Nat.zero_le 1)
  apply Region.Matches.loop
  apply rel.consequence (fun x => x) _ (Nat.le_refl _)
  rintro (a|b) _ v <;> exact v

theorem after {pre : Scope → Endpoint} {d : Edges}
    (a : Implements w pre r {d with next := next}.resolve k)
    (b : Implements w next.accept s d.resolve) : Implements w pre (Lexical.after r s) d.resolve k :=
  a.seq (b.cases (pure (fun _ => rfl)))

theorem select {cond : Scalar} {pre : Scope → Endpoint} {d : Edges}
    (t : Implements w pre (.pure (choice cond)) (d.choose y n) k)
    (yes : Implements w y.accept a d.resolve)
    (no : Implements w n.accept b d.resolve) :
    Implements w pre (Lexical.select cond a b) d.resolve k :=
  t.seq ((yes.cases no).cases (pure (fun _ => rfl)))

theorem iterate {cond : Scalar} {start stop body : Destination} {out : Edges}
    (test : Implements w start.accept (.pure (choice cond)) (Edges.choose ⟨start,stop,start⟩ body stop) 1)
    (work : Implements w body.accept run (Edges.mk start stop start).resolve)
    (rest : Implements w stop.accept next out.resolve) :
    Implements w start.accept (Lexical.after (.Repeat (iteration cond run)) next) out.resolve := by
  have pass := select test work (pure (f := fun s => Sum.inr (Signal.leave s)) fun _ => rfl)
  have split_ : Implements w (Edges.mk start stop start).resolve (.pure Flow.recur)
      (Sum.elim start.accept ({out with next := stop} : Edges).resolve) := by
    apply pure
    rintro (v|(l|r|a)) <;> rfl
  exact (pass.seq split_).loop.after rest

end Implements

abbrev Reify (expected : Scope → Endpoint) :=
  (vars : Scope Term) → (f : Facts) → Result {t : Endpoint Term // Fact f fun v => t.eval v = expected (vars.eval v)}

private def atEnd {spec : Scope → Endpoint} (w : Worker) (vars : Scope Term)
    (read : Reify spec) (x : Node) :
    Result (PLift (Settled w.proc (fun v loc slots => (spec (vars.eval v)).holds w loc slots) x)) := do
  let ⟨t,h⟩ ← read vars x.state.facts
  let ok ← t.check w x
  return ⟨fun {v} _ seen => by dsimp only; rw [←h v seen.facts]; exact ok.down seen⟩

def check {β} (w : Worker) (knowledge : Knowledge w.proc) (pos : Position) (ends : List Destination) (f : Scope → β) (post : β → Endpoint)
    (reify : Reify (post ∘ f)) (minimum := 0) :
    Result (PLift (Implements w (Destination.of pos).accept (.pure f) post minimum)) := do
  let state := (pos.layout.state w.output).known knowledge pos.pc
  let expected := fun v loc slots => (post (f (pos.layout.terms.eval v))).holds w loc slots
  let stops := ends.filterMap (fun d => d.position.map (·.pc))
  let checked ← search w.proc expected (atEnd w pos.layout.terms reify) stops w.proc.code.size minimum (.here pos.pc state)
  return ⟨by
    intro _ p policy oracle m host
    apply Region.Reference.determined
    rintro a x h ⟨site,slots,start,seen,eq⟩
    rw [Destination.of_accept] at start
    obtain ⟨rfl,size,fresh,loc⟩ := start
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨cost,k,s,goal,min,span⟩ := checked.down (seen.known knowledge (loc.state size fresh))
    dsimp only [expected] at goal
    rw [loc.terms] at goal
    exact ⟨cost,_,span p policy m,⟨k,s,goal,seen.more (span p policy m),rfl⟩,min⟩⟩

end Vive.Compiler.Correspondence.Lexical
