-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Compiler.Correspondence.Lexical.Segment
import Vive.Compiler.Correspondence.Lexical.SmallStep.Dispatch
import Vive.Compiler.Correspondence.Lexical.Knowledge

/-! Relate the lexical computation to the selected worker. Positions
    contain logical bindings and their physical homes. The procedure
    may take any finite number of machine steps between positions. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

open Region.Reference (World activation)

def Endpoint.rep (w : Worker) (p : Checked) (policy : RunPolicy) (roots : Roots) (end_ : Endpoint)
    (world : World σ) (x : Region.Reference.State σ) :=
  end_.presence w roots world x ∧ Reached p policy w.proc x.1

abbrev Script (r : Region Event α β) := SmallStep.Plan SmallStep.Activation r
abbrev syntaxPlan := SmallStep.control SmallStep.Activation

def Implements (w : Worker) (start : α → Endpoint) {source : Region Event α β} (task : Script source) (post : β → Endpoint)
    (minimum := 0) :=
  ∀ (σ : Type) p policy (oracle : Provider.Oracle σ) calls meaning roots {probe : SmallStep.Probe σ}, Agreement w.imports p policy oracle calls meaning roots probe →
    SmallStep.Relates (activation p policy oracle calls) (w.imports.Allows roots) probe.focus meaning ((Endpoint.rep w p policy roots) ∘ start)
      task ((Endpoint.rep w p policy roots) ∘ post) minimum

namespace Implements

variable {w : Worker} {pre : α → Endpoint} {mid : β → Endpoint} {post : γ → Endpoint}

theorem pure {f : α → β} (h : ∀ a, pre a = mid (f a)) : Implements w pre (.pure f) mid :=
  fun _ _ _ _ _ _ _ _ _ => SmallStep.Relates.pure fun {a} _ _ ready => by dsimp; rwa [←h a]

theorem seq {r : Script first} {s : Script second} (a : Implements w pre r mid k) (b : Implements w mid s post j) :
    Implements w pre (.seq r s) post (k+j) :=
  fun _ p policy oracle c m roots _ ok => SmallStep.Relates.seq (a _ p policy oracle c m roots ok) (b _ p policy oracle c m roots ok)

theorem cases {r : Script first} {s : Script second} (a : Implements w pre r post) (b : Implements w mid s post) :
    Implements w (Sum.elim pre mid) (.cases r s) post := by
  intro _ p policy oracle c m roots probe ok
  have rel := SmallStep.Relates.cases (a _ p policy oracle c m roots ok) (b _ p policy oracle c m roots ok)
  apply rel.consequence _ (fun x => x) (Nat.le_refl _)
  rintro ⟨u|v,w⟩ _ x <;> exact x

theorem loop {r : Script first} (a : Implements w pre r (Sum.elim pre mid) 1) : Implements w pre (.loop r) mid := by
  intro _ p policy oracle c m roots probe ok
  have rel := a _ p policy oracle c m roots ok
  apply SmallStep.Relates.loop
  apply rel.consequence (fun x => x) _ (Nat.le_refl _)
  rintro ⟨u|v,w⟩ _ x <;> exact x

theorem after {r : Script first} {s : Script second} {pre : Scope → Endpoint} {d : Edges}
    (a : Implements w pre r {d with next := next}.resolve k)
    (b : Implements w next.accept s d.resolve) : Implements w pre (syntaxPlan.after r s) d.resolve k :=
  a.seq (b.cases (pure (fun _ => rfl)))

theorem select {a : Script left} {b : Script right} {cond : Scalar} {pre : Scope → Endpoint} {d : Edges}
    (t : Implements w pre (.compute (choice cond)) (d.choose y n) k)
    (yes : Implements w y.accept a d.resolve)
    (no : Implements w n.accept b d.resolve) :
    Implements w pre (syntaxPlan.select cond a b) d.resolve k :=
  t.seq ((yes.cases no).cases (pure (fun _ => rfl)))

theorem iterate {run : Script first} {next : Script second} {cond : Scalar} {start stop body : Destination} {out : Edges}
    (test : Implements w start.accept (.compute (choice cond)) (Edges.choose ⟨start,stop,start⟩ body stop) 1)
    (work : Implements w body.accept run (Edges.mk start stop start).resolve)
    (rest : Implements w stop.accept next out.resolve) :
    Implements w start.accept (syntaxPlan.after (.loop (syntaxPlan.iteration cond run)) next) out.resolve := by
  have pass := select test work (pure (f := fun s => Sum.inr (Signal.leave s)) fun _ => rfl)
  have split_ : Implements w (Edges.mk start stop start).resolve (.pure Flow.recur)
      (Sum.elim start.accept ({out with next := stop} : Edges).resolve) := by
    apply pure
    rintro (v|(l|r|a)) <;> rfl
  exact (pass.seq split_).loop.after rest

end Implements

def check {β} (w : Worker) (knowledge : Knowledge w.proc) (pos : Position) (ends : List Destination)
    (f : Scope → Computation β) (post : β → Endpoint) (reify : Reify f post) (minimum := 0) :
    Result (PLift (Implements w (Destination.of pos).accept (.compute f) post minimum)) := do
  let init := (pos.layout.initial w.proc.decl.slots.length).pin w.ports
  let base := ((init.vacancies (pos.fresh w)).vacancies (w.vacancies pos.pc)).known knowledge pos.pc
  let stops := ends.filterMap (fun d => d.position.map (·.pc))
  let journal := fun (s : State) => Journal.mk (pos.layout.terms s.bank) []
  let checked ← Certification.all (P := fun s => Delivers w f post minimum (journal s) (.here pos.pc s))
    (fun s => search w reify stops w.proc.code.size minimum (journal s) (.here pos.pc s)) (pos.layout.states base)
  return ⟨by
    intro σ p policy oracle calls meaning roots probe ok
    apply Follows.relates
    rintro vars world x ⟨⟨site,slots,held,start,rfl⟩,seen⟩
    rw [Destination.of_accept] at start
    obtain ⟨rfl,size,fresh,vacs,loc⟩ := start
    have prior : base.Valid (.ofSlots slots roots) slots w.proc.decl.slots.length :=
      seen.known knowledge ((((loc.initial (roots := roots) size).pin held).vacancies fresh).vacancies vacs)
    obtain ⟨s,mem,initial⟩ := loc.states prior
    have runs := checked.down s mem (v := Valuation.ofSlots slots roots) σ p policy oracle calls meaning world ok initial
    simp only [journal,Journal.resume,Replies.values,List.map_nil,Computation.resume,Valuation.ofSlots,loc.terms initial.bank] at runs
    apply runs.strengthen
    intro n y b a path out
    obtain ⟨_,_,replay⟩ := Region.Reference.expanded ok.runs path
    exact ⟨out,seen.walk replay⟩⟩

theorem action_pure (f : α → β) : Computation.action (fun a => .done (f a)) = Region.pure f := by
  funext a l b; exact propext Computation.run_done

def checkPure {β} (w : Worker) (knowledge : Knowledge w.proc) (pos : Position) (ends : List Destination)
    (f : Scope → β) (post : β → Endpoint) (reify : ReifyPure (post ∘ f)) :
    Result (PLift (Implements w (Destination.of pos).accept (.pure f) post)) := do
  let r ← check w knowledge pos ends (fun x => .done (f x)) post (Reify.ofPure reify)
  return ⟨by
    intro σ p policy oracle calls meaning roots probe ok
    exact ⟨by rw [←action_pure]; exact (r.down σ p policy oracle calls meaning roots ok).tracks,fun _ {_ _ _} _ => .done,
      (r.down σ p policy oracle calls meaning roots ok).visible⟩⟩

end Vive.Compiler.Correspondence.Lexical
