-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Indirect
import Vive.Compiler.Correspondence.Lexical.Prediction

/-! Check a segment of the physical worker up to its next lexical
    boundary. Silent instructions update facts and places. A call
    requires an independently predicted request at the same point. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
open Region.Reference (World activation Local)

def Endpoint.presence (w : Worker) (roots : Roots) (out : Endpoint) (world : World σ) (x : Region.Reference.State σ) :=
  ∃ site slots, w.ports.hold roots slots ∧ out.holds w site slots ∧ x = site.pack w.proc slots world

def Delivers (w : Worker) (f : Scope → Computation α) (post : α → Endpoint) (cost : Nat) (j : Journal) (x : Node) :=
  ∀ {v slots} (σ : Type) p policy (oracle : Provider.Oracle σ) calls meaning world,
    Agreement w.imports p policy oracle calls meaning (Valuation.roots v) → x.state.Valid v slots w.proc.decl.slots.length →
    Follows (activation p policy oracle calls) meaning (j.resume f v) world (x.site.pack w.proc slots world)
      (fun a => (post a).presence w v.roots) cost

variable {w : Worker} {j : Journal} {x : Node} {f : Scope → Computation α} {post : α → Endpoint}

private def finish (w : Worker) (reify : Reify f post) (j : Journal) (x : Node) :
    Result (PLift (Delivers w f post 0 j x)) := do
  let ⟨.done end_,h⟩ ← reify j x.state.facts | throw "unanswered request at boundary"
  let ports ← x.state.checkPorts w.ports
  let out ← end_.check w x
  return ⟨by
    intro v slots σ p policy oracle calls meaning world _ valid
    obtain ⟨a,eq,post⟩ := h v valid.facts
    rw [eq]
    apply Follows.done
    exact ⟨x.site,slots,ports.down valid,post ▸ out.down valid,rfl⟩⟩

private theorem visit (m : Move w.proc pc s)
    (valid : ∀ next ∈ m.children, Delivers w f post (cost-1) j next) :
    Delivers w f post cost j (.here pc s) := by
  intro v slots σ p policy oracle calls meaning world ok seen
  obtain ⟨c,mem,t,after_,exec⟩ := m.valid seen
  have ran := exec p policy world.1
  apply Follows.advance (y := c.site.pack w.proc t world)
  · exact fun h => h
  · exact Local.direct (.ordinary ran) c.site.zero
  · intro tr z r
    exact Local.unique ran c.site.zero r
  · exact valid c mem _ _ _ _ _ _ _ ok after_

private theorem requested (ready : Expected j f post s.facts (.pending n args)) (d : Interaction w pc s n args)
    (next : ∀ r ∈ d.modes, Delivers w f post (cost-1) (j.reply (r.map List.length)) (d.next r)) :
    Delivers w f post cost j (.here pc s) := by
  intro v slots σ p policy oracle calls meaning world ok seen
  obtain ⟨k,eq⟩ := ready v seen.facts
  rw [eq]
  apply d.issue ok seen
  rintro out x _ ⟨r,hit,mode,slots,h,rfl⟩
  have called := next r hit (v := v.next out) _ _ _ _ _ _ x ok h
  rw [mode.width,show (v.next out).words = v.words.next out from rfl,Journal.respond eq out] at called
  exact called

/-- The frontier contains the obligations still open at one depth.
    Visiting it iteratively keeps the validation stack independent of
    the number of lanes copied between two source statements. -/
private structure Job where
  journal : Journal
  node : Node
  minimum : Nat

private abbrev Ready (w : Worker) (f : Scope → Computation α) (post : α → Endpoint) (job : Job) :=
  Delivers w f post job.minimum job.journal job.node

private abbrev Layer (valid : Job → Prop) (goal : Prop) := {more : List Job // (∀ x ∈ more, valid x) → goal}

private def attempt (w : Worker) (read : Reify f post) (stops : List Nat) (job : Job) :
    Result (Layer (Ready w f post) (Ready w f post job)) := do
  let ⟨j,x,minimum⟩ := job
  let boundary := match x.site with | .stop _ => true | .here pc => stops.contains pc
  if ok : minimum = 0 then
    if boundary then
      let h ← finish w read j x
      return ⟨[],fun _ => by subst minimum; exact h.down⟩
  match x with
  | ⟨.here pc,s⟩ =>
    if Interaction.atPC w.proc pc then
      let ⟨.pending n args,h⟩ ← read j s.facts | throw s!"no source request at PC {pc}"
      let d ← Interaction.explore w pc s n args
      let next := fun r => Job.mk (j.reply (r.map List.length)) (d.next r) (minimum-1)
      return ⟨d.modes.map next,fun done =>
        requested h d (fun r hr => done (next r) (List.mem_map.mpr ⟨r,hr,rfl⟩))⟩
    let m ← Move.read w.proc pc s
    let next := fun y => Job.mk j y (minimum-1)
    return ⟨m.children.map next,fun done => visit m (fun c hc => done (next c) (List.mem_map.mpr ⟨c,hc,rfl⟩))⟩
  | ⟨.stop _,_⟩ => throw "no step before a terminal exit"

private def expand (w : Worker) (read : Reify f post) (stops : List Nat) (job : Job) :
    Result (Layer (Ready w f post) (Ready w f post job)) :=
  match attempt w read stops job with
  | .ok out => .ok out
  | .error why =>
    match job.node.state.facts.impossible? with
    | none => .error why
    | some h => .ok ⟨[],fun _ {_} {_} _ _ _ _ _ _ _ _ hv => (h.down _ hv.facts).elim⟩

private def wave {valid : Job → Prop} (next : (j : Job) → Result (Layer valid (valid j)))
    (pending more : List Job) (resume : (∀ j ∈ pending, valid j) → (∀ j ∈ more, valid j) → goal) :
    Result (Layer valid goal) :=
  match pending with
  | [] => .ok ⟨more,resume (by simp)⟩
  | j::xs => do
    let ⟨out,h⟩ ← next j
    wave next xs (out++more) fun tail all =>
      resume (List.forall_mem_cons.mpr ⟨h (fun j hj => all j (List.mem_append_left _ hj)),tail⟩)
        (fun j hj => all j (List.mem_append_right _ hj))

private def frontier {valid : Job → Prop} (next : (j : Job) → Result (Layer valid (valid j)))
    (todo : List Job) (resume : (∀ j ∈ todo, valid j) → goal) (fuel : Nat) : Result (PLift goal) :=
  match todo, fuel with
  | [], _ => .ok ⟨resume (by simp)⟩
  | _::_,0 => .error "cycle before the next lexical boundary"
  | xs,k+1 => do
    let ⟨more,checked⟩ ← wave next xs [] (fun h _ => resume h)
    frontier next more checked k

def search (w : Worker) (read : Reify f post) (stops : List Nat) (fuel minimum : Nat) (j : Journal) (x : Node) :
    Result (PLift (Delivers w f post minimum j x)) :=
  frontier (expand w read stops) [⟨j,x,minimum⟩] (fun h => h _ (List.mem_cons_self ..)) (fuel+1)

end Vive.Compiler.Correspondence.Lexical
