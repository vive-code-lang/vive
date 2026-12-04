-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Points
import Vive.Compiler.Correspondence.Lexical.Carriage

/-! Check a segment of the physical worker up to its next lexical
    boundary. Silent instructions update facts and places. A call
    requires an independently predicted request at the same point. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
open Region.Reference (World activation Local)

variable {w : Worker} {j : Journal} {x : Node} {f : Scope → Computation α} {post : α → Endpoint}

private def finish (w : Worker) (reify : Reify f post) (j : Journal) (x : Node) :
    Result (PLift (Delivers w f post 0 j x)) := do
  let ⟨.done end_,h⟩ ← reify j x.state.facts | throw "unanswered request at boundary"
  let ports ← x.state.checkPorts w.ports
  let out ← end_.check w x
  return ⟨by
    intro v slots σ p policy oracle calls meaning probe world _ valid
    obtain ⟨a,eq,post⟩ := h v valid.facts
    rw [eq]
    apply Follows.done
    exact ⟨x.site,slots,ports.down valid,post ▸ out.down valid,rfl⟩⟩

/-- The frontier contains the obligations still open at one depth.
    Visiting it iteratively keeps the validation stack independent of
    the number of lanes copied between two source statements. -/
private structure Job where
  journal : Journal
  point : Nested.Point
  minimum : Nat

private abbrev Ready (w : Worker) (f : Scope → Computation α) (post : α → Endpoint) (job : Job) :=
  Nested.Attains w f post job.minimum job.journal job.point

private abbrev Layer (valid : Job → Prop) (goal : Prop) := {more : List Job // (∀ x ∈ more, valid x) → goal}

private def moved (m : Move q pc s) (j : Journal) (frames : Nested.Frames) (minimum : Nat) :
    Layer (Ready w f post) (Ready w f post ⟨j,⟨frames,q,.here pc s⟩,minimum⟩) :=
  let next := fun y => Job.mk j ⟨frames,q,y⟩ (minimum-Nested.tick frames)
  ⟨m.children.map next,fun done => Nested.visit m (fun c hc => done (next c) (List.mem_map.mpr ⟨c,hc,rfl⟩))⟩

private def attempt (w : Worker) (read : Reify f post) (stops : List Nat) (job : Job) :
    Result (Layer (Ready w f post) (Ready w f post job)) := do
  let ⟨j,⟨frames,q,x⟩,minimum⟩ := job
  let boundary := match x.site with | .stop _ => true | .here pc => stops.contains pc
  if zero : minimum = 0 ∧ frames.isEmpty then
    if boundary then
      let h ← finish w read j x
      return ⟨[],fun _ => by
        obtain ⟨rfl,empty⟩ := zero
        have : frames = [] := List.isEmpty_iff.mp empty
        subst frames
        intro v fs slots σ p policy oracle c m probe world stack a valid
        exact Nested.Attains.end_ (q := q) h.down σ p policy oracle c m world stack a valid⟩
  let rest := minimum - Nested.tick frames
  match x with
  | ⟨.here pc,s⟩ =>
    if let some ⟨.step (.call name _ args windows) yes no,loc⟩ := q.code[pc]?.attach then
      if let some ⟨child,known⟩ := (w.imports.routes name).attach then
        if ready : FrameTransfer.ready q.decl.slots.length child args then
          if scope : Windows.shapes windows args.length then
            let selected ← FrameTransfer.select s args windows scope.1
            let a : Nested.Waiting := ⟨q,child,pc,args,windows,yes,no,s,ready⟩
            let next := Job.mk j (.top frames a (selected.enter child)) rest
            return ⟨[next],fun done => Nested.push a loc known scope selected (done next (List.mem_cons_self ..))⟩
        throw s!"could not prepare adapter '{name}'"
    if Interaction.atPC q pc w.imports.denials then
      let ⟨.pending n args,h⟩ ← read j s.facts | throw s!"no source request at PC {pc}"
      if let some ⟨.step (.len ..) ..,site⟩ := q.code[pc]?.attach then
        unless n matches .access _ .length | .access _ (.within .length) do
          let step ← Subregion.reload site s
          return moved step j frames minimum
      let d ← Interaction.read {w with proc := q} pc s n args
      let next := fun r => Job.mk (j.reply (r.map List.length)) (.next frames q d.next r) rest
      return ⟨d.modes.map next,fun done =>
        Nested.request h d (fun r hr => done (next r) (List.mem_map.mpr ⟨r,hr,rfl⟩))⟩
    let bounds := if q.code[pc]? matches some (.step (.openSpan ..) ..) then
        match read j s.facts with | .ok ⟨.pending _ ts,_⟩ => ts | _ => []
      else []
    let m ← Move.through q pc s bounds
    return moved m j frames minimum
  | ⟨.stop flag,t⟩ =>
    match frames with
    | [] => throw "no step before a terminal exit"
    | a::tail =>
      let next := Job.mk j ⟨tail,a.parent,a.restore flag t⟩ minimum
      return ⟨[next],fun done => Nested.pop a (done next (List.mem_cons_self ..))⟩

private def expand (w : Worker) (read : Reify f post) (stops : List Nat) (job : Job) :
    Result (Layer (Ready w f post) (Ready w f post job)) :=
  match attempt w read stops job with
  | .ok out => .ok out
  | .error why =>
    match job.point.node.state.facts.impossible? with
    | none => .error why
    | some h => .ok ⟨[],fun _ {_} {_} {_} _ _ _ _ _ _ _ _ _ _ hv => (h.down _ hv.facts).elim⟩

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
  frontier (expand w read stops) [⟨j,.root w.proc x,minimum⟩]
    (fun h => Nested.Attains.initial (h _ (List.mem_cons_self ..))) ((fuel+1)*(w.imports.region+1))

end Vive.Compiler.Correspondence.Lexical
