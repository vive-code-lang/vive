-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Peeling.Required
import ViveProofs.Renderer.Control.Fragments

/-! Compare corresponding C blocks. A peeled latch takes the place
    of the ordinary backedge and its following header. After the
    second increment its recorded distance is zero. -/
namespace ViveProofs.Renderer.Peeling
open Vive.C.Scalar Vive.C.Scalar.Peeling
variable {p : Plan} {a : Address} {s : Store} {ops : Helpers} {f g : Fragment}

private theorem advance (changed : moved p.label (.transfer f) = moved id (.transfer g)) :
    g.exec a s ops = (f.exec a s ops).map (coord p).exit := by
  have eq : (coord p).body f = (Control.Layout.mapped id).body g := Block.transfer.inj changed
  have physical := Control.body (addr := a) (helpers := ops) (coord p) f s
  rw [eq,Control.body] at physical
  cases hit : g.exec a s ops <;> rw [hit] at physical <;> exact physical

private theorem transfers (eq : moved p.label (.transfer f) = moved id (.transfer g))
    (holds : ∀ e, f.exec a s ops = some e → Required p a e.label e.store) :
    Flow p a (f.exec a s ops) (g.exec a s ops) := by
  rw [advance eq]
  cases got : f.exec a s ops with
  | none => exact .missing
  | some e => exact .next (holds _ got)

private theorem gate (typed : Declared hot s) (valid : h.trip.Valid hot)
    (targets : p.label h.short = p.label h.ordinary) (left : p.need h.ordinary = none) (right : p.need h.done = none)
    (kept : p.need h.short = some (Band.first h.trip)) :
    Flow p hot.address ((Gate.body h).exec hot.address s ops)
      ((h.trip.check (p.label h.ordinary) (p.label h.done)).exec hot.address s ops) := by
  unfold Gate.body
  rcases measured (ops := ops) typed valid with missing | ⟨i,n,reads⟩
  · obtain ⟨left,right⟩ := unavailable (n := h.ordinary) (x := h.short) (d := h.done)
      (y := p.label h.ordinary) (z := p.label h.done) missing
    rw [left,right]
    exact .missing
  rw [outer reads,direct reads]
  by_cases active : i < n
  · simp only [if_pos active]
    by_cases many : n-i > 2
    · rw [if_pos many];exact .next (unrestricted left)
    rw [if_neg many,←targets]
    have good : Holds (Band.first h.trip) hot.address s := ⟨i,n,reads,by dsimp [Band.first]; omega,by dsimp [Band.first]; omega⟩
    exact .next (interval kept good)
  · simp only [if_neg active]
    exact .next (unrestricted right)

private theorem retest (count : Holds (Band.first t).next a s)
    (more : p.need pass = some (Band.second t)) (done : p.need stop = none) :
    Flow p a ((t.check pass stop).exec a s ops) ((t.check (p.label pass) (p.label stop)).exec a s ops) := by
  obtain ⟨i,n,measure,lo,hi⟩ := count
  change TripValue t a s i n at measure
  change n-i ≤ 1 at hi
  simp only [direct measure]
  by_cases active : i < n
  · rw [if_pos active,if_pos active]
    exact .next (interval more ⟨i,n,measure,by dsimp [Band.second]; omega,hi⟩)
  · rw [if_neg active,if_neg active]
    exact .next (unrestricted done)

private theorem finalLap (count : Holds (Band.second t).next a s) (done : p.need stop = none) :
    Flow p a ((goto_ stop).exec a s ops) ((t.check next (p.label stop)).exec a s ops) := by
  obtain ⟨i,n,reads,_,hi⟩ := count
  change TripValue t a s i n at reads
  change n-i ≤ 0 at hi
  rw [jump,direct reads,if_neg (show ¬i<n by omega)]
  exact .next (unrestricted done)

inductive Blocks (cold : Worker) (p : Plan) (a : Address) (s : Store) (ops : Helpers) : Block → Block → Prop where
  | ret : Blocks cold p a s ops (.ret b) (.ret b)
  | call (lends : Receipt p site a s) : Blocks cold p a s ops (.call site) (.call ((coord p).call site))
  | usual {f g : Fragment} (paired : Flow p a (f.exec a s ops) (g.exec a s ops)) : Blocks cold p a s ops (.transfer f) (.transfer g)
  | peel {f g : Fragment} (next : cold.fetch head = some (.transfer g)) (paired : Flow p a (f.exec a s ops) (g.exec a s ops)) :
      Blocks cold p a s ops (.transfer f) (.transfer (goto_ head))

private theorem stable (same : p.Same a pc src dst) (live : Required p a pc s) :
    Blocks cold p a s ops src dst := by
  obtain ⟨eq,keep⟩ := same
  cases src <;> cases dst <;> try contradiction
  case ret.ret =>
    cases Block.ret.inj eq
    exact .ret
  case call.call site other =>
    have route : (coord p).call site = other := Block.call.inj eq
    cases route
    exact .call (lends keep live)
  case transfer.transfer =>
    exact .usual (transfers eq (fun _ ran => reaches keep live ran))

theorem blocks (valid : Rule hot cold p pc src dst) (typed : Declared hot s) (live : Required p hot.address pc s) :
    Blocks cold p hot.address s ops src dst := by
  cases valid with
  | same h => exact stable h live
  | bump h =>
    obtain ⟨at_,lo,diff,rfl,rfl,next⟩ := h
    apply Blocks.usual
    apply transfers rfl
    intro e ran
    obtain ⟨hit,range⟩ := bumped (live _ at_) lo diff ran
    rw [hit]
    exact interval next range
  | enter h =>
    obtain ⟨bounds,rfl,rfl,same,ordinary,done,short⟩ := h
    exact .usual (gate typed bounds same ordinary done short)
  | again h =>
    obtain ⟨at_,rfl,rfl,hit,more,done⟩ := h
    exact .peel hit (retest (live _ at_) more done)
  | done h =>
    obtain ⟨at_,rfl,rfl,hit,done⟩ := h
    exact .peel hit (finalLap (live _ at_) done)

end ViveProofs.Renderer.Peeling
