-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Interaction
import Vive.Compiler.Correspondence.Lexical.Prediction
import Vive.Compiler.Correspondence.Lexical.Suspension
import Vive.Compiler.Correspondence.Lexical.Unfolding

/-! A symbolic obligation inside a generated procedure retains the
    caller's lexical computation. Launch replies and worker results
    advance that computation through every suspended frame. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
open Region.Reference (World activation Local)

def Endpoint.presence (w : Worker) (roots : Roots) (out : Endpoint) (world : World σ) (x : Region.Reference.State σ) :=
  ∃ site slots, w.ports.hold roots slots ∧ out.holds w site slots ∧ x = site.pack w.proc slots world

def Delivers (w : Worker) (f : Scope → Computation α) (post : α → Endpoint) (cost : Nat) (j : Journal) (x : Node) :=
  ∀ {v slots} (σ : Type) p policy (oracle : Provider.Oracle σ) calls meaning {probe : SmallStep.Probe σ} world,
    Agreement w.imports p policy oracle calls meaning (Valuation.roots v) probe → x.state.Valid v slots w.proc.decl.slots.length →
    Follows (activation p policy oracle calls) meaning (w.imports.Allows (Valuation.roots v)) probe.focus (j.resume f v) world (x.site.pack w.proc slots world)
      (fun a => (post a).presence w v.roots) cost


namespace Nested

def Attains (w : Worker) (f : Scope → Computation α) (post : α → Endpoint) (cost : Nat) (j : Journal) (x : Point) :=
  ∀ {v frames slots} (σ : Type) p policy (oracle : Provider.Oracle σ) calls meaning {probe : SmallStep.Probe σ} world,
    Held w.proc v x.frames x.proc frames →
    Agreement w.imports p policy oracle calls meaning (Valuation.roots v) probe → x.node.state.Valid v slots x.proc.decl.slots.length →
    Across (activation p policy oracle calls) meaning (w.imports.Allows (Valuation.roots v)) probe.focus frames (j.resume f v) world (x.node.site.pack x.proc slots world)
      (fun a => (post a).presence w v.roots) cost

variable {w : Worker} {j : Journal} {f : Scope → Computation α} {post : α → Endpoint} {frames : Frames}

theorem Attains.initial (r : Attains w f post cost j (.root w.proc x)) : Delivers w f post cost j x := by
  intro v slots σ p policy oracle calls meaning probe world agree valid
  exact (Across.root rfl).mp (r _ _ _ _ _ _ _ .root agree valid)

theorem Attains.end_ (h : Delivers w f post cost j x) : Attains w f post cost j ⟨[],q,x⟩ := by
  intro v ks slots σ p policy oracle calls meaning probe world stack agree valid
  cases stack
  exact (Across.root rfl).mpr (h _ _ _ _ _ _ _ agree valid)

theorem visit (m : Move q pc s)
    (next : ∀ t ∈ m.children, Attains w f post (cost-tick frames) j ⟨frames,q,t⟩) :
    Attains w f post cost j ⟨frames,q,.here pc s⟩ := by
  intro v ks slots σ p policy oracle calls meaning probe world stack ok seen
  obtain ⟨c,mem,t,after_,exec⟩ := m.valid seen
  have ran := exec p policy world.1
  apply Across.advance (y := c.site.pack q t world)
  · exact SmallStep.quiet ran c.site.zero
  · exact fun h => h
  · exact Local.direct (.ordinary ran) c.site.zero
  · intro z r; exact (Local.unique ran c.site.zero r).2
  · rw [←stack.tick]; exact next c mem _ _ _ _ _ _ _ stack ok after_

theorem request (ready : Expected j f post s.facts (.pending n args)) (d : Interaction {w with proc := q} pc s n args)
    (next : ∀ r ∈ d.modes, Attains w f post (cost-tick frames) (j.reply (r.map List.length)) (.next frames q d.next r)) :
    Attains w f post cost j ⟨frames,q,.here pc s⟩ := by
  intro v ks slots σ p policy oracle calls meaning probe world stack ok seen
  obtain ⟨k,eq⟩ := ready v seen.facts
  rw [eq]
  have offer : Follows (activation p policy oracle calls) meaning (w.imports.Allows (Valuation.roots v)) probe.focus (.ask n (Terms.eval v args) .done)
      world ((Site.here pc).pack q slots world) (receipt q d.modes d.next v) 1 :=
    d.issue (k := .done) (cost := 1) ok seen (fun h => .done h)
  refine Across.ask (k := k) rfl offer ?_
  rintro out x _ ⟨r,hit,mode,slots,h,rfl⟩
  have called := next r hit (v := v.next out) _ _ _ _ _ _ x (stack.next mode) ok h
  rw [mode.width,show (v.next out).words = v.words.next out from rfl,Journal.respond eq out] at called
  rw [←stack.tick]; exact called

theorem push (a : Waiting) (site : a.parent.code[a.pc]? = some (.step (.call name ty a.args a.windows) a.yes a.no))
    (known : w.imports.routes name = some a.child) (scope : Windows.shapes a.windows a.args.length)
    (selected : FrameTransfer.Selection a.state a.args a.windows)
    (h : Attains w f post (cost-tick frames) j (.top frames a (selected.enter a.child))) :
    Attains w f post cost j ⟨frames,a.parent,.here a.pc a.state⟩ := by
  intro v ks slots σ p policy oracle calls meaning probe world stack ok seen
  let call := Machine.Frame.mk a.parent a.pc slots
  obtain ⟨_,_,pre,child⟩ := selected.prepared a.ready scope seen
  refine Across.enter (f := call) (q := a.child) (w := world) site pre (ok.routes known)
    ((SmallStep.raised_here (f := call) site pre).trans (ok.signals.routes known)) ?_
  rw [←stack.tick]
  exact h _ _ _ _ _ _ _ (.push a stack seen (FrameTransfer.recovery pre)) ok child

theorem pop (a : Waiting)
    (h : Attains w f post cost j ⟨frames,a.parent,a.restore flag s⟩) :
    Attains w f post cost j ⟨a::frames,q,⟨.stop flag,s⟩⟩ := by
  intro v ks slots σ p policy oracle calls meaning probe world stack ok seen
  cases stack with
  | push _ prior saved back =>
    refine Across.resume (out := .returned flag slots) (w := world) ?_
    exact h _ _ _ _ _ _ _ prior ok (FrameTransfer.resumed a.ready saved (FrameTransfer.recovered a.ready back saved seen))

end Nested

end Vive.Compiler.Correspondence.Lexical
