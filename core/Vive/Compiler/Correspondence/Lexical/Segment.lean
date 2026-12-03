-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Dispatch
import Vive.Compiler.Correspondence.Lexical.Prediction

/-! Check a segment of the physical worker up to its next lexical
    boundary. Silent instructions update facts and places. A call
    requires an independently predicted request at the same point. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
open Region.Reference (World activation Local)

def Endpoint.presence (w : Worker) (out : Endpoint) (world : World σ) (x : Region.Reference.State σ) :=
  ∃ site slots, out.holds w site slots ∧ x = site.pack w.proc slots world

def Delivers (w : Worker) (f : Scope → Computation α) (post : α → Endpoint) (cost : Nat) (j : Journal) (x : Node) :=
  ∀ {v slots} (σ : Type) p policy (oracle : Provider.Oracle σ) calls meaning world,
    Agreement w.imports p policy oracle calls meaning → x.state.Valid v slots w.proc.decl.slots.length →
    Follows (activation p policy oracle calls) meaning (j.resume f v) world (x.site.pack w.proc slots world)
      (fun a => (post a).presence w) cost

variable {w : Worker} {j : Journal} {x : Node} {f : Scope → Computation α} {post : α → Endpoint}

private def finish (w : Worker) (reify : Reify f post) (j : Journal) (x : Node) :
    Result (PLift (Delivers w f post 0 j x)) := do
  let ⟨.done end_,h⟩ ← reify j x.state.facts | throw "unanswered request at boundary"
  let out ← end_.check w x
  return ⟨by
    intro v slots σ p policy oracle calls meaning world _ valid
    obtain ⟨a,eq,post⟩ := h v valid.facts
    rw [eq]
    apply Follows.done
    exact ⟨x.site,slots,post ▸ out.down valid,rfl⟩⟩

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

private theorem requested (ready : Expected j f post s.facts (.pending n args)) (d : Dispatch w pc s n args)
    (next : ∀ b, Delivers w f post (cost-1) (j.reply b) (d.next b)) :
    Delivers w f post cost j (.here pc s) := by
  intro v slots σ p policy oracle calls meaning world ok seen
  obtain ⟨k,eq⟩ := ready v seen.facts
  rw [eq]
  apply d.issue ok seen
  rintro out x _ ⟨slots,h,rfl⟩
  have called := next out.isSome _ _ _ _ _ _ x ok h
  rwa [Journal.respond eq out] at called

private def calling (q : CheckedProc) (pc : Nat) :=
  q.code[pc]? matches some (.step (.call ..) ..)

def search (w : Worker) (read : Reify f post) (stops : List Nat) (fuel minimum : Nat) (j : Journal) (x : Node) :
    Result (PLift (Delivers w f post minimum j x)) := do
  let boundary := match x.site with | .stop _ => true | .here pc => stops.contains pc
  if ok : minimum = 0 then
    if boundary then
      let h ← finish w read j x
      return ⟨ok ▸ h.down⟩
  match fuel, x with
  | 0, _ => throw "cycle before the next lexical boundary"
  | k+1, ⟨.here pc,s⟩ =>
    if calling w.proc pc then
      let ⟨.pending n args,h⟩ ← read j s.facts | throw s!"no source request at PC {pc}"
      let d ← Dispatch.read w pc s n args
      let y ← search w read stops k (minimum-1) (j.reply true) (d.next true)
      let z ← search w read stops k (minimum-1) (j.reply false) (d.next false)
      return ⟨requested h d (fun b => Bool.casesOn b z.down y.down)⟩
    let m ← Move.read w.proc pc s
    let all ← verifyAll (search w read stops k (minimum-1) j) m.children
    return ⟨visit m all.down⟩
  | _, ⟨.stop _,_⟩ => throw "no step before a terminal exit"

end Vive.Compiler.Correspondence.Lexical
