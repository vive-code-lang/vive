import Vive.Frontend.Model
import Vive.LinkProgram

/-! The executable theorem here describes a host that supplies both FIFO ends. -/
namespace Vive.LinkFrontend

open Frontend
open LinkProgram (Ctx Op Cut Local Shared Event)

abbrev Checked := Compiled LinkProgram.rules

private def closed (t : Ctx) : Prop := System.Kind.owner ∉ t.1 ∧ t.2 = {}

structure Executable (p : Checked) where
  mainId : Nat
  decl : Language.Proc Ctx Op Cut
  lookup : p.core[mainId]? = some decl
  vacant : decl.entry.1 = List.replicate decl.entry.1.length .vacant
  granted : decl.entry.2 = .both
  terminal : ∀ b, closed (Language.pick decl.exits b)

private def init (n : Nat) : Local := (System.initial n, {owned := .both})
private def emptyQueue : Shared := ((), {})

private theorem initRep {p : Checked} (e : Executable p) :
    (LinkProgram.model 1).rep (List.range e.decl.entry.1.length,Channel.Rights.both)
      e.decl.entry (init e.decl.entry.1.length) emptyQueue := by
  constructor
  · have initOk := System.initial_rep e.decl.entry.1.length
    rw [← e.vacant] at initOk
    exact initOk
  · change Channel.Fits .word .both e.decl.entry.2 {owned := .both} {}
    rw [e.granted]
    exact ⟨rfl, fun _ h => h, fun _ _ => rfl, by simp⟩

/-- The bank has a receipt for every issued identity once its return type
    contains no heap owner. -/
private theorem receipts {d : List Nat} {t : System.Ctx} {rows : System.State}
    (rep : System.Rep d t rows) (empty : System.Kind.owner ∉ t) :
    ∀ r ∈ rows, r.receipts.Perm (List.range r.next) := by
  intro r member
  have hk : r.val.kind ∈ t := by
    rw [← rep.typed]
    exact List.mem_map_of_mem (f := System.Val.kind ∘ System.Row.val) member
  have h := rep.accounted r member
  cases hv : r.val with
  | vacant | word => simpa [System.Accounted, hv, System.Val.liveEpochs] using h
  | owner epoch cells => exact False.elim (empty (by simpa [hv, System.Val.kind] using hk))

/-- The theorem runs the parser's actual instruction image. Every finite
    schedule has a non-faulting prefix. If main returns, each issued identity
    has its receipt, both endpoints are closed, and the FIFO is drained. -/
theorem executable_safe {p : Checked} (e : Executable p) (turns : List (Language.Turn Event)) :
    ∃ m g, Language.run (LinkProgram.runtime 1) p.image
      (.active e.mainId 0 (init e.decl.entry.1.length)) emptyQueue turns = some (m,g) ∧
      Channel.Valid .word 1 g.2 ∧ ∀ b x, m.result? = some (b,x) →
        (∀ r ∈ x.1, r.receipts.Perm (List.range r.next)) ∧ g.2.ends = {} ∧ g.2.pending = [] := by
  obtain ⟨m,g,ran,_,world,ret⟩ := Language.checked_run (LinkProgram.laws 1) p.admitted
    e.lookup (initRep e) (show (LinkProgram.model 1).world emptyQueue from
      ⟨True.intro, Channel.initial_valid _ _⟩) turns
  refine ⟨m,g,p.sameInstructions ▸ ran,world.2, ?_⟩
  intro b x out
  have fit := ret b x out
  obtain ⟨noOwner, noEnds⟩ := e.terminal b
  have ch := fit.2
  have tx := ch.link .tx rfl
  have rx := ch.link .rx rfl
  rw [noEnds] at tx rx
  have closedEnds : g.2.ends = {} := by
    cases ends : g.2.ends with
    | mk a z =>
      simp [ends, Channel.Rights.has] at tx rx
      simp [tx,rx]
  exact ⟨receipts fit.1 noOwner, closedEnds, world.2.drained rx⟩

end Vive.LinkFrontend
