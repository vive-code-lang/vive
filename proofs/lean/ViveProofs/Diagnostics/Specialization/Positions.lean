-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Specialization.Image
import ViveProofs.Diagnostics.Specialization.Requests

/-! VC-018. Locations of every concrete worker after selection, key synthesis, rechecking and pruning. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

open KeyLower
open Signatures (Retains Position OriginSite)

structure Build (g : Checked) (root : String) where
  instances : List ProcInstance
  chosen : concreteInstances g root = .ok instances
  check : Sites.Recheck g root instances

/-- A specialized PC can cite a supplied header or row, the two
    shared slice primitives, a selected library template, or the
    symbol and source ordinal of a requested synthetic key body. -/
inductive Point (input : Program) (g : Checked) (root loc : String) : Prop where
  | source (origin : OriginSite input.procs loc)
  | template (b : Build g root) (used : b.check.keys ≠ []) (worker : w ∈ b.check.image.program.procs)
      (parsed : Vive.Frontend.fromFiles KeySources.files = .ok ds) (decl : d ∈ ds.program.procs)
      (kept : Retains d w) (site : Position w loc)
  | direct (b : Build g root) (which : req ∈ b.check.keys) (worker : w ∈ b.check.image.program.procs)
      (derived : KeySources.Direct (b.check.image.keyName req.1 req.2) w) (site : Position w loc)

theorem Point.keyless (site : Point p g root loc) (absent : ¬Nonempty (Dependency g root)) :
    OriginSite p.procs loc := by
  cases site with
  | source from_ => exact from_
  | template b used => exact (absent (required b.chosen used)).elim
  | direct b need => exact (absent (required b.chosen (List.ne_nil_of_mem need))).elim

/-- The exact path/ordinal for a direct key operation. -/
theorem direct_location (h : KeySources.Direct name w) (site : Position w loc) :
    loc = name ∨ ∃ (pc : Nat) (words : List String), w.body[pc]? = some (KeySources.issue name pc words) ∧
      KeySources.allowed words ∧ loc = s!"{name}:{pc+1}" := by
  rcases site with eq|⟨i,row,hit,rfl⟩
  · exact .inl (eq.trans h.header)
  obtain ⟨words,op,rfl⟩ := h.atPC i row hit
  exact .inr ⟨i,words,hit,op,rfl⟩

private theorem attached {o : Admission.Origin} (input : o.Produces p concrete excluded g) (b : Build g root)
    (src : OriginSite b.check.image.program.procs loc) : Point p g root loc := by
  cases src with
  | exchange => exact .source .exchange
  | swap => exact .source .swap
  | original q mem pos =>
    cases producer input b.check.built mem with
    | copy kept => exact .source (by simpa using kept.site pos)
    | template used read parent shape => exact .template b used mem read parent shape pos
    | direct need shape => exact .direct b need mem shape pos

structure Recorded (p : Program) (original : Checked) (root : String) (worker : CheckedProc) : Prop where
  width : worker.code.size ≤ worker.decl.body.size
  site : ∀ {loc}, Position worker.decl loc → Point p original root loc

theorem Recorded.pc {i : Nat} (h : Recorded p original root worker) (found : worker.code[i]? = some op) :
    ∃ row, worker.decl.body[i]? = some row ∧ Point p original root row.location := by
  have valid := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp found).1 h.width
  exact ⟨_,getElem?_pos worker.decl.body i valid,h.site (.row (Array.getElem_mem valid))⟩

theorem Recorded.copy (h : Recorded p g root q) (size : out.code.size = q.code.size)
    (body : out.decl.body = q.decl.body) (header : out.decl.location = q.decl.location) :
    Recorded p g root out := by
  refine ⟨by rw [size,body]; exact h.width,fun src => h.site ?_⟩
  simpa only [Position,header,body] using src

private theorem width {o : Admission.Origin} (input : o.Produces p concrete excluded g) (mem : q ∈ g.procs) :
    q.code.size ≤ q.decl.body.size := by
  by_cases valid : q.decl.body.size < q.code.size
  · obtain ⟨_,_,_,_,_,hit,_⟩ := Sites.issued input mem (getElem?_pos q.code _ valid)
    simp at hit
  omega

theorem initial {o : Admission.Origin} (input : o.Produces p concrete excluded g) (mem : q ∈ g.procs) :
    Recorded p g root q :=
  ⟨width input mem,fun site => .source (by simpa using (Signatures.issued input mem).site site)⟩

theorem after {o : Admission.Origin} (input : o.Produces p concrete excluded g) (b : Build g root)
    (restored : Sites.Retains b.check.graph.procs qs) (mem : q ∈ qs) : Recorded p g root q := by
  obtain ⟨_,checked⟩ := b.check.image.recheck_bodies b.check.accepted
  obtain ⟨s,found,same⟩ := restored _ mem
  have info : Recorded p g root s :=
    ⟨width checked found,fun pos => attached input b (by simpa using (Signatures.issued checked found).site pos)⟩
  exact info.copy (by rw [same.code]) same.body same.header.2.2

theorem lowered (checked : check p = .ok g) (selected : lowerKeys g root = .ok out) (member : q ∈ out.procs) :
    Recorded p g root q := by
  obtain ⟨o,accepted⟩ := check_bodies checked
  obtain ⟨all,chosen,s,restored⟩ := Sites.keys selected
  exact after accepted ⟨all,chosen,s⟩ restored member

theorem reachableNamed (checked : check p = .ok g) (selected : g.reachableNamed root = .ok (graph,names))
    (member : q ∈ graph.procs) : Recorded p g root q := by
  obtain ⟨o,accepted⟩ := check_bodies checked
  obtain ⟨all,chosen,done⟩ := Result.bind_ok selected
  obtain ⟨maybe,reuse,done⟩ := Result.bind_ok done
  cases maybe with
  | some original =>
    cases done
    exact initial accepted ((sourceGraph_workers reuse).2.2 _ member).1
  | none =>
    obtain ⟨recheck,_,restored⟩ := Sites.instances done
    exact after accepted ⟨all,chosen,recheck⟩ restored member

end ViveProofs.Diagnostics.Specialization
