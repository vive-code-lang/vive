-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Workers.Storage
import ViveProofs.Typing.Refinement

/-! Definite initialization through Core frame typing. -/

namespace ViveProofs.Renderer.Workers
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar
open ScalarC.Workers (binding)
variable {q : CheckedProc} {w : Worker} {addr : Address} {store : Store} {slots : Slots}
variable {graph : Checked} {root : String} {notes : Typing.Notes} {i pc : Nat}

def Present (slots : Slots) (i : Nat) := ∃ v, slots[i]? = some (some v)

/-- Definite initialization for logical positions within this frame.
    A read establishes the bound through its matched C declaration. -/
def Supplied (held : Typing.Frame) (slots : Slots) :=
  ∀ i, Typing.Holds held i true → i < slots.size → Present slots i

theorem Supplied.fits (ready : Supplied a slots) (fit : Typing.Fits g a b) : Supplied b slots :=
  fun i held => ready i (ViveProofs.Typing.holds_of_fits fit held)

theorem Supplied.write (h : Supplied held slots) :
    Supplied (held.setIfInBounds i state) (slots.set! i (some v)) := by
  intro j new range
  have inside : j < slots.size := by simpa using range
  by_cases same : i = j
  · subst j
    exact ⟨v,by simp [Array.set!_eq_setIfInBounds,inside]⟩
  · have old : Typing.Holds held j true := by
      simpa [Typing.Holds,Array.getElem?_setIfInBounds_ne same] using new
    simpa [Present,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne same] using h j old inside

theorem Supplied.clear (h : Supplied held slots) :
    Supplied (held.setIfInBounds i .vacant) (slots.set! i none) := by
  intro j new range
  have inside : j < slots.size := by simpa using range
  by_cases same : i = j
  · subst j
    obtain ⟨v,found,occ⟩ := new
    have inside : i < held.size := by simpa using (Array.getElem?_eq_some_iff.mp found).1
    simp [inside] at found
    cases found
    contradiction
  · have old : Typing.Holds held j true := by
      simpa [Typing.Holds,Array.getElem?_setIfInBounds_ne same] using new
    simpa [Present,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne same] using h j old inside

theorem Supplied.replace (h : Supplied held slots) :
    Supplied held (slots.set! i (some v)) := by
  intro j need range
  have inside : j < slots.size := by simpa using range
  by_cases output : i = j
  · subst j
    exact ⟨v,by simp [Array.set!_eq_setIfInBounds,inside]⟩
  · simpa [Present,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne output] using h j need inside

def environment (graph : Checked) (q : CheckedProc) (notes : Typing.Notes) := Typing.env graph q.decl notes.plan

def point (notes : Typing.Notes) (q : CheckedProc) (pc : Nat) := (notes.point q.decl.name pc).getD default

structure Ready (graph : Checked) (root : String) (notes : Typing.Notes) (q : CheckedProc) (pc : Nat) (slots : Slots) : Prop where
  reached : Typing.Reached graph root notes q pc
  supplied : Supplied (point notes q pc).frame slots

theorem Ready.entry (typed : Typing.WellTyped graph root notes) (path : Typing.Reached graph root notes q 0)
    (args : Supplied (Typing.entry (environment graph q notes)) slots) :
    Ready graph root notes q 0 slots := by
  obtain ⟨mem,body,_⟩ := Typing.reachable_typed typed path
  have ok := (typed.atProc _ mem).2
  simp only [body,if_true] at ok
  obtain ⟨s,found,fit,_⟩ := ok.2.1
  change notes.point q.decl.name 0 = some s at found
  refine ⟨path,?_⟩
  simp only [point,found,Option.getD_some]
  exact args.fits fit

theorem Ready.start (typed : Typing.WellTyped graph root notes) (here : graph.findProc? root = some q)
    (args : Supplied (Typing.entry (environment graph q notes)) slots) :
    Ready graph root notes q 0 slots :=
  Ready.entry typed (.enter here) args

theorem Ready.localRule (typed : Typing.WellTyped graph root notes) (here : Ready graph root notes q pc slots)
    (site : q.code[pc]? = some ins) :
    Typing.Local (environment graph q notes) (point notes q pc) ins := by
  obtain ⟨_,_,_,_,found,_,_,hit,_,loc,_⟩ := Typing.reachable_typed typed here.reached
  cases Option.some.inj (site.symm.trans hit)
  simp only [point,found,Option.getD_some]
  exact loc

theorem Ready.next (typed : Typing.WellTyped graph root notes) (here : Ready graph root notes q pc slots)
    (site : q.code[pc]? = some ins)
    (edge : Typing.Next (environment graph q notes) pc (point notes q pc) ins dstPC t)
    (post : Supplied t.frame out) : Ready graph root notes q dstPC out := by
  refine ⟨.next here.reached site edge,?_⟩
  obtain ⟨_,_,_,_,found,_,_,hit,_,_,flow⟩ := Typing.reachable_typed typed here.reached
  cases Option.some.inj (site.symm.trans hit)
  simp only [point,found,Option.getD_some] at edge
  obtain ⟨_,_,after,fit,_⟩ := flow _ _ edge
  change notes.point q.decl.name dstPC = some _ at after
  simp only [point,after,Option.getD_some]
  exact post.fits fit

theorem Ready.reads (typed : Typing.WellTyped graph root notes) (here : Ready graph root notes q pc slots)
    (hit : q.code[pc]? = some (.step op y n)) : Typing.Reads (environment graph q notes)
        (Typing.retire (environment graph q notes) (point notes q pc).frame op) op := by
  cases here.localRule typed hit with | step _ reads => exact reads

theorem Present.live (h : Present slots i) : ∃ v, liveAt slots i = .ok v := by
  obtain ⟨v,get⟩ := h
  exact ⟨v,by simp [liveAt,get]⟩

theorem Aligned.readable (h : Aligned w addr store slots) (var : binding w i = some v) (live : Present slots i) :
    ∃ word, readInteger slots (.reg i) = .ok word := by
  obtain ⟨value,read⟩ := live
  obtain ⟨n,_,_,raw',_⟩ := h.read var read
  refine ⟨intWord n,?_⟩
  simp only [readInteger,liveAt,read,Option.join,bind,Except.bind]
  cases value <;> simp [raw] at raw'
  all_goals simpa [pure,Except.pure] using raw'

theorem Aligned.boundOfType (h : Aligned w addr store slots) (var : ScalarC.Workers.HasType w i ty) :
    i < slots.size := by
  obtain ⟨_,found,_⟩ := Option.map_eq_some'.mp var
  exact h.bound found

theorem Aligned.readableArg (h : Aligned w addr store slots) (typed : ScalarC.Workers.ArgType w r x)
    (present : ∀ i, x = .reg i → i < slots.size → Present slots i) : ∃ w, readInteger slots x = .ok w := by
  cases x with
  | lit n => exact ⟨n,rfl⟩
  | reg i =>
    obtain ⟨_,var,_⟩ := Option.map_eq_some'.mp typed
    exact h.readable var (present i rfl (h.bound var))

def Prepared (graph : Checked) (root : String) (notes : Typing.Notes) : Next → Prop
  | .next f .. => Ready graph root notes f.proc f.pc f.slots
  | .stop .. => True

abbrev Progress (graph : Checked) (root : String) (notes : Typing.Notes)
    (policy : RunPolicy) (q : CheckedProc) (pc : Nat) (slots : Slots) (m : Memory) :=
  ∃ out, advance graph policy ⟨q,pc,slots⟩ [] m = .ok out ∧ Prepared graph root notes out

end ViveProofs.Renderer.Workers
