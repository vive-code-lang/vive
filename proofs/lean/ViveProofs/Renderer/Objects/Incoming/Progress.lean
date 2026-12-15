-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Incoming.Transfer
import Vive.Core.Native.ObjectC.Incoming.Image
import Vive.Core.Native.ObjectC.Partition.Transfer
import ViveProofs.Renderer.Objects.Group.Access
import ViveProofs.Renderer.Objects.Progress
import ViveProofs.Renderer.Objects.Locals.Progress

namespace ViveProofs.Renderer.Objects.Incoming
open Vive Core Reference Native ObjectC.Incoming
open C.Objects.Machine (Status Block)
open Interleaving (Confined)
variable {p : Checked} {u : C.TranslationUnit} {im : Image p root sym u}

private theorem notCall (at_ : At p q pc ctx reg (.step (.call nm ts xs ws) y n) b) : False := by
  cases at_ with
  | atom _ impossible => contradiction
  | local_ valid => cases valid

private theorem single (im : Image p root sym u) (here : Core.Typing.Reached p root notes q pc) : q = im.proc := by
  induction here with
  | enter found => exact Option.some.inj (found.symm.trans im.named)
  | next _ _ _ ih => exact ih
  | callback _ site _ _ _ _ ih | call _ site _ _ ih =>
    rw [ih] at site
    obtain ⟨_,_,at_⟩ := im.site site
    exact (notCall at_).elim

theorem dispatch (im : Image p root sym u) : Typed.Dispatch p root notes := by
  constructor
  intro q pc nm ts ids ws y n callee reach site
  rw [single im reach.reached] at site
  obtain ⟨_,_,at_⟩ := im.site site
  exact (notCall at_).elim

private theorem localActive (im : Image p root sym u) (ready : Objects.Locals.Ordinary op)
    (typed : Core.Typing.WellTyped p root notes) (h : Typed.Active p root notes policy im.proc input pc slots)
    (ins : im.proc.code[pc]? = some (.step op y n)) :
    ∃ effect, runOp policy slots m op = .ok effect ∧
      Typed.Active p root notes policy im.proc input (if effect.ok then y else n) effect.slots := by
  obtain ⟨types,reads⟩ := Typed.local_operands typed h.position.reached ins
  have sig := (typed.atProc _ (List.mem_of_find?_eq_some (Checked.findProc?_eq _ _ ▸ im.named))).1.1
  have st := h.physical.retire op
  obtain ⟨effect,run⟩ := st.runs (policy := policy) im.records.1 sig types reads ready.enabled (ready.text _ _)
  have ok := st.step im.records.1 im.records.2 types reads (ready.backing _ _ _) run
  exact ⟨effect,run,h.op typed (dispatch im) ins run ok⟩

def Frame (im : Image p root sym u) (notes : Core.Typing.Notes) (policy : RunPolicy) (protect : Interleaving.Addresses)
    (base : C.Objects.Machine.Bases) (start : Slots) (pc : Nat) (s : Slots) (c : ObjectC.Machine.Cells) (m : Memory) :=
  Typed.Active p root notes policy im.proc start pc s ∧ Reference.History p policy im.proc start pc s ∧ State im.scope protect base m s c

private theorem action (typed : Core.Typing.WellTyped p root notes)
    (cur : Frame im notes policy protect base start pc s c m)
    (ins : im.proc.code[pc]? = some (.step op y n)) (at_ : At p im.proc pc im.scope im.worker.registry (.step op y n) b) :
    ∃ out vals, runOp policy s m op = .ok out ∧
      C.Objects.Incoming.eval im.worker.worker.vars base c m.regions b =
        some (.running ⟨C.label (if out.ok then y else n),vals,out.mem.regions⟩) ∧
      Frame im notes policy protect base start (if out.ok then y else n) out.slots vals out.mem ∧
      Confined (other protect) m out.mem := by
  have label (b : Bool) : (if b then C.label y else C.label n) = C.label (if b then y else n) := by split <;> rfl
  obtain ⟨here,trace,st⟩ := cur
  cases at_ with
  | atom rule ok =>
    obtain ⟨effect,run,act⟩ := Views.activeStep (m := m) (allowed rule) typed (dispatch im) here ins
    obtain ⟨src,step,match_,_,change⟩ := Objects.transfer st.store trace typed here ins rule run
    rw [label] at step
    have ⟨ready,edit⟩ := Ready.ordinary st ok here run change
    exact ⟨effect,src,run,step,⟨act,.op trace ins run,match_,ready⟩,edit⟩
  | member check =>
    cases check with
    | project root bound dst _ _ =>
      obtain ⟨effect,run,act⟩ := localActive (m := m) im (by exact ⟨rfl,fun _ _ => trivial,fun _ _ _ => trivial⟩) typed here ins
      obtain ⟨_,_,rfl,store,change,read⟩ := ObjectC.Partition.projected st.store root bound dst run
      refine ⟨_,_,run,?_,⟨act,.op trace ins run,store,Ready.put st.ready (carries change) (by rw [dst]; trivial)⟩,.refl⟩
      simp [C.Objects.Incoming.eval,read]
  | local_ rule test =>
    have ready : Objects.Locals.Ordinary op := by cases rule <;> exact ⟨rfl,fun _ _ => trivial,fun _ _ _ => trivial⟩
    obtain ⟨effect,run,act⟩ := localActive (m := m) im ready typed here ins
    obtain ⟨src,mem,step,match_⟩ := ObjectC.Incoming.transfer st rule run
      (fun un => Objects.Group.borrowed trace ins run act (test un))
    rw [label] at step
    refine ⟨effect,src,run,?_,⟨act,.op trace ins run,by rw [mem]; exact match_⟩,mem.symm ▸ Confined.refl⟩
    rw [C.Objects.Incoming.eval,show im.worker.worker.vars = im.scope.vars from rfl,step,mem]
    rfl

inductive Coupled (im : Image p root sym u) (notes : Core.Typing.Notes) (policy : RunPolicy)
    (protect : Interleaving.Addresses) (base : C.Objects.Machine.Bases) (start : Slots) (m : Memory) : Machine.Next → Status → Prop where
  | next (frame : Frame im notes policy protect base start pc s c last) (edit : Confined (other protect) m last) :
      Coupled im notes policy protect base start m (.next ⟨im.proc,pc,s⟩ [] last) (.running ⟨C.label pc,c,last.regions⟩)
  | done (outputs : Typed.Parameters p.records im.proc.decl (im.proc.decl.liveOnExit ok) s)
      (store : State im.scope protect base m s c) :
      Coupled im notes policy protect base start m (.stop (.returned ok s) m) (.returned ok c m.regions)

theorem progress (typed : Core.Typing.WellTyped p root notes) (cur : Frame im notes policy protect base start pc s c m) :
    ∃ next, Machine.advance p policy ⟨im.proc,pc,s⟩ [] m = .ok next ∧ Coupled im notes policy protect base start m next
      (C.Objects.Incoming.step im.worker base ⟨C.label pc,c,m.regions⟩) := by
  obtain ⟨_,_,ins,selected,_,_,_⟩ := Typed.site typed cur.1.position.reached
  obtain ⟨b,found,at_⟩ := im.site selected
  cases ins with
  | fault => cases at_ with | atom rule _ => exact (noFault rule).elim
  | ret ok =>
    cases at_ with
    | atom rule _ =>
      rw [ret rule] at found
      have target : C.Objects.Incoming.step im.worker base ⟨C.label pc,c,m.regions⟩ = .returned ok c m.regions :=
        C.Objects.Incoming.block found rfl
      rw [target]
      refine ⟨.stop (.returned ok s) m,by simp [Machine.advance,selected,pure,Except.pure],?_⟩
      exact .done (cur.1.outputs typed selected) cur.2.2
  | jump dst =>
    cases at_ with
    | atom rule _ =>
      rw [jump rule] at found
      have target : C.Objects.Incoming.step im.worker base ⟨C.label pc,c,m.regions⟩ = .running ⟨C.label dst,c,m.regions⟩ :=
        C.Objects.Incoming.block found rfl
      rw [target]
      refine ⟨.next ⟨im.proc,dst,s⟩ [] m,by simp [Machine.advance,selected,pure,Except.pure],?_⟩
      exact .next ⟨cur.1.jump typed (dispatch im) selected,.jump cur.2.1 selected,cur.2.2⟩ .refl
  | step op y n =>
    obtain ⟨_,_,run,hit,next,edit⟩ := action typed cur selected at_
    rw [C.Objects.Incoming.block found hit]
    exact ⟨_,Reference.Library.advance_step selected run,.next next edit⟩

end ViveProofs.Renderer.Objects.Incoming
