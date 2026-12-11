-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker
import Vive.Core.Instantiation.ReachProof
import Vive.Core.Native.ScalarC
import Vive.Core.Reference.InstructionStep
import ViveProofs.Renderer.Workers.Progress

/-!
# Execution of a complete emitted C worker

The native translation unit contains a worker definition with the
selected symbol. The validator reads its C signature, declarations,
entry jump, labeled statements and returns. For each finite defined
Reference prefix, the parsed C worker executes the corresponding
blocks, without undefined behavior, and preserves the slot relation.
Every completed Reference run has the same return status and encoded
live values. One unit of fuel counts a whole labeled C block.
-/

namespace ViveProofs.Renderer.Workers
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar
variable {q : CheckedProc} {w : Worker} {addr : Address} {store : Store} {slots : Slots}
variable {pc : Nat} {m : Memory} {cert : ScalarC.Workers.Certificate q w}

theorem positions_iff (q : CheckedProc) (w : Worker) (reachable : q.reachableMask = .ok bits) :
    pc ∈ ScalarC.Workers.positions q w ↔ ProcFlow.Visited q.code pc ∧ (w.fetch (Vive.C.label pc)).isSome := by
  obtain ⟨width,hit⟩ := q.reachableMask_exact reachable
  simp only [ScalarC.Workers.positions,Worker.LabelIndex.exact,reachable,Except.toOption,Option.all_some,List.mem_filter,
    List.mem_range,Bool.and_eq_true]
  rw [←hit pc]
  by_cases h : pc < bits.size
  · simp [getElem?_pos bits pc h,getElem!_pos bits pc h,←width,h]
  · simp [getElem?_neg bits pc h,←width,h]

/-- A finite sequence of actual successful Reference machine steps. -/
inductive Prefix (graph : Checked) (policy : RunPolicy) : Nat → Next → Next → Prop where
  | zero : Prefix graph policy 0 s s
  | step (ran : advance graph policy f stack mem = .ok mid)
      (more : Prefix graph policy n mid out) : Prefix graph policy (n+1) (.next f stack mem) out

private def walk (w : Worker) (addr : Address) (n : Nat) : Status → Status
  | .running s => w.run addr n s
  | s => s

private theorem walk_step (s : Exit) :
    w.run addr (n+1) s = walk w addr n (w.step addr s) := by
  rw [Worker.run]
  cases w.step addr s <;> rfl

def Initialized (q : CheckedProc) (slots : Slots) : Prop :=
  ∀ (i : Nat) v, q.decl.slots[i]? = some v → v.live → Present slots i

theorem initialized_entry (h : Initialized q slots) :
    Supplied (Typing.entry (environment graph q notes)) slots := by
  intro i need _
  obtain ⟨_,found,used⟩ := need
  simp only [Typing.entry,Array.getElem?_mapIdx,environment,Typing.env,List.getElem?_toArray] at found
  obtain ⟨v,slot,rfl⟩ := Option.map_eq_some'.mp found
  have live : v.live := by
    cases b : v.live <;> simp [b,Typing.occupied] at used ⊢
  exact h i _ slot live

private def Visited (policy : RunPolicy) (start : Slots) : Next → Prop
  | .next f [] _ => Vive.Analysis.Visit (RawStep f.proc policy) start f.pc f.slots
  | _ => True

private theorem visited_next (visit : Vive.Analysis.Visit (RawStep q policy) start pc slots)
    (ran : advance graph policy ⟨q,pc,slots⟩ [] m = .ok out) : Visited policy start out := by
  cases out with
  | stop => trivial
  | next frame stack =>
    cases stack with
    | cons => trivial
    | nil =>
      cases InstructionStep.observed ran with
      | jump hit => exact .next visit (.jump hit)
      | op hit step => exact .next visit (.op hit step)
      | refused hit _ => exact .next visit (.windowRefused hit)

private theorem prefix_related (typed : Typing.WellTyped graph root notes)
    (visit : Visited policy start source) (prepared : Prepared graph root notes source) (sep : Distinct w addr) (match_ : Related q w cert.pcs addr m source target)
    (ran : Prefix graph policy fuel source out) :
    Related q w cert.pcs addr m out (walk w addr fuel target) := by
  induction ran generalizing target with
  | zero => cases target <;> exact match_
  | step first _ ih =>
    cases match_ with
    | next atPC live =>
      rw [walk,walk_step]
      obtain ⟨_,same,more⟩ := progress (policy := policy) (m := m) cert atPC typed prepared live
      rw [first] at same
      exact ih (visited_next visit first) ((Except.ok.inj same).symm ▸ more) (matched_step typed prepared visit cert atPC live sep first)

/-- Parse and execute the actual definition, including its initial jump.
    The result describes either a live frame or a returned status. -/
theorem validated_prefix (image : ScalarC.Image p name symbol u) (typed : Typing.WellTyped p name notes)
    (initialized : Initialized image.proc slots)
    (sep : Distinct image.definition.worker addr)
    (live : Aligned image.definition.worker addr store slots)
    (prefix_ : Prefix p policy fuel (.next ⟨image.proc,0,slots⟩ [] m) out) :
    Related image.proc image.definition.worker image.certificate.pcs addr m out
      (runWorker image.definition.text addr fuel store) := by
  simp only [runWorker, image.definition.parsed, image.certificate.entry]
  exact prefix_related (source := .next ⟨image.proc,0,slots⟩ [] m) typed .entry
    (Ready.start typed image.selected (initialized_entry initialized)) sep (.next image.certificate.starts live) prefix_

/-- Compare the two fuel-bounded executions. Running out of fuel
    corresponds to a live C state. Returning requires exact status,
    encoded slots and the original Reference memory. -/
def AgreementFor (view : Slots → Slots) (w : Worker) (addr : Address) (m : Memory) (source : Result (Stop × Memory)) : Status → Prop
  | .undefined => False
  | .running _ => source = .error "value execution exhausted its instruction fuel"
  | .returned ok store => ∃ slots, source = .ok (.returned ok slots,m) ∧ Aligned w addr store (view slots)

abbrev Agreement := AgreementFor id

/-- Every formal promised on an edge has a value in the returned frame. -/
def SuppliedExit (q : CheckedProc) (ok : Bool) (slots : Slots) :=
  ∀ (i : Nat) v, q.decl.args[i]? = some v → q.decl.liveOnExit ok v → Present slots i

theorem Ready.exit_of (typed : Typing.WellTyped graph root notes) (ready : Ready graph root notes q pc slots)
    (layout : ScalarC.Workers.Signature q w) (bound : ∀ {i v}, ScalarC.Workers.binding w i = some v → i < slots.size)
    (site : q.code[pc]? = some (.ret ok)) : SuppliedExit q ok slots := by
  cases ready.localRule typed site with
  | ret h =>
    intro i v hit needed
    have inside := (List.getElem?_eq_some_iff.mp hit).1
    have where_ : (environment graph q notes).slots.toList[i]? = some v := by
      simpa only [environment, Typing.env, List.toList_toArray, Proc.slots, List.getElem?_append_left inside] using hit
    have returned := h (v,i) (List.mem_zipIdx_iff_getElem?.mpr where_)
    simp only [environment, Typing.env, inside, if_true, needed] at returned
    have count := congrArg List.length layout.1
    simp only [List.length_map] at count
    have param : i < w.params.length := count ▸ inside
    have var : ScalarC.Workers.binding w i = some w.params[i] := by simp [ScalarC.Workers.binding,param]
    exact ready.supplied i returned.1 (bound var)

theorem Ready.suppliedExit (typed : Typing.WellTyped graph root notes) (ready : Ready graph root notes q pc slots)
    (layout : ScalarC.Workers.Signature q w) (live : Aligned w addr store slots)
    (site : q.code[pc]? = some (.ret ok)) : SuppliedExit q ok slots :=
  ready.exit_of typed layout live.bound site

def Publishes (q : CheckedProc) (ran : Result (Stop × Memory)) :=
  ∀ ok slots m, ran = .ok (.returned ok slots,m) → SuppliedExit q ok slots

/-- A local simulation has one matched step from every reached source
    state and every compatible physical store. The view maps logical
    values to the representation selected by the C declarations. -/
def Steps (view : Slots → Slots) (graph : Checked) (root : String) (notes : Typing.Notes)
    (q : CheckedProc) (policy : RunPolicy) (start : Slots) (w : Worker) (pcs : List Nat) (addr : Address) (m : Memory) :=
  ∀ {pc slots store}, Vive.Analysis.Visit (RawStep q policy) start pc slots →
    pc ∈ pcs → Ready graph root notes q pc slots → Aligned w addr store (view slots) →
    ∃ out, advance graph policy ⟨q,pc,slots⟩ [] m = .ok out ∧ Prepared graph root notes out ∧
      RelatedBy view q w pcs addr m out (w.step addr ⟨Vive.C.label pc,store⟩)

theorem Steps.run (h : Steps view graph root notes q policy start w pcs addr m)
    (size : ∀ slots, (view slots).size = slots.size) (sig : ScalarC.Workers.Signature q w)
    (typed : Typing.WellTyped graph root notes)
    (visit : Vive.Analysis.Visit (RawStep q policy) start pc slots)
    (atPC : pc ∈ pcs) (ready : Ready graph root notes q pc slots)
    (live : Aligned w addr store (view slots)) (fuel : Nat) :
    AgreementFor view w addr m (exec graph policy fuel ⟨q,pc,slots⟩ [] m)
      (w.run addr fuel ⟨Vive.C.label pc,store⟩) ∧ Publishes q (exec graph policy fuel ⟨q,pc,slots⟩ [] m) := by
  induction fuel generalizing pc store slots with
  | zero => exact ⟨rfl, fun _ _ _ impossible => by cases impossible⟩
  | succ fuel ih =>
    obtain ⟨_,first,more,step⟩ := h visit atPC ready live
    rw [exec,first,walk_step]
    generalize w.step addr ⟨Vive.C.label pc,store⟩ = status at step ⊢
    cases step with
    | next next live => exact ih (visited_next visit first) next more live
    | done live =>
      refine ⟨⟨_,rfl,live⟩,?_⟩
      intro ok out after eq
      cases eq
      cases InstructionStep.observed first with
      | ret hit =>
        exact ready.exit_of typed sig (fun var => by simpa only [size] using live.bound var) hit

private theorem steps (sep : Distinct w addr) (typed : Typing.WellTyped graph root notes) :
    Steps id graph root notes q policy start w cert.pcs addr m := by
  intro pc slots store visit atPC prepared live
  obtain ⟨_,first,more⟩ := progress (policy := policy) (m := m) cert atPC typed prepared live
  exact ⟨_,first,more,matched_step typed prepared visit cert atPC live sep first⟩

/-- The typed certificate removes the defined-execution premise.
    Every fuel budget yields matching return or continued execution.
    In particular, the scalar C worker never reaches undefined behavior. -/
theorem validated_result (image : ScalarC.Image p name symbol u) (typed : Typing.WellTyped p name notes)
    (sep : Distinct image.definition.worker addr) (initialized : Initialized image.proc (entrySlots image.proc args))
    (live : Aligned image.definition.worker addr store (entrySlots image.proc args)) (fuel : Nat) :
    Agreement image.definition.worker addr m (exec p policy fuel (frame image.proc args) [] m)
      (runWorker image.definition.text addr fuel store) ∧
      Publishes image.proc (exec p policy fuel (frame image.proc args) [] m) := by
  have ready := Ready.start typed image.selected (initialized_entry initialized)
  simp only [runWorker,image.definition.parsed,image.certificate.entry]
  exact Steps.run (steps (cert := image.certificate) sep typed) (fun _ => rfl) image.certificate.signature typed .entry image.certificate.starts ready live fuel

theorem validated_agreement (image : ScalarC.Image p name symbol u) (typed : Typing.WellTyped p name notes)
    (sep : Distinct image.definition.worker addr) (initialized : Initialized image.proc (entrySlots image.proc args))
    (live : Aligned image.definition.worker addr store (entrySlots image.proc args)) (fuel : Nat) :
    Agreement image.definition.worker addr m (exec p policy fuel (frame image.proc args) [] m)
      (runWorker image.definition.text addr fuel store) :=
  (validated_result image typed sep initialized live fuel).1

/-- A definition in a supplied translation unit, selected by its actual
    symbol, refines the corresponding lowered Core worker. -/
theorem validated_return (image : ScalarC.Image p name symbol u) (typed : Typing.WellTyped p name notes)
    (initialized : Initialized image.proc (entrySlots image.proc args))
    (sep : Distinct image.definition.worker addr)
    (live : Aligned image.definition.worker addr store (entrySlots image.proc args))
    (ran : exec p policy fuel (frame image.proc args) [] m = .ok (out,final)) :
    ∃ ok slots' store', out = .returned ok slots' ∧ final = m ∧
      runWorker image.definition.text addr fuel store = .returned ok store' ∧
      Aligned image.definition.worker addr store' slots' := by
  have agree := validated_agreement (m := m) (policy := policy) image typed sep initialized live fuel
  rw [ran] at agree
  cases h : runWorker image.definition.text addr fuel store <;> rw [h] at agree
  case undefined => contradiction
  case running => contradiction
  case returned ok dest =>
    obtain ⟨slots,done,aligned⟩ := agree
    cases done
    exact ⟨ok,slots,dest,rfl,rfl,rfl,aligned⟩

/-- The text comes from the default production rendering of this
    lowering. Every defined complete Reference execution has a defined
    C execution in the scalar target profile. -/
theorem issued_return (issued : ScalarC.Verified p l name)
    (initialized : Initialized issued.image.proc (entrySlots issued.image.proc args))
    (sep : Distinct issued.image.definition.worker addr)
    (live : Aligned issued.image.definition.worker addr store (entrySlots issued.image.proc args))
    (ran : exec p policy fuel (frame issued.image.proc args) [] m = .ok (out,final)) :
    l.render = .ok issued.unit ∧ issued.image.definition.text ∈ issued.unit.definitions ∧
      ∃ ok slots' store', out = .returned ok slots' ∧ final = m ∧
        runWorker issued.image.definition.text addr fuel store = .returned ok store' ∧
        Aligned issued.image.definition.worker addr store' slots' :=
  ⟨issued.rendered,issued.image.definition.member,validated_return issued.image issued.typed initialized sep live ran⟩

/-- Executing the emitted C definition and its checked Core worker
    agree for every fuel budget. The certificate includes typing of
    the selected graph, syntax of the actual definition and a closed
    table of matching control locations. -/
theorem issued_agreement (verified : ScalarC.Verified p l name)
    (sep : Distinct verified.image.definition.worker addr)
    (initialized : Initialized verified.image.proc (entrySlots verified.image.proc args))
    (live : Aligned verified.image.definition.worker addr store (entrySlots verified.image.proc args)) (fuel : Nat) :
    l.render = .ok verified.unit ∧ verified.image.definition.text ∈ verified.unit.definitions ∧
      Agreement verified.image.definition.worker addr m (exec p policy fuel (frame verified.image.proc args) [] m)
        (runWorker verified.image.definition.text addr fuel store) :=
  ⟨verified.rendered,verified.image.definition.member,
    validated_agreement verified.image verified.typed sep initialized live fuel⟩

end ViveProofs.Renderer.Workers
