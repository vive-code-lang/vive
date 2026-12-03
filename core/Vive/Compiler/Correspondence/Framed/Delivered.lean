-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.CallHistory

/-! Publication after a logical call. Every concrete caller return
    following the reply passes the designated source boundary. At
    that visit the original result names hold their reply values. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Reference
open Frame.Order (Actual Reached Reply invocation Continuation Crosses)

private theorem afterCall (valid : Frame.Order.Valid p q) (at_ : Reached p q i pc)
    (before : p.read i = some (.step op a b)) (after : q.code[pc]? = some (.step (.call n ts args ws) y f))
    (enabled : ok = false → Alignment.refusal p.graph p.graph (.call n ts args ws) = true) :
    Reached p q (if ok then a else b) (if ok then y else f) := by
  obtain ⟨_,related,edge⟩ := valid _ _ at_
  cases related with
  | halt _ hit | fault _ hit | jump _ hit | insertedJump hit => simp [after] at hit
  | rearrange hit allowed =>
    obtain ⟨rfl,_,_⟩ := IR.Instruction.step.inj (Option.some.inj (hit.symm.trans after))
    simp [Frame.Order.allowed,Frame.Order.transfer] at allowed
  | action src dst _ _ =>
    obtain ⟨_,rfl,rfl⟩ := IR.Instruction.step.inj (Option.some.inj (src.symm.trans before))
    obtain ⟨rfl,rfl,rfl⟩ := IR.Instruction.step.inj (Option.some.inj (dst.symm.trans after))
    have e := edge _ (Frame.Order.path_mem enabled)
    cases ok <;> exact e

/-- Values in the reply after restoration of window parents. -/
def CallOutputs.Delivered (xs : CallOutputs) (s : Frame.Script) (inv : Invocation) (sig : Source.Signature)
    (reply slots : Slots) :=
  ∀ r ∈ CallOutputs.effective xs.places, ∃ d : Delivery, d.Bound s inv sig r ∧
    ∀ v, reply[d.pos]! = some v → liveAt slots d.target = .ok v

theorem CallOutputs.Transfers.values {xs : CallOutputs} {reply slots : Slots} {first last : Nat}
    (route : xs.Transfers p q inv sig first last) (size : slots.size = q.decl.slots.length)
    (seen : Frame.Order.Arrived p q policy first last (restoreArgs (moveArgs slots inv.args) inv.args reply) last out) :
    xs.Delivered p.script inv sig reply out := by
  intro r h
  obtain ⟨d,bound,valid⟩ := route _ h
  refine ⟨d,bound,fun v live => ?_⟩
  rw [valid.delivered seen, liveAt, valid.received bound.2.1 size,live]
  rfl

/-- The last result at a destination receives the worker's exit value
    when its formal position has no window parent. -/
theorem CallOutputs.Delivered.worker {script : Frame.Script} {xs : CallOutputs} {reply : Slots}
    (values : xs.Delivered script inv sig (restoreParents parents reply) issued)
    (prepared : prepareCall s args windows = .ok (some (inputs,parents)))
    (row : xs.places = pre ++ r :: post) (last : r.destination ∉ post.map CallResult.destination) :
    ∃ d : Delivery, d.Bound script inv sig r ∧ ∀ v, (∀ w ∈ windows, w.position ≠ d.pos) → reply[d.pos]! = some v → liveAt issued d.target = .ok v := by
  have member : r ∈ effective xs.places := by rw [row]; exact effective_last pre post last
  obtain ⟨d,bound,got⟩ := values r member
  refine ⟨d,bound,?_⟩
  intro v plain ok
  have same := restoreParents_other parents reply (prepare_plain prepared plain).2
  apply got v
  simpa only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,same] using ok

variable {src : Frame.Source} {ctx : Selection.Context} {graph : Checked} {q : CheckedProc} {start result : Slots}
  {b : Body src ctx graph q}

def after (s : Slots) (args : List Nat) (reply : Slots) := restoreArgs (moveArgs s args) args reply

def CallOutputs.Cleared (xs : CallOutputs) (s : Frame.Script) (inv : Invocation) (sig : Source.Signature)
    (slots : Slots) :=
  ∀ r ∈ xs.drops, ∃ d : Delivery, d.Bound s inv sig r.binding ∧ slots[d.slot]? = some none

def CallOutputs.Settled (xs : CallOutputs) (s : Frame.Script) (inv : Invocation) (sig : Source.Signature)
    (reply slots : Slots) :=
  xs.Delivered s inv sig reply slots ∧ xs.Cleared s inv sig slots

/-- If the caller subsequently returns, its actual suffix factors
    through the point where the bound results have been published and
    the unbound refusal outputs have been disposed. -/
theorem Body.Properties.settled (checked : b.Properties) (plan : readProgram src q.decl.origin = .ok p)
    (size : start.size = q.decl.slots.length) (visit : Actual graph q policy start pc slots log)
    (call : q.code[pc]? = some (.step (.call n ts args ws) y f)) (head : Frame.Order.invocation slots n ts args ws = k)
    (reply : Reply graph policy k status result)
    (tail_ : Continuation graph q policy (if status then y else f) (after slots args result) (log ++ [.returned k status result]) end_ out events)
    (ret : q.code[end_]? = some (.ret ok)) :
    ∃ i, Reached (Frame.Expansion.source b) q i pc ∧
      ∀ site ∈ p.calls.toList, ∀ inv, site.call b.script = .ok inv → inv.pc = i →
        site.Executes src (Frame.Expansion.source b) q inv n ts args ws policy start slots log ∧
        ∀ xs, site.outputs status = some xs → ∃ last, Capture.lookup b.script xs.last = .ok last ∧
          Crosses (Frame.Expansion.source b) q policy last (xs.Settled b.script inv site.signature result)
            (if status then y else f) (after slots args result) (log ++ [.returned k status result]) end_ out events := by
  subst k
  obtain ⟨i,at_,_,inputs⟩ := checked.invocation plan size visit call
  refine ⟨i,at_,?_⟩
  intro site mem inv hit pc_
  have executed := inputs site mem inv hit pc_
  refine ⟨executed,?_⟩
  obtain ⟨_,_,_,rfl,_⟩ := executed
  intro xs active
  subst i
  let order := Frame.Expansion.source b
  have act := Frame.Order.Performs.returned (dec := q.decl) reply
  have actual := visit.act call act
  obtain ⟨ws',yes,no,op,_⟩ := b.call_site size visit at_ call
  have next := afterCall b.ordered at_ op call act.enabled
  have found : CallOutputs.resume order inv status = some (if status then yes else no) := by simp [CallOutputs.resume,order,op]
  have route := (checked.calls _ plan site mem).outputs hit status xs _ active found
  obtain ⟨last,_,finish,path,outputs,drops⟩ := route
  obtain ⟨mid,values,seen,where_,held,left,right⟩ := path.crossed b.ordered size actual next tail_ ret
  refine ⟨last,finish,mid,values,seen,where_,⟨outputs.values (visit.size.trans size) held,?_⟩,left,right⟩
  intro r pending
  obtain ⟨d,bound,drop⟩ := drops _ pending
  exact ⟨d,bound,drop.vacant held ((left.actual actual).size.trans size)⟩

/-- If the caller subsequently returns, its actual suffix factors
    through the publication point for all the logical results at
    once. Either exit of the caller can follow a successful call. -/
theorem Body.Properties.delivered (checked : b.Properties) (plan : readProgram src q.decl.origin = .ok p)
    (size : start.size = q.decl.slots.length) (visit : Actual graph q policy start pc slots log)
    (call : q.code[pc]? = some (.step (.call n ts args ws) y f)) (head : Frame.Order.invocation slots n ts args ws = k)
    (reply : Reply graph policy k true result)
    (tail_ : Continuation graph q policy y (after slots args result) (log ++ [.returned k true result]) end_ out events)
    (ret : q.code[end_]? = some (.ret ok)) :
    ∃ i, Reached (Frame.Expansion.source b) q i pc ∧
      ∀ site ∈ p.calls.toList, ∀ inv, site.call b.script = .ok inv → inv.pc = i →
        site.Executes src (Frame.Expansion.source b) q inv n ts args ws policy start slots log ∧
        ∃ last, Capture.lookup b.script site.success.last = .ok last ∧
          Crosses (Frame.Expansion.source b) q policy last (site.success.Delivered b.script inv site.signature result)
            y (after slots args result) (log ++ [.returned k true result]) end_ out events := by
  obtain ⟨i,loc,h⟩ := checked.settled plan size visit call head reply tail_ ret
  refine ⟨i,loc,?_⟩
  intro site mem inv found pc_
  obtain ⟨ran,ends⟩ := h site mem inv found pc_
  obtain ⟨last,finish,mid,values,seen,where_,given,left,right⟩ := ends site.success rfl
  exact ⟨ran,last,finish,mid,values,seen,where_,given.1,left,right⟩

end Vive.Compiler.Correspondence.Framed
