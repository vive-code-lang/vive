-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Delivered

/-! A returned leaf travels with its enclosing products on the way
    to a declared output. If its value may have changed, identify
    an intervening instruction in the caller's concrete history. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Reference
open Frame.Order (Actual Reached Reply Continuation)

def SourceAction (s : Frame.Order.Program) (q : CheckedProc) (pc : Nat) (op : Op) :=
  ∃ i orig y n, Reached s q i pc ∧ s.read i = some (.step orig y n) ∧
    Frame.Homes.matchesOp (Frame.Homes.known q pc) orig op = true

/-- A possible overwrite encountered by the field traversal comes
    from a typed source action or opens/closes the selected leaf
    product itself. -/
theorem Residence.Track.Touches.source {leaf : Nat} (change : (Address.track p q root keys leaf).Touches level op)
    (valid : Frame.Order.Valid p q) (size : start.size = q.decl.slots.length)
    (past : Actual p.graph q policy start pc slots log) (site : q.code[pc]? = some (.step op y n)) :
    SourceAction p q pc op ∨ Residence.Track.productRoot op = some leaf := by
  rcases change.2 with real|special
  · obtain ⟨i,at_,_⟩ := valid.project size past
    obtain ⟨_,related,_⟩ := valid _ _ at_
    cases related with
    | halt _ hit | fault _ hit | jump _ hit | insertedJump hit => simp [site] at hit
    | rearrange hit allowed =>
      obtain ⟨rfl,_,_⟩ := IR.Instruction.step.inj (Option.some.inj (hit.symm.trans site))
      change Frame.Order.transfer p.script _ = false at real
      simp [Frame.Order.allowed,real] at allowed
    | action src dst eq _ =>
      obtain ⟨rfl,_,_⟩ := IR.Instruction.step.inj (Option.some.inj (dst.symm.trans site))
      exact .inl ⟨_,_,_,_,at_,src,eq⟩
  · exact .inr special

def Recovered (p : Frame.Order.Program) (s : Slots) (owner : Nat) (keys : List String) (value : Reference.Value) :=
  ∃ record, liveAt s owner = .ok record ∧ FieldLoan.Selects p.context.linked.records
    (ValueInputs.bodyScope p.script.frame).layoutSite (FieldLoan.typeOf p owner) keys record value

def InvocationPlan.Reassembled (plan : InvocationPlan) (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (policy : RunPolicy) (reply : Slots) (pc : Nat) (state : Slots) (log : List Frame.Order.Event)
    (last : Nat) (out : Slots) (events : List Frame.Order.Event) (ok : Bool) :=
  ∀ (k : Nat) expr base keys, plan.arguments.expanded[k]? = some expr →
    Address.Direct p plan k expr (base,keys) → keys ≠ [] →
    ∃ f pos owner leaf j, plan.arguments.formals[k]? = some f ∧ inv.Argument plan.signature f.name pos leaf ∧
      Address.Stored p (base,keys) owner leaf ∧ Analysis.ListCounts.Last inv.args leaf j ∧
      let h := Address.track p q owner keys leaf
      ∀ v, h.published ok = true → reply[j]! = some v →
        Recovered p out owner keys v ∨ h.Interrupted p.graph policy v pc state log last out events

variable {start slots result : Slots} {p : Frame.Order.Program} {q : CheckedProc} {plan : InvocationPlan} {pc last : Nat} {status : Bool}

theorem InvocationPlan.Valid.reassembled (valid : plan.Valid src p q)
    (located : plan.call p.script = .ok inv) (size : slots.size = q.decl.slots.length)
    (call : q.code[pc]? = some (.step (.call n ts inv.args ws) y f))
    (tail_ : Continuation p.graph q policy (if status then y else f) (SlotTransfer.restored slots inv.args result) before last out events)
    (ret : q.code[last]? = some (.ret ok)) :
    plan.Reassembled p q inv policy result (if status then y else f) (SlotTransfer.restored slots inv.args result) before last out events ok := by
  intro k expr base keys arg source active
  obtain ⟨x,a,input,formal,same⟩ := plan.arguments.atOperand arg
  obtain ⟨addresses,protect,_⟩ := valid.protection located
  obtain ⟨x',pos,leaf,hit,_,actual,⟨owner,stored⟩,bound,_⟩ := addresses.place arg source
  cases Option.some.inj (hit.symm.trans input)
  rw [same] at actual
  have pass : leaf ∈ inv.args := by
    obtain ⟨_,_,_,_,hit⟩ := actual
    exact List.mem_of_getElem? hit
  obtain ⟨j,used⟩ := Analysis.ListCounts.Last.exists_of_mem pass
  refine ⟨a,pos,owner,leaf,j,formal,actual,stored,used,?_⟩
  dsimp only
  intro v publish contents
  have held : liveAt (SlotTransfer.restored slots inv.args result) leaf = .ok v := by
    unfold liveAt
    rw [SlotTransfer.restored_at used (by rwa [size]), contents]
    rfl
  have width : (SlotTransfer.restored slots inv.args result).size = q.decl.slots.length := by simp [size]
  have position := protect expr (List.mem_of_getElem? arg) base keys source.1 active owner leaf stored
  exact position.returned call pass (FieldLoan.Opened.traced stored.2) held width tail_ ret publish

/-- If the caller publishes the enclosing owner on its selected
    exit, it carries the field value restored from the worker's
    reply unless an intervening source action can affect it or the
    caller opens/closes the leaf product itself. In the latter cases
    there is a concrete prefix still holding the returned value. -/
theorem Body.Properties.reassembled {ctx : Selection.Context} {graph : Checked} {src : Frame.Source} {b : Body src ctx graph q}
    (checked : b.Properties) (written : readProgram src q.decl.origin = .ok program)
    (size : start.size = q.decl.slots.length) (prior : Actual graph q policy start pc slots log)
    (call : q.code[pc]? = some (.step (.call n ts args ws) y f))
    (head : Frame.Order.invocation slots n ts args ws = k) (reply : Reply graph policy k status result)
    (tail_ : Continuation graph q policy (if status then y else f) (SlotTransfer.restored slots args result)
      (log ++ [.returned k status result]) last out events)
    (ret : q.code[last]? = some (.ret ok)) :
    ∃ i, Reached (Frame.Expansion.source b) q i pc ∧
      ∀ site ∈ program.calls.toList, ∀ inv, site.call b.script = .ok inv → inv.pc = i →
        site.Executes src (Frame.Expansion.source b) q inv n ts args ws policy start slots log ∧
        site.Reassembled (Frame.Expansion.source b) q inv policy result (if status then y else f)
          (SlotTransfer.restored slots args result) (log ++ [.returned k status result]) last out events ok := by
  subst k
  obtain ⟨i,at_,_,inputs⟩ := checked.invocation written size prior call
  refine ⟨i,at_,?_⟩
  intro site mem inv hit pc_
  have executed := inputs site mem inv hit pc_
  refine ⟨executed,?_⟩
  obtain ⟨_,_,_,rfl,_⟩ := executed
  exact (checked.calls program written site mem).reassembled hit (prior.size.trans size) call tail_ ret

end Vive.Compiler.Correspondence.Framed
