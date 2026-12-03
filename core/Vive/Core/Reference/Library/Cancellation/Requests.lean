-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Cancellation.Protocol

/-! The event linearized by a completed token operation. Creation
    initializes zero, requests store one, and a check branches on
    the value returned by a single load of the same handle. -/
namespace Vive.Core.Reference.Library.Cancellation

open Dialogue
abbrev Key := UInt64

inductive Event
  | created (key : Option Key)
  | cloned (key : Key)
  | set (key : Key)
  | load (key : Key) (value : UInt64)
  | released (key : Key)
  deriving Repr, DecidableEq

/-- The exact operands and the relevant output of the C call. -/
inductive Emitted : Exchange → Event → Prop
  | created (key : slots[1]! = word id_) :
      Emitted ⟨.external "vv_atomic_new",#[word 0,none],true,slots⟩ (.created (some id_))
  | refused (vacant : slots[1]! = none) :
      Emitted ⟨.external "vv_atomic_new",#[word 0,none],false,slots⟩ (.created none)
  | cloned : Emitted ⟨.external "vv_atomic_clone",#[word key],ok,slots⟩ (.cloned key)
  | set : Emitted ⟨.external "vv_atomic_store",#[word key,word 1],ok,slots⟩ (.set key)
  | load (got : slots[1]! = word w) : Emitted ⟨.external "vv_atomic_load",#[word key,none],ok,slots⟩ (.load key w)
  | released : Emitted ⟨.external "vv_atomic_release",#[word key],ok,slots⟩ (.released key)

/-- Public results retain the original token's identity through
    clones, queries and requests. Only release consumes it. -/
inductive Response (id_ : Key) : Operation → Event → Machine.Stop → Prop
  | created : Response id_ .create (.created (some fresh)) (.returned true #[packed fresh])
  | refused : Response id_ .create (.created none) (.returned false #[none])
  | cloned : Response id_ .clone (.cloned id_) (.returned true #[packed id_,packed id_])
  | request : Response id_ .request (.set id_) (.returned true #[packed id_])
  | requested : Response id_ .requested (.load id_ w) (.returned true #[packed id_,word w])
  | check : Response id_ .check (.load id_ w) (.returned (w == 0) #[packed id_])
  | release : Response id_ .release (.released id_) (.returned true #[none])

private def loaded (slots : Slots) := (parameters (Env.initial slots {} {})).scalar (0,1)

private theorem present {slots : Slots} (r : ∃ w, slots[1]! = word w) : slots[1]! = word (loaded slots) := by
  obtain ⟨w,h⟩ := r
  have eq := answer_word (e := Env.initial #[] {} {}) (m := {}) h
  exact h.trans eq.symm

private theorem single
    (run : Trace p oracle (once name args layout_ tail) e host xs stop mem last) :
    ∃ ok slots m k rest,
      xs = ⟨.external name,e.slots args,ok,slots⟩ :: rest ∧ Layout.holds layout_ (e.slots args) slots ∧
      Trace p oracle tail (e.bind slots m) k rest stop mem last := by
  simpa only [Replies.on_uniform,ite_self] using run.exchange

private theorem observed {op : Operation}
    (run : Trace p oracle op.script (source key m policy) host xs stop mem last) :
    ∃ event exchange, xs = [exchange] ∧ Emitted exchange event ∧ Response key op event stop := by
  cases op with
  | create =>
    obtain ⟨ok,slots,_,_,_,rfl,valid,more⟩ := run.exchange
    cases ok <;> obtain ⟨rfl,rfl⟩ := more.finished
    · exact ⟨_,_,rfl,.refused (valid 1 (by decide)),.refused⟩
    · exact ⟨_,_,rfl,.created (present (valid 1 (by decide))),.created⟩
  | clone | request | release =>
    obtain ⟨_,_,_,_,_,rfl,_,more⟩ := single run
    obtain ⟨rfl,rfl⟩ := more.finished
    first
    | exact ⟨_,_,rfl,.cloned,.cloned⟩
    | exact ⟨_,_,rfl,.set,.request⟩
    | exact ⟨_,_,rfl,.released,.release⟩
  | requested =>
    obtain ⟨_,slots,_,_,_,rfl,h,more⟩ := single run
    obtain ⟨rfl,rfl⟩ := more.finished
    exact ⟨_,_,rfl,.load (present (h 1 (by decide))),.requested⟩
  | check =>
    obtain ⟨_,slots,_,_,_,rfl,h,more⟩ := single run
    have branch := more.selected
    change Trace _ _ (if loaded slots == 0 then .done true _ else .done false _) _ _ _ _ _ _ at branch
    have response := Response.check (id_ := key) (w := loaded slots)
    cases status : (loaded slots == 0) <;> rw [status] at branch response
    all_goals obtain ⟨rfl,rfl⟩ := branch.finished
    all_goals exact ⟨_,_,rfl,.load (present (h 1 (by decide))),response⟩

theorem Operation.recorded {op : Operation} (cert : op.checked p q) (abi : Provider.Supplies p oracle Published)
    (run : Provider.Execution p policy (Provider.recording oracle emitted) (Machine.frame q (op.arguments key)) []
      m (host,[]) stop mem (last,xs)) :
    ∃ event exchange, xs = [exchange] ∧ Emitted exchange event ∧
      Response key op event (visible q.decl.args.length stop) :=
  observed (Operation.realized cert abi run)

end Vive.Core.Reference.Library.Cancellation
