-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Behavior.Replay
import ViveProofs.Expressions.Behavior.Text
import ViveProofs.Expressions.Behavior.Owned

/-! Public behavior of a captured lexical entry and its selected
    Reference worker. `Values.guarantee` handles copied values and
    borrowed views. `Values.hosted` uses the declared source provider
    frames. `Owned.ordered` handles resources under the source
    contracts and the order of releases in suspended callers.

    These guarantees equate every reported observation. A finite
    prefix identifies its prepared native request. A result, refusal,
    fault or block records the entire preceding native history and
    final world. An infinite execution has the same complete receipt
    sequence. A common maximal behavior always exists, and a
    single-valued provider selects it uniquely. For each recorded
    behavior, `Guarantee.replay` characterizes the replacement
    providers that can reproduce it, and `Guarantee.next` shows
    that its history identifies the next prepared request. -/
namespace ViveProofs.Expressions.Behavior
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical.SmallStep.Requested (Watcher Pending)
open Region.Reference (World)
open History (Journal Receipt)

namespace Values
open Lexical (resultWidth)
variable {α : Type} {en nom : Bool} {o : Provider.Oracle σ} {w : World σ} {meaning : α → Lexical.Borrowed.Program}
    {src : Result α} {fmt : α → Lexical.Encoding}

private theorem functional (xs f q) : (ports xs f q).functional := by
  rintro v u b slots ⟨_,left,x,_⟩ ⟨_,right,y,_⟩
  exact Lexical.Encoding.unique x y (left.symm.trans right)

private theorem covers (c : Lexical.Borrowed.Certificate p g name target ds en nom f arbiter)
    (valid : Lexical.SmallStep.Inputs c xs) (host : Lexical.Launch.supplies g arbiter (en → Lexical.HostFrame.conforms g o)) :
    Covered g policy o c.entry.proc (ports xs f c.entry.proc) w := by
  let worker := c.entry.serial policy
  have width : resultWidth c.entry.proc = worker.profile.width := c.entry.valid.abi.width
  have arity : xs.length = worker.profile.arity := by
    obtain ⟨⟨_,_⟩,ok⟩ := Option.isSome_iff_exists.mp (worker.valid.carriers.aligned.mpr valid.1)
    exact (Lexical.Borrowed.Formals.given ok).count
  intro bit roles m state ran
  change Provider.Execution g policy o (Lexical.Borrowed.start c.entry.proc xs (resultWidth c.entry.proc)) []
    w.1 w.2 (.returned bit roles) m state at ran
  rw [width] at ran
  obtain ⟨v,slots,_,eq,pub,held⟩ := worker.host_backward (c.closed.serial policy) host rfl valid.fits valid.1 ran
  obtain ⟨flag,rfl⟩ := Machine.Stop.returned.inj eq
  refine ⟨v,valid.1,flag,?_,held⟩
  rw [arity,width]
  exact pub.1

theorem guarantee (c : Views.Translation meaning src built name target en nom fmt)
    (valid : Execution.Accepted (src.map meaning) name xs nom) (provided : en → Lexical.HostFrame.conforms c.graph o) :
    Guarantee o (source (src.map meaning) name en policy o xs w)
      (compiled built target (ports xs (fmt c.front)) policy o w) :=
  Behavior.guarantee (covers c.lexical ((Execution.accepted_iff c).mp valid) provided) (functional xs _ _)
    (fun _ => compiled_iff c valid provided) (fun _ => Behavior.selected c.built c.selected c.lexical.selected)

theorem hosted {meaning : Clients.Sources → Lexical.Borrowed.Program} {fmt : Clients.Sources → Lexical.Encoding}
    (c : Views.Translation meaning read_ built name target true nom fmt)
    (declarations : HostContracts.Covers c.front c.graph) (input : Execution.Accepted (read_.map meaning) name xs nom)
    (supplied : HostContracts.Conforms read_ o) :
    Guarantee o (source (read_.map meaning) name true policy o xs w)
      (compiled built target (ports xs (fmt c.front)) policy o w) :=
  guarantee c input (fun _ => declarations.physical c.resolved supplied)

end Values
namespace Owned
open Resources (Text Protocol Certificate)
variable {o : Provider.Oracle σ} {w : World σ} {c : Certificate t built name target}

private theorem functional (t n xs q) : (ports t n xs q).functional := by
  rintro ⟨b,out⟩ ⟨b',out'⟩ _ _ ⟨rfl,p,read,rfl⟩ ⟨rfl,q,seen,rfl⟩
  cases Except.ok.inj (read.symm.trans seen)
  rfl

private theorem covers (c : Certificate t built name target) :
    Covered c.graph policy o c.verified.worker (ports t name xs c.verified.worker) w := by
  intro bit roles _ _ _
  exact ⟨(bit,c.meaning.program.publicSlots name roles),rfl,_,Text.authored c.read,rfl⟩

private theorem verified (claim : Protocol c) {cleanup : Cleanup} (order : cleanup.verified c) (valid : t.accepts name xs o) :
    Guarantee o (source t name policy o xs w cleanup) (compiled built target (ports t name xs) policy o w) :=
  Behavior.guarantee (covers c) (functional t name xs _) (fun _ => compiled_iff claim order valid)
    (fun _ => Behavior.selected c.built c.selected c.verified.selected)

theorem guarantee (claim : Protocol c) (inert : c.inert) (valid : t.accepts name xs o) :
    Guarantee o (source t name policy o xs w) (compiled built target (ports t name xs) policy o w) :=
  verified claim (cleanup := .immediate) inert valid

theorem ordered (claim : Protocol c) (order : c.ordered) (valid : t.accepts name xs o) :
    Guarantee o (source t name policy o xs w .ordered) (compiled built target (ports t name xs) policy o w) :=
  verified claim (cleanup := .ordered) order valid

end Owned

end ViveProofs.Expressions.Behavior
