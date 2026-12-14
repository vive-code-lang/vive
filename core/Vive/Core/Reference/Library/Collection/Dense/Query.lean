-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Delegate
import Vive.Core.Reference.Library.Collection.Laws.Handle
import Vive.Core.Reference.Library.Collection.Dense.Edit.Reply

/-! A borrowed vector can report its dimensions without inspecting any
    resident. Both a status pair and a packed sum retain the receiver. -/
namespace Vive.Core.Reference.Library.Collection.Dense

inductive Query
  | len | capacity | isEmpty

namespace Query
private abbrev src := Handle.dense.source
abbrev Receiver := {r : Input // Laws.bounded src r}

def answer (r : Input) : Query → UInt64
  | .len => (src.len r).toUInt64
  | .capacity => (src.cap r).toUInt64
  | .isEmpty => if src.len r = 0 then 1 else 0

def call (q : Query) (boxed : Bool) (x : Receiver) : Adapter.Call :=
  let r := x.val
  let s := #[some (src.encode r).reference]
  let format : Edit.Format := if boxed then .result else .pair
  ⟨Edit.replyArgs format s none,r.mem,r.policy,0,true,Edit.reply format s true (.word (q.answer r)),r.mem⟩

def contract (q : Query) (boxed : Bool) : Contract :=
  let send (n : Scalar) := if boxed then yes [tuple [bits 0,bits n]] else yes [bits 0,bits n]
  readOnly [Handle.dense.owner.ref] (if boxed then 1 else 2) <| match q with
    | .len => send (length src)
    | .capacity => send (Collection.capacity src)
    | .isEmpty => .branch (.cmp .eq (length src) 0) (send 1) (send 0)

theorem agrees (q : Query) (boxed : Bool) (x : Receiver) :
    (q.contract boxed).spec x.val = q.call boxed x := by
  unfold contract
  rw [Laws.read]
  cases q
  case len | capacity => cases boxed <;> rfl
  case isEmpty =>
    cases boxed <;> simp [Adapter.Diagram.eval,Laws.atLength _ _ x.property,yes,call,answer]
    all_goals split <;> rfl

def certify? [DecidableEq Instr] (q : Query) (boxed : Bool) (p : Checked) (proc : CheckedProc) :=
  Delegate.lift (c:=q.contract boxed) (q.call boxed) Subtype.val (q.agrees boxed) p proc

end Query
end Vive.Core.Reference.Library.Collection.Dense
