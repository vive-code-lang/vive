-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Part.Address
import Vive.Core.Reference.Library.Adapter.Flow.Reader

namespace Vive.Core.Reference.Library.WordDeque.Rotate.Part
open Adapter
variable {α : Type} [Resident α]

def args (s : Run α) (store : Value) (out : Option UInt64) : Slots :=
  #[some store,word s.initial,word s.deq.len.toUInt64,word s.deq.cap.toUInt64,word s.a,word s.b,out.map Value.word]
def result (s : Run α) : Flow.End Slots Memory :=
  ⟨true,args s s.result.image.storage s.result.head.toUInt64,s.mem⟩

abbrev Frame := Template Term Bool
abbrev Slot := Symbol Term Bool
def reg (w : InputWord) : Slot := .word (.ref (.var w))
def fields (b : Bool) (out : Slot) : Frame := #[.object b,reg .prior,reg .len,reg .cap,reg .left,reg .right,out]
def loop (b : Bool) (head rest : Term) : Flow.Site Frame Nat :=
  ⟨2,fields b .vacant ++ #[.saved 7,.saved 8,.saved 9,.saved 10,.word (.ref rest),
    .saved 12,.saved 13,.saved 14,.saved 15,.saved 16,.word (.ref head)],0⟩

def values (s : Run α) : Env Term Bool :=
  {scalar := Term.eval s, object := fun b => (if b then s.moved else s.deq).image.storage,
   policy := s.policy, memory := fun _ => s.mem, saved := s.saved}
abbrev env (t : Phase) := fun (x : Input α t) => values x.val
def site : Phase → Flow.Site Frame Nat
  | .start => ⟨0,(fields false .vacant).enter 11,0⟩
  | _ => loop false .head (.var .rest)
def target : Phase → Flow.Target Frame Nat
  | .start => .more (loop false (.var .prior) (Term.least (.var .left) (.var .right)))
  | .move d => .more (loop true (.next d) (Formula.var .rest-Term.size d))
  | .stop => .done ⟨true,fields false (reg .head),0⟩
def scheme : Flow.Scheme (Input α) Term Bool where
  world := env
  site := site
  result _ x := result x.val
  potential := budget
  target := target

def frame (s : Run α) (store : Value) (h n : UInt64) (saved : Slots) : Flow.Site Slots Memory :=
  ⟨2,args s store none ++ #[saved[7]!,saved[8]!,saved[9]!,saved[10]!,word n,
    saved[12]!,saved[13]!,saved[14]!,saved[15]!,saved[16]!,word h],s.mem⟩
theorem render (s : Run α) (b : Bool) (h n : Term) (slots : Slots) :
    (loop b h n).eval ((values s).withSaved slots) =
      frame s ((values s).object b) (Term.eval s h) (Term.eval s n) slots := by
  simp only [loop,frame,Flow.Site.eval,Env.slots,Array.map_append]
  rfl

theorem present (s : Run α) :
    (scheme (α:=α)).invariant.state ⟨_,node s⟩ =
      frame s s.deq.image.storage s.deq.head.toUInt64 s.rest.toUInt64 s.saved := by
  have at_ : site (phase s) = loop false .head (.var .rest) := by unfold phase; split <;> rfl
  change (site (phase s)).eval (values s) = _
  rw [at_]; exact render s false .head (.var .rest) s.saved

theorem remaining (s : Run α) : budget (phase s) (node s) = 1+pieces s.dir s.deq s.rest := by
  have ne : phase s ≠ .start := by unfold phase; split <;> simp
  unfold budget
  rw [if_neg ne];rfl

theorem same_args (s : Run α) (slots : Slots) (v a) : args (s.next slots) v a = args s v a := by
  simp [args,Run.next,Run.moved]

end Vive.Core.Reference.Library.WordDeque.Rotate.Part
