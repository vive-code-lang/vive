-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Model
import Vive.Core.Reference.Library.Adapter.Parameters
import Vive.Core.Reference.Library.Adapter.Cases

/-! A scalar result consists of two word slots. The declared receiver
    and scalar inputs remain in their respective positions, except
    when a finalizer consumes the owner. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

export Adapter (Arity)
def Ring.slot (v : Ring α) (shared : Bool) := if shared then v.view else v.owner

def Request.args (r : Request α) (shared : Bool) (n : Arity) :=
  n.frame (some (r.deq.slot shared)) (word r.a) (word r.b) none none
def Request.output (r : Request α) (n : Arity) (receiver : Option Value) (result : Option UInt64) :=
  n.frame receiver (word r.a) (word r.b) (word (if result.isSome then 0 else 1)) (word (result.getD 0))
def Request.call (r : Request α) (shared : Bool) (n : Arity) (receiver : Option Value)
    (result : Option UInt64) (m : Memory) (units : Nat) : Adapter.Call :=
  ⟨r.args shared n,r.mem,r.policy,units,true,r.output n receiver result,m⟩

def Shape (proc : CheckedProc) (shared : Bool) (arity : Arity) :=
  proc.decl.args.map (fun s => (s.ty,s.live)) = Adapter.formals (if shared then Ty.ref ty else ty) arity.size
instance (p : CheckedProc) (s : Bool) (arity : Arity) : Decidable (Shape p s arity) := inferInstanceAs (Decidable (_ = _))

structure ScalarCall (shared : Bool) (n : Arity) (spec : Request → Adapter.Call) (p : Checked) (proc : CheckedProc) where
  shape : Shape proc shared n
  worker : Adapter.Implementation spec p proc

def ScalarCall.certify? {spec : Request → Adapter.Call} [DecidableEq W] [DecidableEq V] (cfg : Adapter.Cases spec K W V p)
    (proc : CheckedProc) (shared : Bool) (n : Arity) : Option (ScalarCall shared n spec p proc) :=
  if h : Shape proc shared n then (cfg.certify? proc).map (ScalarCall.mk h) else none

end Vive.Core.Reference.Library.WordDeque
