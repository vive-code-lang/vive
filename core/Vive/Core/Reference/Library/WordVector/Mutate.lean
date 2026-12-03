-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Model
import Vive.Core.Reference.Library.Adapter.Cases

/-! Scalar-result mutations retain the editable owner and any input
    words. A consuming finalizer leaves its owner slot vacant. -/
namespace Vive.Core.Reference.Library.WordVector

export Adapter (Arity)

def Request.args (r : Request) (n : Arity) :=
  n.frame (some r.vec.owner) (word r.a) (word r.b) none none
def Request.output (r : Request) (n : Arity) (vec : Option Buffer) (success : Bool) (value : UInt64) :=
  n.frame (vec.map Buffer.owner) (word r.a) (word r.b) (word (if success then 0 else 1)) (word value)

def Request.call (r : Request) (n : Arity) (vec : Option Buffer) (success : Bool) (value : UInt64)
    (final : Memory) (units : Nat) : Adapter.Call :=
  ⟨r.args n,r.mem,r.policy,units,true,r.output n vec success value,final⟩

structure Mutation (arity : Arity) (spec : Request → Adapter.Call) (p : Checked) (proc : CheckedProc) where
  shape : Shape proc false arity.size
  worker : Adapter.Implementation spec p proc

def Mutation.certify? [DecidableEq W] [DecidableEq V] {spec : Request → Adapter.Call}
    (cfg : Adapter.Cases spec K W V p) (proc : CheckedProc) (arity : Arity) :
    Option (Mutation arity spec p proc) :=
  if h : Shape proc false arity.size then (cfg.certify? proc).map (Mutation.mk h) else none

end Vive.Core.Reference.Library.WordVector
