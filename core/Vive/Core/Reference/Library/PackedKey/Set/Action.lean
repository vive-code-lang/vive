-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Set.Model
import Vive.Core.Reference.Library.OwnerSet.Erase
import Vive.Core.Reference.Library.WordSet.Read.Update

namespace Vive.Core.Reference.Library.PackedKey.Member
open Adapter
open WordSet.Read
abbrev Request := PackedKey.Set.Request
inductive Kind where | get | take | erase
def Kind.op : Kind → WordSet.Read.Query
  | .get => .get | .take => .take | .erase => .erase

def spec (k : Kind) (x : Request) : Call :=
  let q := WordSet.Read.spec k.op x.base
  let needle := Bytes.view x.r.view
  {q with args:=q.args.set! 1 needle,out:=q.out.set! 1 needle,units:=x.work}
def has (x : Request) := x.base.has
abbrev Input := Sample has
def sample (x : Input b) : WordSet.Read.Input b Key := ⟨x.val.base,x.property⟩

def env (b : Bool) (x : Input b) : Env Mark Data :=
  let e := model x.val.base
  {e with object:=fun k => if k=.needle then .byteView x.val.r.view else e.object k,units:=x.val.work}
abbrev world (b : Bool) := World.structured (env b)

def bytes : WordSet.Read.Slot := .object (.atom .needle)
def pattern (k : Kind) (b : Bool) : Pattern Mark Part :=
  let q := WordSet.Read.pattern k.op b
  {q with args:=q.args.set! 1 bytes,out:=q.out.set! 1 bytes}

theorem meaning (k : Kind) (b : Bool) (x : Input b) :
    (pattern k b).eval (world b x)=spec k x.val := by
  have hit : x.val.base.has=b := x.property
  have e : (owner b).value (model x.val.base)=(WordSet.erase x.val.base.t x.val.base.key).owner :=
    deleted b (sample x)
  simp only [spec,WordSet.Read.spec,WordSet.Read.body,final,hit,←e]
  cases k <;>cases b <;>rfl

def probe (b : Bool) : WordSet.Read.Frame :=
  #[val true (owner false),bytes,opts b (reg .ptr),opts b (reg .idx),opts b (held true)]

theorem lookup (x : Input b) : x.val.result=⟨b,(world b x).slots (probe b),x.val.r.mem⟩ := by
  unfold PackedKey.Set.Request.result PackedKey.Set.Request.answer
  cases b
  · rw [show x.val.base.index=none from absent (sample x)];rfl
  · have index : x.val.base.index=some (idx x.val.base) := found_ (sample x)
    have key := x.val.base.matched index
    rw [index]
    change Adapter.Flow.End.mk true (x.val.args (word (predWord x.val.base)) (word (idx x.val.base).toUInt64)
      (some (ContentKey.view (x.val.base.t.get (idx x.val.base))))) x.val.r.mem=_
    rw [key];rfl

end Vive.Core.Reference.Library.PackedKey.Member
