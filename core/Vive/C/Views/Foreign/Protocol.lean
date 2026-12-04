-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Ambient.Program

/-! The external ABI determines the provider interface. Word-only
    providers exchange staged words. A borrowed descriptor grants
    access to its bytes for the duration of the call. Numerical
    handlers may also observe the calling thread’s environment. -/
namespace Vive.C.Views.Foreign

inductive Protocol where
  | words
  | borrowed
  | ambient
  deriving DecidableEq

namespace Protocol

abbrev Argument : Protocol → Type
  | .words => Scalar.Foreign.Words
  | .borrowed => Input
  | .ambient => Ambient.Input

abbrev Answer : Protocol → Type
  | .words => Scalar.Foreign.Reply
  | .borrowed => Output
  | .ambient => Ambient.Output

abbrev Host (p : Protocol) (σ : Type) := Scalar.Foreign.Host σ p.Argument p.Answer
abbrev Service (p : Protocol) (σ : Type) := Scalar.Foreign.Service σ p.Argument p.Answer

def offer (p : Protocol) (ds : List String) (arch : ByteIO.Host := Packed.portable) :
    Provider.Offer p.Argument p.Answer :=
  match p with
  | .words => fun w f ks => Provider.effect ds w f ks arch
  | .borrowed => fun w f ks => effect ds w f ks arch
  | .ambient => fun w f ks => Ambient.effect ds w f ks arch

def move (p : Protocol) (ds : List String) (arch : ByteIO.Host := Packed.portable) :=
  Provider.dispatchFor (p.offer ds arch) arch

def drive (p : Protocol) (ds : List String) (svc : p.Service σ) (sym : String) (args : Slots) (m : Heap)
    (st : σ) (fuel : Nat) (arch : ByteIO.Host := Packed.portable) :=
  Scalar.Foreign.drive (p.move ds arch) svc fuel (Provider.start ds sym args m,st)

end Protocol
end Vive.C.Views.Foreign
