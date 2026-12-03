-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Product.Emission.Issue
import ViveProofs.Renderer.Product.Source

/-! The two projections are taken from the immutable temporary, so
    overwriting an input register cannot change the second result. -/
namespace ViveProofs.Renderer.Product.Emission
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar
open ScalarC.Product (captured)
open Renderer.Workers (WordVal)
open Words.Width (rep kept)
open Renderer.Statement (plain)
variable {loc : Locations} {addr : Address} {store : Store} {a b : UInt64}

private theorem still_writable (hi : Writable store addr h r) (lo : Writable store addr l t) :
    Writable (written store addr h r n) addr l t := by
  obtain ⟨u,first⟩ := hi
  obtain ⟨v,last⟩ := lo
  by_cases same : addr h = addr l
  · rw [same,last] at first
    have eq := congrArg Cell.ty (Option.some.inj first)
    cases CType.fixed.inj eq
    exact ⟨some n,by simp [written,put,same]⟩
  · exact ⟨v,by simp [written,put,same,last]⟩

def save (store : Store) (addr : Address) (p : Place) (small : Bool) (v : UInt64) :=
  written store addr p (rep small) (kept small v)

def Locations.result (loc : Locations) (store : Store) (addr : Address) (smallH smallL : Bool) (a b : UInt64) :=
  save (save store addr loc.high smallH (Product.upper a b)) addr loc.low smallL (a*b)

private theorem assign {s : State} (u : WordVal (s.lookup addr) source a)
    (ready : Writable s.store addr dst (rep low_)) :
    (Action.assign (.outer dst) source).exec addr k s =
      k {s with store := save s.store addr dst low_ a} :=
  Words.Width.assign ⟨.u64,a.toNat,u,Words.Width.convert _ _⟩ ready

theorem Locations.effect (hx : WordVal ((State.enter [.uwide] store).lookup addr) loc.left a)
    (hy : WordVal ((State.enter [.uwide] store).lookup addr) loc.right b)
    (h : Writable store addr loc.high (rep smallH)) (l : Writable store addr loc.low (rep smallL)) :
    (loc.fragment next_).exec addr store = some ⟨Vive.C.label next_,loc.result store addr smallH smallL a b⟩ := by
  obtain ⟨temps,init,parts⟩ := initialized hx hy
  let mid := save store addr loc.high smallH (Product.upper a b)
  have ok : Writable mid addr loc.low (rep smallL) := still_writable h l
  simp only [Locations.fragment,block,Fragment.exec_specified,execute_cons,execute_nil]
  rw [init,execute_cons,assign (parts store).1 h,execute_cons,assign (parts mid).2 ok,execute_nil]
  rfl

theorem Issued.effect (certificate : Issued e pair x y stmt loc)
    (hx : WordVal ((State.enter [.uwide] store).lookup addr) loc.left a)
    (hy : WordVal ((State.enter [.uwide] store).lookup addr) loc.right b)
    (h : Writable store addr loc.high (rep (e.lowWords.contains pair.high)))
    (l : Writable store addr loc.low (rep (e.lowWords.contains pair.low))) :
    execText (plain uses stmt) addr store =
      some ⟨Vive.C.label pair.finish,loc.result store addr (e.lowWords.contains pair.high) (e.lowWords.contains pair.low) a b⟩ := by
  rw [execText,(certificate.captures uses).parse]
  exact Locations.effect hx hy h l

end ViveProofs.Renderer.Product.Emission
