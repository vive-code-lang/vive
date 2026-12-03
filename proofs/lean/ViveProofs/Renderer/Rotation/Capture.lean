-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Rotation.Effect
import Vive.C.Scalar.Rotation.Parser

/-! Read back both compiler feature decisions from the supplied C.
    The target assignment that follows the conditional prefix is
    checked in each profile as well. -/
namespace ViveProofs.Renderer.Rotation
open Vive.Core Native
open MaskedRotate (Run)
open Vive.C.Scalar (Store Address Expr State)
open Vive.C.Scalar.Rotation (Code Profile parse)
open Renderer.Workers (WordVal)
variable {addr : Address} {s : Store} {run : Run} {a b : UInt64} {ps : Dests} {src : String}
variable {inputs : Expr × Expr} {yes : Nat}

def Dests.code (ps : Dests) (run : Run) (profile : Profile) (inputs : Expr × Expr) (yes : Nat) : Code :=
  let fast := ps.body run profile.native inputs.1 inputs.2
  let fallback := Words.Emission.fragment ⟨inputs.1,inputs.2,ps.first.place⟩ (shift run.leftFirst) yes
  ⟨if profile.fast then some fast else none,fallback⟩

abbrev Captured (run : Run) (ps : Dests) (inputs : Expr × Expr) (yes : Nat) (src : String) :=
  ∀ fast native_ : Bool, parse run.width run.leftFirst ⟨fast,native_⟩ src = some (ps.code run ⟨fast,native_⟩ inputs yes)

def chosen (run : Run) (profile : Profile) (a b : UInt64) (known : Expr → Bool) :=
  profile.fast && Guard.decision run.width run.leftFirst profile.native a b known

def outcome (run : Run) (ps : Dests) (yes : Nat) (s : Store) (addr : Address) (v : Values) (fast : Bool) : Vive.C.Scalar.Exit :=
  if fast then ⟨Vive.C.label run.finish,ps.final addr s v⟩ else ⟨Vive.C.label yes,ps.first.save addr s v.first⟩

def exec (w : WordWidth) (left : Bool) (profile : Profile) (src : String) (addr : Address) (s : Store) (known : Expr → Bool) :=
  (parse w left profile src).bind (·.exec w addr s known)

private theorem fallback (can : ps.ready addr s) (hx : WordVal ((State.enter [] s).lookup addr) inputs.1 a)
    (hn : WordVal ((State.enter [] s).lookup addr) inputs.2 b) :
    (ps.code run profile inputs yes).fallback.exec addr s = some (outcome run ps yes s addr (values run a b) false) := by
  obtain ⟨t,eval⟩ := Words.binary_exact (shift run.leftFirst) hx hn
  have ready := can ps.first (by simp [Dests.all])
  exact Words.Width.assign (k := exitTo (Vive.C.label yes)) ⟨t,_,eval,Words.Width.convert _ _⟩ ready

theorem Captured.effect (captured : Captured run ps inputs yes src) (small : run.width ≠ .u64)
    (can : ps.ready addr s) (sep : ps.apart addr) (hx : Setup.Param s addr inputs.1 a)
    (hn : Setup.Param s addr inputs.2 b) :
    exec run.width run.leftFirst profile src addr s known =
      some (outcome run ps yes s addr (values run a b) (chosen run profile a b known)) := by
  cases profile with
  | mk fast native_ =>
    have same : Vive.C.Scalar.Rotation.state s [] = State.enter [] s := by simp [Vive.C.Scalar.Rotation.state,State.enter]
    have lx := hx []
    have ln := hn []
    rw [same] at lx ln
    have cold := fallback (profile := ⟨fast,native_⟩) (run := run) (yes := yes) can lx ln
    rw [exec,captured fast native_,Option.some_bind]
    cases fast
    · exact cold
    have h := ps.effect (run := run) (native_ := native_) (known := known)
      (fallback := (ps.code run ⟨true,native_⟩ inputs yes).fallback.exec addr) small can sep hx hn
    change (ps.body run native_ inputs.1 inputs.2).eval run.width addr s known ((ps.code run ⟨true,native_⟩ inputs yes).fallback.exec addr ·) = _
    rw [h]
    unfold chosen
    cases Guard.decision run.width run.leftFirst native_ a b known
    · exact cold
    · rfl

end ViveProofs.Renderer.Rotation
