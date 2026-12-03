-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Emission.Effect
import ViveProofs.Renderer.IntegerSource.Block

/-! Straight-line word computations in the scalar instruction renderer.
    These results apply in every branch-target environment. -/
namespace ViveProofs.Renderer.Words.Emission
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar
open ScalarC.Workers (Formula wordBinary)
open ScalarC (homes)
open Renderer.Statement (plain)
open IntegerSource (Captured Code)
open Vive.C (label)
open Readback (Prefix)
variable {e : Emitter} {pc dst yes no : Nat} {x y : Arg} {f : Bin}

theorem read_line (place_ : Renderer.Operands.Simple dest (.load dst_)) (expr_ : Renderer.Operands.Phrase n rhs term)
    (high : 1 ≤ n) (yes : Nat) :
    Captured (plain uses (line dest rhs yes)) ⟨[],[.assign dst_ term],label yes⟩ := by
  have body := (Code.assign place_ expr_ high).finish yes
  simpa only [line,Statement.append,Statement.append_text,Statement.text,Statement.jump,Vive.C.go,
    IntegerSource.jump,String.append_assoc] using body

theorem captures (prefix_ : Prefix e.layout.namePrefix) :
    ∃ args, (homes e).operands x y dst = some args ∧
      ∀ uses, Captured (plain uses (assignment e f dst x y yes)) (fragment args f yes) := by
  obtain ⟨a,b,ax,by_,text⟩ := Readback.operands prefix_ f e x y
  obtain ⟨_,dst_,place_,loc⟩ := Operands.place_present e dst
  refine ⟨⟨a,b,dst_⟩,by simp [ScalarC.Homes.operands,ax,by_,loc],?_⟩
  intro uses
  exact read_line place_.simple text (Readback.positive f) yes

theorem issued (prefix_ : Prefix e.layout.namePrefix) (path : ordinary e pc dst f x y yes) :
    ∃ stmt args, Instructions.emitOp e plans pc (.bin f dst x y) yes no body gate fp window = .ok stmt ∧
      (homes e).operands x y dst = some args ∧ ∀ uses, Captured (plain uses stmt) (fragment args f yes) := by
  obtain ⟨args,link,text⟩ := captures prefix_
  exact ⟨_,args,emits path,link,text⟩

variable {result : UInt64}
variable {store : Store} {addr : Address} {slots : Slots}

/-- The destination may be one of the two source registers. The
    input values are read from the original store before the write. -/
theorem step (prefix_ : Prefix e.layout.namePrefix) (path : ordinary e pc dst f x y yes)
    (site : e.proc.code[pc]? = some (.step (.bin f dst x y) yes no))
    (live : OperandValues (homes e) ((State.enter [] store).lookup addr) slots (.binary f x y))
    (loc : (homes e).place dst = some out) (dest : Writable store addr out IntDomain.word.rep)
    (got : value slots (.binary f x y) = .ok result) :
    advance graph policy ⟨e.proc,pc,slots⟩ [] m = .ok (.next ⟨e.proc,yes,slots.set! dst (some (.word result))⟩ [] m) ∧
    (Instructions.emitOp e plans pc (.bin f dst x y) yes no body gate fp window).map
      (fun stmt => execText (plain uses stmt) addr store) =
      .ok (some ⟨label yes,written store addr out IntDomain.word.rep result.toNat⟩) := by
  refine ⟨formula_advance (f := .binary f x y) site got,?_⟩
  obtain ⟨args,link,text⟩ := captures (x := x) (y := y) (dst := dst) (yes := yes) (f := f) prefix_
  have eq := Option.some.inj ((Renderer.operands link).2.2.symm.trans loc)
  subst out
  rw [emits path]
  change Except.ok (execText _ _ _) = _
  simp only [execText,(text uses).parse,Option.bind_eq_bind,Option.some_bind,stores link live dest got]

end ViveProofs.Renderer.Words.Emission
