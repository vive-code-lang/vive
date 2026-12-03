-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results.Procedures
import Vive.Compiler.ValueABI.Preflight

/-!
# Canonical successful results of a concrete value worker

After the checked preflight, a second reader follows the successful
body paths. At each return it verifies the declared recursive shape
of the actual public output slots. The theorem produces a value and
its complete canonical encoding, including tags and zero padding.
-/
namespace Vive.Compiler.ValueABI
open Core Reference Reference.Machine

private theorem path_continued (p : Path q point events dest)
    (done : exec graph policy fuel (point.frame q) [] m = .ok result) :
    ∃ k, exec graph policy k (dest.frame q) [] m = .ok result := by
  induction p generalizing fuel with
  | refl => exact ⟨_,done⟩
  | cons step path ih =>
    cases fuel with
    | zero => cases done
    | succ k =>
      rw [exec, step.advance] at done
      exact ih done

namespace Results
variable {sig : Signature env fn} {q : CheckedProc}

def OnSuccess (graph : Checked) (q : CheckedProc) (n : Nat) (output : Shape) (w : Words) :=
  ∀ {policy m fuel final slots},
    exec graph policy fuel (frame q (entryArgs n (n+output.width) w)) [] m = .ok (.returned true slots,final) →
      Encoded output slots n

def Returns (graph : Checked) (sig : Signature env fn) (q : CheckedProc) := ∀ w, OnSuccess graph q sig.inputs.width sig.output w

def site (inputs : Shape) (cursor : Cursor) : Site (inputs.plan 0) :=
  ⟨cursor.pc,Bindings.initial _ cursor.homes⟩

theorem whole (p : Preflight sig q)
    (verified : Produces graph q sig.output sig.inputs.width (site sig.inputs p.continuation)) :
    Returns graph sig q := by
  intro w policy m fuel final slots done
  change exec graph policy fuel (frame q (sig.args w)) [] m = _ at done
  rw [p.entry] at done
  by_cases valid : sig.legal w
  · obtain ⟨_,path,held⟩ := p.enter w valid
    obtain ⟨k,finish⟩ := path_continued path done
    have facts := Known.initial ((sig.inputs.plan_iff sig.parameters.valid).mpr valid) held
    exact verified facts finish
  · obtain ⟨stop,path,ret⟩ := p.rejected w valid
    obtain ⟨k,finish⟩ := path_continued path done
    cases k <;> simp [exec,Point.frame,advance,ret,pure,Except.pure,bind,Except.bind,throw] at finish

def postflight (graph : Checked) (p : Preflight sig q) (available : Contracts graph := {}) :
    Verdict (PLift (Returns graph sig q)) := do
  let proof ← check graph q sig.output sig.result.valid sig.inputs.width (site sig.inputs p.continuation) available sig.inputs
  return ⟨whole p proof.down⟩

/-- A packaged worker receives a value prevalidated by its wrapper.
The same result checker can start at the worker's first instruction. -/
def conditional (graph : Checked) (q : CheckedProc) (inputs output : Shape)
    (declared : inputs.valid) (result : output.valid)
    (raw : WordFrame q.decl inputs.width output.width) (available : Contracts graph := {}) :
    Verdict (PLift (∀ w, inputs.legal w 0 → OnSuccess graph q inputs.width output w)) := do
  let s := site inputs (initial q.decl inputs.width)
  let proof ← check graph q output result inputs.width s available inputs
  return ⟨by
    intro w valid policy m fuel final slots done
    rw [← raw.1] at done
    have held := start_knows (w := w) (q := q) inputs.width (by have := raw.1; omega)
    have facts := Known.initial ((inputs.plan_iff declared).mpr valid) held
    exact proof.down facts done⟩

end Results
end Vive.Compiler.ValueABI
