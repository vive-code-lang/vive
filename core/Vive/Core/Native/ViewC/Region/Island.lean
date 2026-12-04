-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Region.Body
import Vive.Core.Native.ViewC.Providers.Protocol
import Vive.C.Views.Region.Program

/-!
# Evidence for replacing one complete invocation

Each selected ordinary worker is associated with the guard in its
own original definition. The entry position is distinct from all
internal successors. The region's ordinary code uses local scalar
operations and the selected numerical handler. These properties
support composing its verified summary with the saved caller.
-/

namespace Vive.Core.Native.ViewC.Region

open C.Views.Region (Kernel Routine Routed)
open ViewC.Group (Member)
open Reference.Ambient.Region (Plan Code)

def localOp : Op → Bool
  | .set .. | .bin .. | .drop .. | .byteLoad .. | .byteStore .. | .scalar .. | .cmp .. => true
  | _ => false

def internal (key : String) (i : Instr) : Prop :=
  match i with
  | .ret _ | .fault => True
  | .jump n => n ≠ 0
  | .step op y n => y ≠ 0 ∧ n ≠ 0 ∧ (localOp op ∨ ∃ args, op = .call key [] args [])

def localCall (key : String) : Op → Bool
  | .call target [] _ [] => target == key
  | _ => false

def remains (key : String) : Instr → Bool
  | .ret _ | .fault => true
  | .jump n => n != 0
  | .step op y n => y != 0 && n != 0 && (localOp op || localCall key op)

def island (q : CheckedProc) (key : String) : Prop :=
  q.code.toList.all (remains key) ∧ ∀ i ∈ List.range q.code.size, C.label i = C.label 0 → i = 0

instance : Decidable (island q key) := by unfold island; infer_instance

def Ready (f : Member p ds) (k : Kernel) : Prop :=
  (∀ r ∈ k.data.samples, (recipe k.data).args[r.stream]? = some .view) ∧
  (C.Views.word32 f.worker.vars k.data.output → k.data.p = .binary32)

instance : Decidable (Ready f k) := by unfold Ready; infer_instance

def homes (f : Member p ds) : Routine → Prop
  | .reduce k => Ready f k
  | .rows .. =>
    C.Views.word32 f.worker.vars 4 = false ∧ (f.worker.vars[1]?).map (·.mode.kind) = some (.bytes true)

instance : Decidable (homes f r) := by cases r <;> unfold homes <;> infer_instance

structure CheckedBody (f : Member p ds) (r : Routine) where
  body : Body p f.proc r
  valid : r.valid
  isolated : island f.proc (cycle body).key
  declared : FloatingC.Hosted.Declared p (cycle body).callee.decl
  slots : homes f r

structure Target (f : Member p ds) (e : Routed u f.worker.name) extends CheckedBody f e.routine where
  original : e.binding.ordinary = f.definition.text
  direct : f.definition.func.forward.isNone
  formals : e.binding.params = f.worker.params

def target (f : Member p ds) (e : Routed u f.worker.name) : Result (Target f e) := do
  let some a := body? p f.proc e.routine | throw s!"{f.key.1}: different region recipe"
  if origin : e.binding.ordinary = f.definition.text ∧ f.definition.func.forward.isNone ∧ e.binding.params = f.worker.params then
    if ok : island f.proc (cycle a).key ∧ FloatingC.Hosted.Declared p (cycle a).callee.decl ∧ homes f e.routine then
      return ⟨⟨a,e.binding.valid,ok.1,ok.2.1,ok.2.2⟩,origin.1,origin.2.1,origin.2.2⟩
    throw s!"{f.key.1}: unsupported reduction frame"
  throw s!"{f.key.1}: different ordinary region entry"

abbrev All (u : C.TranslationUnit) (fs : List (Member p ds)) :=
  ∀ f ∈ fs, ∀ e, C.Views.Region.route u f.worker.name = some e → Nonempty (Target f e)

def check (u : C.TranslationUnit) : (fs : List (Member p ds)) → Result (PLift (All u fs))
  | [] => .ok ⟨by simp [All]⟩
  | f::rest => do
    let after ← check u rest
    match hit : C.Views.Region.route u f.worker.name with
    | none =>
      return ⟨by
        rintro x used e pick
        rcases List.mem_cons.mp used with rfl | use_
        · rw [hit] at pick; contradiction
        · exact after.down _ use_ e pick⟩
    | some e =>
      let a ← target f e
      return ⟨by
        rintro x used e' pick
        rcases List.mem_cons.mp used with rfl | use_
        · cases Option.some.inj (hit.symm.trans pick); exact ⟨a⟩
        · exact after.down _ use_ e' pick⟩

end Vive.Core.Native.ViewC.Region
