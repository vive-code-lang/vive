-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Shared.Execution
import ViveProofs.Renderer.Groups

/-! Transport the compiler's selected source through optimization
    and the parsed scalar definitions to actual shared objects. -/
namespace ViveProofs.Renderer.Shared
open Vive.Core Reference
open Vive.C.Scalar
open Vive.Compiler.Rendered.Groups (Chain)
open Renderer.Optimization (Inputs Completed)
variable {p t : Checked} {u : Vive.C.TranslationUnit} {root symbol : String} {store : Store}

theorem group (chain : Chain p t root symbol u mode) (bound : Bounded chain.image.root.worker.vars.length store) (fuel) :
    Related (Shared.Frame.root chain.image.root.worker.vars.length)
      (Shared.call u.definitions symbol fuel store) (Program.invoke u.definitions symbol fuel store) :=
  invokes (Groups.root_resolved chain.image) bound

theorem source_to_c (chain : Chain p t root symbol u mode) (bound : Bounded chain.image.root.worker.vars.length store)
    (inputs : Inputs chain args) (init : Groups.Initial chain store args)
    (done : Completed p chain.original policy args m out final) :
    final = m ∧ ∃ fuel ok dest, Shared.call u.definitions symbol fuel store = .returned ok dest ∧
      Groups.Represents chain out ok dest := by
  obtain ⟨same,n,ok,dest,got,view⟩ := Groups.source_to_c chain inputs init done
  exact ⟨same,n,ok,dest,(group chain bound n).same_result.mpr got,view⟩

theorem c_to_source (chain : Chain p t root symbol u mode) (bound : Bounded chain.image.root.worker.vars.length store)
    (inputs : Inputs chain args) (init : Groups.Initial chain store args)
    (ran : Shared.call u.definitions symbol fuel store = .returned ok dest) (policy : RunPolicy) (m : Memory) :
    ∃ out, Completed p chain.original policy args m out m ∧ Groups.Represents chain out ok dest :=
  Groups.c_to_source chain inputs init ((group chain bound fuel).same_result.mp ran) policy m

theorem defined (chain : Chain p t root symbol u mode) (bound : Bounded chain.image.root.worker.vars.length store)
    (init : Groups.Initial chain store args) (fuel : Nat) : Shared.call u.definitions symbol fuel store ≠ .undefined :=
  fun bad => Groups.defined chain init {} {} fuel ((group chain bound fuel).same_undefined.mp bad)

end ViveProofs.Renderer.Shared
