-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Bindings
import ViveProofs.Renderer.Motion.Aliases

/-! If a temporary is assigned a total word expression, its new
    value equals that expression in the resulting store whenever
    its dependencies are distinct from the written object. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
variable {w : Worker} {s : Store} {n : Need} {a : Address}

theorem cells (facts : Facts n a s) : Full a s n.cells := by
  intro p hp
  rcases List.mem_append.mp hp with supplied | found
  · exact facts.inputs p supplied
  · obtain ⟨m,hm,at_⟩ := List.mem_flatMap.mp found
    rcases List.mem_cons.mp at_ with rfl | dep
    · obtain ⟨v,val,_⟩ := (facts.saved m hm).value
      exact ⟨v,val⟩
    · exact (facts.saved m hm).full _ dep

theorem recorded (typed : Peeling.Declared w s) (facts : Facts n w.address s)
    (take : recorded? w n (.transfer f) = some m) (ran : f.exec w.address s = some out) :
    Stored w.address out.store m := by
  obtain ⟨⟨m,proof⟩,_,rfl⟩ := Option.map_eq_some'.mp take
  cases proof with
  | write _ _ known =>
    have supply : Full w.address s (sources m.expr) := fun x hx => cells facts _ (known.2 x hx).1
    have same : Same w.address s out.store (sources m.expr) := by
      intro x hx
      apply Peeling.preserved _ ran
      simpa [Vive.C.Scalar.Peeling.Stable,Vive.C.Scalar.Peeling.writes,Vive.C.Scalar.Peeling.target,Memo.assign]
        using (known.2 x hx).2
    obtain ⟨v,hv⟩ := total (ops := .specified) m.safe supply
    obtain ⟨val,ev,got⟩ := assigned_value typed known.1 ran
    cases Option.some.inj (hv.symm.trans ev)
    exact ⟨stable_inputs same supply,v,by simpa [Words.number,intWord_nat] using got,(expression same).trans hv⟩

end ViveProofs.Renderer.Motion
