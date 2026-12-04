-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Schedule
import ViveProofs.Renderer.Ordered.Boundary
import ViveProofs.Renderer.Peeling.Edges

/-! An additional physical C block leaves the ordinary objects
    intact and reaches a proved label. It can initialize captured
    words, dispatch into a counted version or advance its latch. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
variable {p : Plan} {view : Scoped.View} {s : Store}

private abbrev Active (p : Plan) (pc : String) (a : Address) (s : Store) :=
  Ready p.keys (p.need pc) a s ∧ Ordered.Timed (p.time pc) a s

private theorem setup (check : Stage p view.inner pc next xs) (hidden : Hidden view p.keys) (live : Active p pc view.inner s) :
    ∃ out, view.cut out.store = view.cut s ∧ Active p out.label view.inner out.store ∧
      (fragment xs next).exec view.inner s = some out := by
  cases check with
  | ordinary writes time =>
    obtain ⟨t,eq,ready,hit⟩ := batch (next := next) writes hidden live.1
    exact ⟨⟨next,t⟩,eq,⟨ready,Ordered.reached time live.2 hit⟩,hit⟩
  | opened r ok values =>
    obtain ⟨first,safe,cover,none_,phase⟩ := ok
    obtain ⟨t,eq,held,path⟩ := Ordered.preflight first hidden live.1
    rcases path with stop | ⟨begin_,granted,go⟩
    · refine ⟨⟨r.fallback,t⟩,eq,⟨⟨held.1,enough cover held.2⟩,?_⟩,?_⟩
      · rw [none_]; exact True.intro
      · rw [Fragment.exec_specified,Vive.C.Scalar.Ordered.Front.body,execute_append,stop]
        rfl
    · obtain ⟨u,same,ready,clock,done⟩ := Ordered.boundary (op := .reset) safe values hidden begin_ granted
      refine ⟨⟨next,u⟩,same.trans eq,⟨ready,by rwa [phase]⟩,?_⟩
      rw [Fragment.exec_specified,Vive.C.Scalar.Ordered.Front.body,execute_append,go]
      exact done _
  | advance c ops ok values =>
    obtain ⟨safe,now,phase⟩ := ok
    have prev := live.2
    rw [now] at prev
    obtain ⟨t,eq,ready,clock,done⟩ := Ordered.boundary (op := .tick) safe values hidden prev live.1
    exact ⟨⟨next,t⟩,eq,⟨ready,by rwa [phase]⟩,done _⟩

structure Live (p : Plan) (pc : String) (a : Address) (s : Store) : Prop where
  ready : Ready p.keys (p.need pc) a s
  time : Ordered.Timed (p.time pc) a s
  reachable : p.possible pc = true

theorem prepare (check : Stage p view.inner pc next xs) (edges : p.exits pc (.transfer (fragment xs next)))
    (hidden : Hidden view p.keys) (live : Live p pc view.inner s) :
    ∃ out, view.cut out.store = view.cut s ∧ Live p out.label view.inner out.store ∧
      (fragment xs next).exec view.inner s = some out := by
  obtain ⟨out,eq,⟨r,t⟩,run_⟩ := setup check hidden ⟨live.ready,live.time⟩
  have reach := (edges _ (Peeling.edge run_)).resolve_right (feasible live.ready.2 run_)
  exact ⟨out,eq,⟨r,t,reach⟩,run_⟩

end ViveProofs.Renderer.Motion
