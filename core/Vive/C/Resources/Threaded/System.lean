-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Threaded.Syntax
import Vive.C.Resources.Execute

/-! Associate each entry and internal return label with its enclosing
parsed body and typed release plan. -/
namespace Vive.C.Resources.Threaded

structure Stage where
  loop : Loop
  elem : String
  instructions : Plan

def Stage.vector (body : Stage) := Plan.store body.loop.mode.kind (some body.elem) body.instructions

def Stage.box (body : Stage) := Plan.cell (some body.elem) body.instructions
def Stage.plan (s : Stage) := if s.loop.mode.isCell then s.box else s.vector

structure System where
  name : String
  stages : List Stage

def System.program (s : System) := Program.mk s.name (s.stages.map Stage.loop)

structure Target where
  stage : Stage
  index : Nat
  site : Option Site

def System.which (s : System) (key : Nat) : Option (Nat × Option Site) :=
  if key < s.stages.length then some (key,none)
  else (s.program.sites.find? (fun edge => key == s.stages.length + edge.pc)).map (fun edge => (edge.target,some edge))

def System.target (s : System) (key : Nat) : Option Target := do
  let (i,route) ← s.which key
  return ⟨← s.stages[i]?,i,route⟩

def System.family (s : System) (shapes : List Shape) : Family := fun key => (s.target key).bind fun t => shapes[t.index]?

abbrev System.realizes (s : System) (shapes : List Shape) := s.stages.map Stage.plan = shapes.map Shape.plan

theorem System.source {s : System} (hit : s.target k = some t) : s.stages[t.index]? = some t.stage ∧ s.which k = some (t.index,t.site) := by
  obtain ⟨⟨i,site⟩,where_,got⟩ := Option.bind_eq_some.mp hit
  obtain ⟨stage,body,eq⟩ := Option.bind_eq_some.mp got
  cases Option.some.inj eq
  exact ⟨body,where_⟩

theorem System.safe {s : System} (ok : s.program.closed) (hit : s.target k = some t) : t.stage.loop.safe := by
  apply Program.safe ok
  exact List.mem_map.mpr ⟨_,List.mem_of_getElem? (s.source hit).1,rfl⟩

theorem System.same {s : System} (types : s.realizes shapes) (hit : s.target k = some t) :
    ∃ shape, s.family shapes k = some shape ∧ shape.plan = t.stage.plan := by
  have aligned := congrArg (fun (xs : List Plan) => xs[t.index]?) types.symm
  simp only [List.getElem?_map,(s.source hit).1] at aligned
  obtain ⟨shape,type_,same⟩ := Option.map_eq_some'.mp aligned
  exact ⟨shape,by simp [family,hit,type_],same⟩

theorem System.returns {s : System} (ok : s.program.closed) (hit : s.target k = some t) (edge : t.site = some j) :
    t.stage.loop.dispatch[j.ticket]? = some j.pc := by
  obtain ⟨body,which_⟩ := s.source hit
  rw [edge] at which_
  unfold which at which_
  split at which_
  · cases Option.some.inj which_
  obtain ⟨e,found,same⟩ := Option.map_eq_some'.mp which_
  have eq : e = j := Option.some.inj (Prod.mk.inj same).2
  subst e
  have loc : j.target = t.index := (Prod.mk.inj same).1
  obtain ⟨stage,gets,slot⟩ := Program.destination ok (List.mem_of_find?_eq_some found)
  have fixed : t.stage.loop = stage := by simpa [program,loc,body] using gets
  exact fixed ▸ slot

end Vive.C.Resources.Threaded
