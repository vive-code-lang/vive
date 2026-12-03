-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Motion.Point
import Vive.C.Scalar.Profiles.Points

namespace Vive.C.Objects.Motion
open Machine (Code)

abbrev Site (p : Plan) (h : Body) (c : Code) (l : String) :=
  Point p h l (h.fetch l) (Group.lookup c (p.label l))

structure Pair (h : Body) (c : Code) where
  plan : Plan
  params : h.code.worker.params = c.worker.params
  locals : h.code.worker.locals = c.worker.locals
  entry : plan.label h.code.worker.entry = c.worker.entry
  initial : plan.need h.code.worker.entry = {}
  site : ∀ l, Site plan h c l

theorem Pair.vars (p : Pair h c) : h.code.worker.vars = c.worker.vars := by
  rw [Scalar.Worker.vars,Scalar.Worker.vars,p.params,p.locals]

def same (h : Body) (base : h.inner = none) : Pair h h.code :=
  ⟨ordinary,rfl,rfl,rfl,rfl,fun l => by
    unfold Site
    simp only [Body.fetch,base,ordinary,id_eq]
    cases Group.lookup h.code l with
    | none => exact .absent
    | some _ => exact .direct (.same rfl)⟩

private def check (p : Plan) (h : Body) (c : Code) : Scalar.Profiles.Reader (fun l _ _ => Site p h c l) := fun l _ _ =>
  match a : h.fetch l, b : Group.lookup c (p.label l) with
  | some raw,some stmt => do
    let ok ← checkPoint p h l raw stmt
    return ⟨by simpa [Site,a,b] using ok.down⟩
  | _,_ => none

private def loop (h : Body) (c : Code) (hot cold : Region) (read : h.inner = some hot) : Except String (Pair h c) := do
  let p := propose h.code.worker.vars hot cold
  if shared : h.code.worker.params = c.worker.params ∧ h.code.worker.locals = c.worker.locals ∧
      p.label h.code.worker.entry = c.worker.entry ∧ p.need h.code.worker.entry = {} ∧ Group.lookup c "" = none then
    let cases_ ← Scalar.Profiles.points hot.worker cold.worker p.label "unproved cached word" (check p h c)
    let ⟨params,locals,entry,initial,missing⟩ := shared
    return ⟨p,params,locals,entry,initial,by
      intro l
      cases code : hot.worker.fetch l with
      | some node =>
        obtain ⟨_,_,ok⟩ := cases_.down l node code
        exact ok
      | none =>
        have absent : p.label l = "" := by
          change Scalar.Motion.coordinate hot.worker cold.worker l = _
          rw [Scalar.Motion.coordinate,code]
        unfold Site
        simp only [absent,missing,Body.fetch,read,Region.fetch,code,Option.bind_none]
        exact .absent⟩
  else throw s!"{c.worker.name}: incompatible object frame or unproved motion input"

def inspect (h c : Code) (builds : h.worker = c.worker → h = c) : Except String (Pair (ofCode h) c) :=
  match read : (ofCode h).inner with
  | none =>
    if body : h.worker = c.worker then .ok ((builds body) ▸ same (ofCode h) read)
    else .error s!"{h.worker.name}: unrecognized changed C worker"
  | some r => do
    let some orig := physical c.worker | throw s!"{c.worker.name}: missing ordinary loop"
    loop (ofCode h) c r orig read

end Vive.C.Objects.Motion
