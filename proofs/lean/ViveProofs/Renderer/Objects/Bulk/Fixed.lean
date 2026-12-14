-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Fill

namespace ViveProofs.Renderer.Objects.Bulk
open Vive C.Objects C.Objects.Bulk Machine
open C.Scalar (Expr)
variable {p : Fixed c g} {j : Job} {s : Slots} {base : Bases} {m : Memory}

private theorem initEval {e : Expr} (ok : initializer e = some n) (get : C.Scalar.Lookup) :
    e.eval get = some n := by
  cases e <;> try contradiction
  case literal t k => simpa only [initializer,Expr.eval] using ok
  case cast ty expr =>
    cases hit : initializer expr with
    | none => simp [initializer,hit] at ok
    | some v => simpa [Expr.eval,initEval hit get,initializer,hit] using ok

private theorem ty (p : Fixed c g) : numeric c.worker.vars p.tmp = some (ctype p.kind) := by
  rw [p.tKind,p.output]
  rfl

private def payload (p : Fixed c g) := storedBytes p.kind p.seed
private def scalarItem (p : Fixed c g) := Machine.converted (ctype p.kind) p.value.val

private theorem staged (p : Fixed c g) (temp : p.temp < s.size) :
    (env c.worker.vars (s.set! p.temp (some (scalarItem p))) base).bytes p.tmp (some p.kind) = some (payload p) := by
  let t := s.set! p.temp (some (scalarItem p))
  have got : Machine.get c.worker.vars t p.tmp = some (scalarItem p) := by
    simp [Machine.get,t,p.tHome,Array.set!_eq_setIfInBounds,temp]
  have direct : lookup c.worker.vars t (.outer p.tmp) = scalar c.worker.vars t p.tmp := by
    have h := p.tempDirect
    generalize p.tmp = home at h ⊢
    cases home <;> first | rfl | contradiction
  change (env c.worker.vars t base).bytes _ _ = _
  simp only [Inputs.bytes,env,Expr.eval,direct,scalar,ty p,got,scalarItem,Machine.converted,
    contents,bind,Option.bind,Option.map,pure]
  change some (storedBytes p.kind p.value) = some (storedBytes p.kind p.seed)
  simp only [storedBytes,p.cell]

private theorem stagePath (p : Fixed c g) (temp : p.temp < s.size) :
    Path c base ⟨p.start,s,m⟩ ⟨p.store,s.set! p.temp (some (scalarItem p)),m⟩ := by
  apply walk p.assign
  simp [Block.eval,initEval p.eval,put,guard,ty p,Machine.set,p.tHome,temp,scalarItem]

theorem fixedShortcut (p : Fixed c g) (same : j.src = j.dst) (width : j.width = g.width)
    (pos : Progress p.toCounter j s j.first) (fits : j.active → j.clipped.FillFits m) :
    Shortcut c g base [] s m := by
  have ready : (p.toCounter.paint (.literal p.kind p.seed)).prepare c.worker.vars s g.src =
      some (supplied p.toCounter (some (scalarItem p)) s) := by
    simp [Paint.prepare,guard,Counter.paint,p.staged.1,Machine.set,p.tHome,pos.temp,supplied,scalarItem,Machine.converted,p.cell]
  apply paintShortcut p.fill (buf := payload p) rfl ready (fun _ => p.staged) same width pos fits
  intro h k t hit now _
  have size : p.shape.layout.size ≤ (payload p).size := by simp [payload,p.size,p.width]
  have at_ := now.read p.staged (scalarItem p)
  have wr := paintStep (p := p.toCounter) h width hit size at_.output (at_.index base)
    (by simpa [p.output] using staged p (base := base) now.temp)
  apply (stagePath p now.temp).trans
  apply walk p.write
  simp only [Block.eval,wr,Option.map,supplied,Option.elim]

end ViveProofs.Renderer.Objects.Bulk
