-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Layout.Output
import ViveProofs.Expressions.Results

/-!
# The source domain of a published host result

A successful report publishes the named lanes of a logical
packet satisfying the declared Surface result shape. With the
packet ABI the published words themselves satisfy the shape.
A split ABI selects the success positions of the logical value
in the declared output order.
-/
namespace ViveProofs.Expressions.PublicDomains
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical (Packet Shape Encoding ABI Split)
open Vive.Compiler.Correspondence.Lexical.Results (Holds)
open ViveProofs.Scheduling.Lexical


abbrev Interface := Host.Layout.Signature

def interface (d : Proc) (encoding : Encoding) : Interface :=
  ⟨(d.args.filter Slot.live).length,encoding,(d.args.filter (!·.live)).map (fun s => s.name)⟩

def Published (ann : Result Shape) (view : Interface) (r : RunReport) :=
  ∃ ws, Holds ann ws ∧ view.encoding.flag (some ws) = true ∧
    r.outputs = Host.Layout.outputs view.encoding view.inputs ws 0 view.names ∧
    (view.encoding = .packet → r.outputs.map Prod.snd = ws)

theorem Published.packet (ok : Published ann view r) (plain : view.encoding = .packet) :
    Holds ann (r.outputs.map Prod.snd) := by
  obtain ⟨_,good,_,_,eq⟩ := ok
  rwa [eq plain]

private theorem suffix (labels : List String) (ws : Packet) (keep : i+labels.length = ws.length) :
    (Host.Layout.outputs .packet base ws i labels).map Prod.snd = ws.drop i := by
  induction labels generalizing i with
  | nil => simp [Host.Layout.outputs,←keep]
  | cons s labels ih =>
    have hit : i < ws.length := by simp at keep; omega
    have eq := ih (i := i+1) (by simp at keep; omega)
    rw [List.drop_eq_getElem_cons hit]
    simp [Host.Layout.outputs,Encoding.position,show base+i-base = i by omega,getElem?_pos ws i hit,eq]

theorem recorded {report : RunReport} {view : Interface} {answer : Option Packet} (same : Host.Layout.agrees view proc.decl)
    (abi : ABI proc i k) (out : view.encoding.exposed i k answer slots)
    (valid : ∀ ws, answer = some ws → Holds ann ws)
    (reported : HostEntry.Reported graph proc.decl (.returned (view.encoding.flag answer) slots) m report bs)
    (yes : report.ok = true) : Published ann view report := by
  have eq := (Host.Layout.reported_iff abi out same).mp reported
  have r : report = (Host.Layout.report view answer m graph.byteData.size).1 := congrArg Prod.fst eq
  have ok : view.encoding.flag answer = true := by simpa [r,Host.Layout.report] using yes
  cases answer with
  | none => cases h : view.encoding <;> simp [Encoding.flag,h,Split.flag] at ok
  | some ws =>
    have fields : report.outputs = Host.Layout.outputs view.encoding view.inputs ws 0 view.names := by
      simp [r,Host.Layout.report,ok]
    refine ⟨ws,valid ws rfl,ok,fields,?_⟩
    intro plain
    rw [plain] at out fields
    have width : view.names.length = ws.length :=
      (Host.Layout.width same).symm.trans (abi.width.trans (out.1 ws rfl).symm)
    rw [fields,suffix view.names ws (by simp [width])]; simp

def Statement (ann : Result Shape) (view : Interface) (compiled : Result Checked) (target : String)
    (allowed : List HostInput → Prop) :=
  ∀ {xs n policy report regions}, allowed xs →
    (compiled >>= fun input => runHostObserved input target xs n policy) = .ok (report,regions) →
    report.ok = true → Published ann view report

def anyInputs (_ : List HostInput) := True

structure Certificate (ann : Result Shape) (compiled : Result Checked) (target : String)
    (allowed : List HostInput → Prop := anyInputs) where
  view : Interface
  verified : Statement ann view compiled target allowed

namespace Certificate
variable {xs : List HostInput} {report : RunReport}

theorem issued (c : Certificate ann compiled target)
    (got : (compiled >>= fun input => runHostObserved input target xs n policy) = .ok (report,regions))
    (ok : report.ok = true) : Published ann c.view report := c.verified True.intro got ok

theorem payload (c : Certificate ann compiled target) (packet : c.view.encoding = .packet)
    (got : (compiled >>= fun input => runHostObserved input target xs n policy) = .ok (report,regions))
    (ok : report.ok = true) : Holds ann (report.outputs.map Prod.snd) := (c.issued got ok).packet packet

end Certificate

end ViveProofs.Expressions.PublicDomains
