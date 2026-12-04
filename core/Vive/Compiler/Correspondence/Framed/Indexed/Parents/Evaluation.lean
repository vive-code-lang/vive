-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Parents.Plan
import Vive.Compiler.Correspondence.Framed.Indexed.Parents.Operands
import Vive.Compiler.Correspondence.Framed.Indexed.Views.Reply

/-! The value of a materialized expression in a serial activation.
    A typed path follows the declared fields in its original row.
    A later subscript or field can act on a previously produced
    value, even if an intervening call changed its original place. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Parents
open Core Reference
open Surface (Expr)
open Frame.Order.Serial (Visit Entry Stack)

def ViewValue (x : Views.Query) (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ) (worker : Entry σ)
    (finish : Visit σ) (item : Reference.Value) :=
  ∃ (r : Views.Request) (sel : Views.Selection σ), Views.Located x p worker.proc r ∧
    Views.Trace p policy oracle worker r.stop r.point r.parts sel.prior sel.index sel.parts finish ∧
    readByteView sel.prior.slots r.root = .ok sel.parent ∧ sel.expected p.graph.records r item

def ResidentValue (x : Residents.Query) (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (finish : Visit σ) (item : Reference.Value) :=
  ∃ (r : Residents.Request) (sel : Residents.Selection σ), Residents.Located x p worker.proc r ∧
    Residents.Parent x p policy oracle worker sel.first.visit (Residents.material sel.raw) ∧
    Residents.Resolved p policy oracle worker sel r.ty r.src r.first r.rest r.leaf item finish

inductive Evaluated (pool : List Producer) (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) : Expr → Visit σ → Reference.Value → Prop
  | view (source : Producer.view x ∈ pool) (read : ViewValue x p policy oracle worker v it) :
      Evaluated pool p policy oracle worker x.path.rebuild v it
  | resident (source : Producer.resident x ∈ pool) (read : ResidentValue x p policy oracle worker v it) :
      Evaluated pool p policy oracle worker x.path.rebuild v it
  | direct (source : Producer.cell x ∈ pool) (kind : x.snapshot = false) (site : Cells.Prepared x p worker.proc l)
      (read : Fetched x l p policy oracle worker v it c) (input : Root x p policy oracle worker c.at_ c.raw) :
      Evaluated pool p policy oracle worker x.expr v it
  | index (source : Producer.cell x ∈ pool) (kind : x.snapshot = true) (site : Cells.Prepared x p worker.proc l)
      (read : Fetched x l p policy oracle worker v it c) (parent : Evaluated pool p policy oracle worker x.owner old c.raw)
      (from_ : old.here p policy oracle worker k) (earlier : k < l.index.first) (link : Posted p policy oracle worker old c.at_ l.src c.raw) :
      Evaluated pool p policy oracle worker x.expr v it
  | field (source : Producer.field x ∈ pool) (site : Field.Located x p worker.proc f)
      (parent : Evaluated pool p policy oracle worker x.owner old raw) (link : Posted p policy oracle worker old v f.copy.src raw)
      (held : liveAt v.slots f.copy.src = .ok raw) (pick : f.selects p.graph.records worker.proc x raw it) :
      Evaluated pool p policy oracle worker x.path.rebuild v it

variable {σ : Type} {p : Frame.Order.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}
  {worker root : Entry σ} {finish : Visit σ} {value : Reference.Value} {m : Mark}

theorem Plan.interpreted (plan : Plan pool p worker.proc expr m) (types : Typed p.graph policy oracle root)
    (saved : Stack p.graph policy oracle root worker ks) (now : finish.here p policy oracle worker m.pc)
    (result : m.writer.value finish value) : Evaluated pool p policy oracle worker expr finish value := by
  have width : Residents.Width worker := now.active.actual.size.symm.trans (types.current saved now.active).width
  induction plan generalizing finish value with
  | view member loc =>
    obtain ⟨view,i,at_,pos,got⟩ := result
    obtain ⟨old,v,k,parts,trace,slot,selected⟩ := loc.route.read types saved now at_ pos
    exact .view member ⟨_,⟨old,v,k,parts⟩,loc,trace,slot,(selected value).mpr got⟩
  | resident member loc =>
    obtain ⟨sel,read⟩ := loc.route.read width now result
    exact .resident member ⟨_,sel,loc,loc.receiver.parent width read.here read.parent,read⟩
  | direct member tag site cell src =>
    obtain ⟨r,found⟩ := cell.read width now result
    exact .direct member tag site found (src.root width found.seen found.input)
  | index member tag site cell _ stored ih =>
    obtain ⟨r,found⟩ := cell.read width now result
    obtain ⟨old,it,origin,before,valueAt,slot⟩ := stored.previous types saved found.seen stored.held.forward (Nat.le_refl _)
    have same := Except.ok.inj (slot.symm.trans found.input)
    subst it
    exact .index member tag site found (ih origin valueAt) origin stored.earlier before
  | field member site _ stored ih =>
    obtain ⟨old,it,origin,before,valueAt,slot⟩ := stored.previous types saved now stored.held.forward (Nat.le_refl _)
    exact .field member site (ih origin valueAt) before slot (site.readValue slot result)

end Vive.Compiler.Correspondence.Framed.Indexed.Parents
