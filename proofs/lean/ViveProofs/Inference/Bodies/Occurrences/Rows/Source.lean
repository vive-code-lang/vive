-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Derivation
import ViveProofs.Inference.Bodies.Group.Function

/-! A source procedure labels its parameters in order,
    then records the occurrences of its lexical body.
    Its ground signature and ordered demands determine
    this report independently of solver cells. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

open Finalization (Chart Key)

structure Report where
  chart : Chart
  stored : Std.HashSet Key

def fields (w : Work) (f : Contract) : List (Token × Ty) := (w.function.params.toList.map (·.name)).zip f.inputs

def params (fs : List (Token × Ty)) := (fs.map (fun p => (p.1.text,p.2))).toArray

def seeded (fs : List (Token × Ty)) := fs.foldl (fun prev p => (label p.1 p.2).write prev) blank

def report (w : Work) (f : Contract) (p : Receipt) : Report :=
  let ps := fields w f
  let src := p.write (seeded ps)
  ⟨⟨src.sites,src.bindings,params ps,f.result⟩,src.stored⟩

def Describes (reg : Catalog) (w : Work) (uses : List Demand) (r : Report) :=
  ∃ f xs p, reg.procedures w.decl.name.text = some f ∧ w.function.body = .statements xs ∧
    Script reg f.result xs.toList p ∧ p.operands = operands uses ∧ r = report w f p

private theorem parameter_table (h : Group.Parameters w ns ts v) : v.procedures = w.procedures := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem describes_with (h : Conversions.Groups.Procedure dest env binder w world_ hs ds) : ∃ r, Describes (withDomains dest world_.procedures) w ds r := by
  obtain ⟨f,xs,hit,read,loc,entry,_,b⟩ := h
  obtain ⟨_,p,s,eq⟩ := script_with b
  rw [parameter_table entry] at s
  exact ⟨_,f,xs,p,hit,read,s,eq,rfl⟩

theorem describes (h : Group.Procedure env binder w world_ ds) : ∃ r, Describes world_.procedures w ds r  :=
  describes_with (Conversions.DiscoveryRules.procedure.mpr h).choose_spec

theorem Describes.unique (a : Describes reg w ds r) (b : Describes reg w ds s) : r = s := by
  obtain ⟨f,xs,p,hit,read,cp,op,rfl⟩ := a
  obtain ⟨g,ys,q,other,code,cq,oq,rfl⟩ := b
  cases Option.some.inj (hit.symm.trans other)
  cases FunctionBody.statements.inj (read.symm.trans code)
  rw [(cp.agreement cq).same True.intro (op.trans oq.symm)]

theorem Describes.width (a : Describes reg w ds r) (b : Describes reg w us s) : ds.length = us.length := by
  obtain ⟨_,_,_,hit,read,cp,op,_⟩ := a
  obtain ⟨_,_,_,other,code,cq,oq,_⟩ := b
  cases Option.some.inj (hit.symm.trans other)
  cases FunctionBody.statements.inj (read.symm.trans code)
  have eq := (cp.agreement cq).size
  simpa [op,oq,operands] using eq

def emitted (q : Problem) (r : Inferred) (σ : Assignment) : Report := ⟨Finalization.chart q r σ,r.stored⟩

theorem emitted_eq (eq : z.signatures = q.signatures) : emitted z = emitted q := by
  funext r σ
  have same : Persistence.signature z r.work = Persistence.signature q r.work := by rw [Persistence.signature,eq]; rfl
  simp [emitted,Finalization.chart,same]

end ViveProofs.Inference.Bodies.Occurrences.Rows
