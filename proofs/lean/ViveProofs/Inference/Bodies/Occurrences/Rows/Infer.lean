-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Fields
import ViveProofs.Inference.Bodies.Occurrences.Rows.Body

/-! Every model of an inferred row gives a source
    procedure typing and the exact receipt of that
    typing, starting with the declared parameters. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

def At (env : TypeEnv) (binder : Option Ty) (v : World) (w : Work) (out : Report) :=
  ∃ ds, Group.Procedure env binder w v ds ∧ Describes v.procedures w ds out

def Matched (q : Problem) (σ : Assignment) (w : Work) (row : Inferred) :=
  row.work = w ∧ At q.env q.binder? (world q σ) w (emitted q row σ)

theorem same (eq : Same q z phase) : Matched z = Matched q := by
  funext σ w r
  simp only [Matched,At,Group.same_procedure eq,Group.shared eq,emitted_eq eq.signatures]

private theorem operands_eq {q z u : Problem} (total : z.constraints.toList = q.constraints.toList ++ cs)
    (begin_ : u.constraints.toList = q.constraints.toList ++ []) (end_ : tape z σ = tape u σ ++ xs) :
    xs = operands (demands σ cs) := by
  simp only [tape,operands,demands,total,begin_,List.append_nil,List.map_append] at end_
  exact List.append_cancel_left end_.symm

def annotation (dest : Conversions.Targets) (q : Problem) (σ : Assignment) (w : Work) (row : Inferred) (ds : List Demand) :=
  row.work = w ∧ Describes (withDomains dest (table q σ)) w ds (emitted q row σ)

theorem annotation_eq (eq : z.signatures = q.signatures) : annotation dest z = annotation dest q := by
  funext σ w row ds
  simp only [annotation,table_eq eq,emitted_eq eq]

theorem annotated (ctx : Conversions.Groups.Entry plan q) (h : Group.Supported plan.allowed q w) (n : Named q w)
    (ok : Parser.Reads (infer w) q row z) (total : z.constraints.toList = q.constraints.toList ++ cs) (m : Model z.store σ) :
    annotation plan.target q σ w row (demands σ cs) := by
  unfold Parser.Reads at ok
  obtain ⟨⟨f,t,header⟩,xs,code,shape⟩ := h
  obtain ⟨u,next,_,act⟩ := Group.enter_generate ctx.plain header
  rw [act] at ok
  obtain ⟨eq,p,s,delta,seen⟩ := generate_with (ctx.after (Conversions.erased next)) (header.after next) code (next.same.env.symm ▸ shape) ok m
  rw [table_eq next.same.signatures] at s
  have uses := operands_eq total next.checks delta
  rw [eq]
  exact ⟨rfl,contract σ f,xs,p,lookup_contract header.lookup σ,code,s,uses,at_snapshot f header.lookup (n.labels header.lookup) seen⟩

theorem inferred (ctx : Group.ReadyGroup allowed q) (h : Group.Supported allowed q w) (n : Named q w)
    (ok : Parser.Reads (infer w) q row z) :
    ∃ cs, Change q z cs .group ∧ ∀ σ, Model z.store σ → Matched q σ w row := by
  have g := Group.procedure ctx h
  unfold Parser.Reads at ok
  rw [ok] at g
  obtain ⟨cs,g⟩ := g
  refine ⟨cs,g.state,?_⟩
  intro σ m
  have sr := g.sound σ m
  obtain ⟨where_,ink⟩ := annotated (Conversions.DiscoveryRules.groupEntry ctx) h n ok g.state.checks m
  exact ⟨where_,_,sr,ink⟩

end ViveProofs.Inference.Bodies.Occurrences.Rows
