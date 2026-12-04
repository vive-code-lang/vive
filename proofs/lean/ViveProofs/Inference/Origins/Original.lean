-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Parsed
import ViveProofs.Inference.Origins.Synthetic

/-! All indexed binding edges belong to their original lexical declaration after projection, linking, forwarding and specialization. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Effects.Visibility (Expansion Receiver Emitted)
open ViveProofs.Effects.Link (Documents restored_documents)
open Vive.Core.Result (bind_ok)

theorem receiver_header (h : Receiver d out) : HeaderOnly out.name out.value := by
  obtain ⟨_,_,p,_,_,val,site⟩ := h
  refine ⟨_,val,(by intro xs eq;cases eq),?_⟩
  simpa using site

private theorem receiver_args (h : Receiver d out) : Admissible out := by
  obtain ⟨_,_,_,_,_,val,_⟩ := h
  intro f target bs decl body
  cases DeclValue.function.inj (val.symm.trans decl)
  cases body

private theorem expanded_member (exp : Expansion g xs provider opts) (u_ : u ∈ xs) (hit : d ∈ u.parsed.declarations) :
    ∃ v ∈ g.modules, v.label = u.label ∧ Emitted v.parsed d := by
  obtain ⟨v,mem,ok⟩ := ((ViveProofs.Surface.Rewrite.mapM_ok ..).mp exp).mem_right u_
  obtain ⟨m,project,eq⟩ := bind_ok ok
  cases Except.ok.inj eq
  exact ⟨v,mem,rfl,(Effects.Visibility.emitted project).2 _ hit⟩

private theorem expanded_valid (input : Aliases g) (exp : Expansion g xs provider opts) : Aliases {g with modules := xs} := by
  intro u mem d hit
  obtain ⟨v,seen,_,raw|⟨_,_,derived⟩⟩ := expanded_member exp mem hit
  · exact input v seen d raw
  · exact receiver_args derived

private theorem expanded_source (exp : Expansion g xs provider opts) (source : SourceAt {g with modules := xs} label pos k tok) :
    SourceAt g label pos k tok := by
  obtain ⟨u,mem,name,d,decl,site,edge⟩ := source
  obtain ⟨v,seen,eq,raw|⟨_,_,derived⟩⟩ := expanded_member exp mem decl
  · exact ⟨v,seen,eq.trans name,d,raw,site,edge⟩
  · exact ((receiver_header derived).no_edge edge).elim

def Local (f : CheckedFunction) (k : Key) (tok : Token) :=
  f.origins[k]? = some tok ∧ k.1 ≠ 0 ∧ tok.toSite.key ≠ f.decl.name.toSite.key

theorem linked_source (ok : Frontend.admit g provider opts = .ok front) (inputs : Aliases g)
    (unique : Headers.UniqueNames (workList front.linked.units)) (member : f ∈ front.checked.functions)
    (read : Local f k t) : SourceAt g f.path f.decl.name.toSite k t := by
  obtain ⟨xs,link,exp,run,_,units,_⟩ := Effects.prepared_units ok (Effects.ordinary_of_member ok member)
  have author := (frontend_worker ok member).authored unique
  rw [units] at author
  obtain ⟨m,mu,d,mem,file_,site,edge⟩ := author.edge read.1 read.2.1 read.2.2
  rw [←file_,←site]
  exact expanded_source exp (linked (expanded_valid inputs exp) run mu mem edge)

/-- Each visible local is attributable to the original source unit,
    at the checked function's own path and declaration site. -/
theorem original (docs : Documents g) (ok : Frontend.admit g provider opts = .ok front)
    (member : f ∈ front.checked.functions) (read : Local f k t) : SourceAt g f.path f.decl.name.toSite k t :=
  linked_source ok (parsed_aliases docs) (frontend_unique docs ok) member read

theorem restored_at (restored : ModuleGraph.restore config texts = .ok g) (ok : Frontend.admit g provider opts = .ok front)
    (member : f ∈ front.checked.functions) (read : Local f k t) : SourceAt g f.path f.decl.name.toSite k t :=
  original (restored_documents restored) ok member read

end ViveProofs.Inference.Origins
