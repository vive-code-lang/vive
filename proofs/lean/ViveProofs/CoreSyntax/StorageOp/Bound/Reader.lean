-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Bound.Selection
import ViveProofs.CoreSyntax.Ebnf.Original.Snapshot

/-! Public compiler admission locates each physical ordinary header
    in its file. For a primary non-family worker with no leading
    exclusive child, the same declaration supplies the scope used
    for decoding its prepared rows. -/
namespace ViveProofs.CoreSyntax.StorageOp.Bound
open Vive.Core
open Admission (Origin)
open Vive.Source (Module)
open Vive.Frontend (SourceDeclarations declarations)
open ExclusiveSlices (NoChildren)
open Ebnf (Reference)
open Ebnf.Ordinary (HeaderProof Located Prefix)
open Grammar (Rules)

def Observed (g : Rules) (o : Origin) (p : Proc) :=
  NoChildren p → p.floatFamily = false → ∃ s : Selection o p, Prepared.Rows g s.stages.input

theorem observed {o : Origin} (r : Reference md) (typed : declarations ms = .ok defs)
    (run : o.Produces defs.program false {} checked) (mem : p ∈ defs.program.procs) (authored : Linked.AuthoredWorker ms v m d p) :
    Observed r.rules o p := by
  intro flat scalar
  obtain ⟨s⟩ := select run mem (worker authored flat scalar) (ordinary authored.toWorker).2
  exact ⟨s,s.rows r (run.records.symm ▸ nominalNames typed)⟩

def Headers (g : Rules) (text : String) (file : Option String) (ms : List Module) (m : Module)
    (ds : SourceDeclarations) (o : Origin) :=
  ∃ v, ∀ d ∈ m.declarations.toList, Ebnf.Ordinary.Prefix d → Located text file d ∧ ∃ p ∈ ds.program.procs,
    ∃ w : Linked.AuthoredWorker ms v m d p, Nonempty (HeaderProof g d.header.words w.original) ∧ Observed g o p

theorem headers {o : Origin} (r : Reference md) (typed : declarations ms = .ok ds) (run : o.Produces ds.program false {} checked)
    (source : Ebnf.Ordinary.Headers r.rules text file ms m ds) : Headers r.rules text file ms m ds o := by
  obtain ⟨v,records⟩ := source
  refine ⟨v,fun d mem start => ?_⟩
  obtain ⟨location,p,here,w,proof⟩ := records d mem start
  exact ⟨location,p,here,w,proof,observed r typed run here w⟩

theorem fromSource (r : Reference md) (physical : File.standalone text) (ok : Vive.Compiler.fromSource text = .ok checked) :
    ∃ m defs, Vive.Source.parse text = .ok m ∧ declarations [m] = .ok defs ∧ ∃ o : Origin,
      o.Produces defs.program false {} checked ∧ Headers r.rules text none [m] m defs o := by
  obtain ⟨m,parse,ok⟩ := Result.bind_ok ok
  obtain ⟨ds,typed,ok⟩ := Result.bind_ok ok
  obtain ⟨o,prod⟩ := Vive.Core.check_bodies ok
  exact ⟨m,ds,parse,typed,o,prod,headers r typed prod (r.headers physical parse typed)⟩

theorem fromFiles (r : Reference md) (ok : Vive.Compiler.fromFiles files = .ok checked) :
    ∃ ms defs, files.modules = .ok ms ∧ declarations ms = .ok defs ∧ ∃ o : Origin, o.Produces defs.program false {} checked ∧
      ∀ path text, (path,text) ∈ files.texts → File.Immediate.originalFile files path text →
        ∃ m ∈ ms, files.moduleAt path text = .ok m ∧ Headers r.rules text (some path) ms m defs o := by
  obtain ⟨ms,defs,read,typed,ok,_,paths⟩ := r.snapshot ok
  obtain ⟨o,prod⟩ := Vive.Core.check_bodies ok
  refine ⟨ms,defs,read,typed,o,prod,?_⟩
  intro path text present original
  obtain ⟨m,mem,at_,_,hs,_⟩ := paths path text present original
  exact ⟨m,mem,at_,headers r typed prod hs⟩

end ViveProofs.CoreSyntax.StorageOp.Bound
