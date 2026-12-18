-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.Identifiers
import ViveProofs.CoreSyntax.Linked.Source

/-! Dependency headers participate in layout resolution. Worker
    definitions in the resulting program originate in the local
    modules. The retained declaration gives the original source site. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Source (Module Declaration)
open Vive.Core (Proc)
open Vive.Frontend (Vocabulary Inputs SourceDeclarations packageDeclarations)

def imports (ms : List Module) := ms.map fun m => {m with declarations := m.declarations.filter Vocabulary.retains}

private theorem disjoint (tag : WorkerTag d) : Vocabulary.retains d = false := by
  simp only [WorkerTag,List.mem_cons,List.not_mem_nil,or_false] at tag
  simp only [Vocabulary.retains]
  rcases tag with h | h | h | h | h | h | h <;> rw [h] <;> rfl

structure PackagePlan (ms hs : List Module) (out : SourceDeclarations) where
  units : List Module
  files : List Inputs
  scope : Vocabulary
  layout : Vive.Frontend.Layouts.resolve (ms ++ hs) = .ok units
  program : Plan (units.take ms.length ++ imports (units.drop ms.length)) files scope out

open Vive.Frontend.Layouts in
private theorem project_layouts (ms : List Module) (f : Bool → List Module → α) (g : α → β) :
    (withLayouts ms f).map g = withLayouts ms (fun grouped xs => g (f grouped xs)) := by
  unfold withLayouts
  cases frames ms with
  | error _ => rfl
  | ok fs =>
    simp only [bind, Except.bind]
    split
    · rfl
    · cases ms.mapM (expandModule (Vive.FrameSyntax.index fs)) <;> rfl

theorem package (run : packageDeclarations locals headers = .ok (out,hs)) :
    Nonempty (PackagePlan locals headers out) := by
  obtain ⟨⟨units,declared⟩,ok,more⟩ := Vive.Core.Result.bind_ok run
  have physical := congrArg (Except.map Prod.fst) ok
  rw [project_layouts] at physical
  obtain ⟨_,read,more⟩ := Vive.Core.Result.bind_ok more
  obtain ⟨_,_,done⟩ := Vive.Core.Result.bind_ok more
  cases done
  obtain ⟨files,scope,plan⟩ := parseLinked_iff.mp read
  exact ⟨⟨units,files,scope,physical,plan⟩⟩

private theorem take {rule : α → β → Prop} (same : Layouts.Matches rule xs ys) (n : Nat) :
    Layouts.Matches rule (xs.take n) (ys.take n) := by
  induction same generalizing n with
  | nil => simp; exact .nil
  | cons h _ ih => cases n <;> first | exact .nil | exact .cons h (ih _)

variable {p : Proc} (plan : PackagePlan ms hs src)

def PackagePlan.localUnits := plan.units.take ms.length

theorem PackagePlan.ordered : Layouts.Retains ms plan.localUnits := by
  have eq := take (Layouts.resolve plan.layout) ms.length
  simpa [PackagePlan.localUnits] using eq

/-- Exact inventory from the resolved local declarations. -/
theorem PackagePlan.workers : p ∈ src.program.procs ↔ SourceOf plan.localUnits plan.scope p := by
  rw [plan.program.members]
  constructor
  · rintro ⟨m,mem,f,input,d,seen,emit⟩
    refine ⟨m,?_,f,input,d,seen,emit⟩
    rcases List.mem_append.mp mem with local_ | external_
    · exact local_
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp external_
    have tag := disjoint emit.workerHeader.tag
    simp [tag] at seen
  · rintro ⟨m,mem,more⟩
    exact ⟨m,List.mem_append_left _ mem,more⟩

/-- A worker is the result of reading a declaration with the same
    lexical header and authored body positions in the original file. -/
structure LocalWorker (scope : Vocabulary) (m : Module) (d : Declaration) (worker : Proc) where
  unit : Module
  layout : Layouts.SameUnit m unit
  decl : Declaration
  member : decl ∈ unit.declarations.toList
  original : Layouts.SameDecl d decl
  input : Inputs
  parsed : Vive.Frontend.parseModule unit = .ok input
  issued : Emits scope input decl worker

theorem LocalWorker.header (w : LocalWorker scope m d p) : WorkerHeader (m.file.getD "") d p := by
  obtain ⟨tag,name,owner,pos,priv⟩ := w.issued.workerHeader
  have key := congrArg Declaration.isColumn w.original.info
  change w.decl.isColumn = d.isColumn at key
  rw [key] at name
  have path : w.input.path = m.file.getD "" := by rw [(inventory w.parsed).1,w.layout.file]
  simp only [WorkerTag,Declaration.words,Declaration.isPrivate,path,w.original.header] at tag owner pos priv
  exact ⟨tag,name,owner,pos,priv⟩

/-- Every definition traces to a local source declaration at the
    same header position before layout expansion. -/
theorem PackagePlan.origin (published : p ∈ src.program.procs) :
    ∃ m ∈ ms, ∃ d ∈ m.declarations.toList, Nonempty (LocalWorker plan.scope m d p) := by
  obtain ⟨unit,mem,input,read,decl,used,done⟩ := plan.workers.mp published
  obtain ⟨m,inside,layout⟩ := plan.ordered.member mem
  obtain ⟨d,own,original⟩ := layout.decls.member used
  exact ⟨m,inside,d,own,⟨⟨unit,layout,decl,used,original,input,read,done⟩⟩⟩

theorem PackagePlan.physical (module_ : m ∈ ms) (member : d ∈ m.declarations.toList) (head : Physical d.header.words) :
    ∃ p ∈ src.program.procs, Nonempty (Worker plan.scope m d p) := by
  obtain ⟨unit,mem,same⟩ := plan.ordered.target module_
  obtain ⟨decl,hit,kept⟩ := same.decls.target member
  have form : Physical decl.header.words := by rwa [kept.header]
  obtain ⟨f,proc,p,parsed,read,inside,typed⟩ := plan.program.physical (List.mem_append_left _ mem) hit form
  have path : f.path = m.file.getD "" := by rw [(inventory parsed).1,same.file]
  exact ⟨p,inside,⟨⟨f,path,decl,kept,proc,read,typed⟩⟩⟩

end ViveProofs.CoreSyntax.Linked
