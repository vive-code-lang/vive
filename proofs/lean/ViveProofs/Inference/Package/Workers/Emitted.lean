-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Workers.Frames
import ViveProofs.Inference.Package.Workers.Files

/-! Every solved request in a materialized consumer has its
    private primary procedure in the corresponding local file.
    It retains the physical name and frame, exact instructions,
    authored location and original slot names. -/

namespace ViveProofs.Inference.Package.Workers

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (Inputs PhysicalMembers RequiredUnits CompiledFiles Materialized materialize annotate)
open ViveProofs.Surface.Emission (Primary declaration compile)
open Vive.Source (Declaration)
open Templates (Occurrence)

abbrev Modules := Std.HashMap String Vive.Source.Module

private theorem private_header (h : Primary p ls f l d) (priv : l.isPrivate) :
    ∃ tail, d.header.words = "private" :: "proc" :: l.name :: tail := by
  obtain ⟨_,_,rfl⟩ := h.issued
  simp only [declaration,ProcedureLayout.declaration,priv,↓reduceIte,List.cons_append,List.nil_append]
  exact ⟨_,rfl⟩

private theorem labeled (h : Primary p ls f l d) (priv : l.isPrivate) (names sealed) :
    annotate names sealed d = {d with sourceName? := names[l.name]?} ∧ (annotate names sealed d).isPrivate := by
  obtain ⟨tail,words⟩ := private_header h priv
  simp [annotate,words,h.procedure,Vive.Source.Declaration.isPrivate]

def LoweredBody (i : Inputs) (m : PhysicalMembers) (r : RequiredUnits) (p : Pipeline) (targets : Files.Labels)
    (f : CheckedFunction) (l : ProcedureLayout) (d : Declaration) :=
  ∃ providers code, compile (stage i p targets providers) (frames i m r p targets) f l = .ok code ∧
    d = {declaration f l code with sourceName? := d.sourceName?}

structure WorkerFile (i : Inputs) (ms : Modules) (f : CheckedFunction) (symbol : String)
    (l : ProcedureLayout) (disk : String) (d : Declaration) : Prop where
  route : Routed i f.path disk
  stored : Files.Stored ms disk d
  private_ : d.isPrivate
  name : l.name = symbol
  frame : d.procedure = some ⟨symbol,l.frame,false⟩
  slots : d.sourceSlots = l.sourceSlots f
  path : d.header.file = some f.path
  line : d.header.number = f.decl.name.line
  column : d.header.column = f.decl.name.column

theorem WorkerFile.symbol (r : WorkerFile i ms f sym l disk d) : d.procedure.map (·.name) = some sym := by rw [r.frame]; rfl

def AllPlaced (i : Inputs) (m : PhysicalMembers) (req : RequiredUnits) (p : Pipeline) (targets : Files.Labels)
    (first : Problem) (s : Instances) (q : Problem) (log : List Occurrence) (ms : Modules) :=
  ∀ call a n f, Job p first s q log call a n f → ∃ l disk d,
    WorkerFile i ms f (physical req i.consumer call n) l disk d ∧ LoweredBody i m req p targets f l d

theorem Requests.placed (h : Requests req p first s q log) (shared : Clear m.layouts) (external : Clear targets)
    (built : Lowering i m req p targets sealed out) :
    AllPlaced i m req p targets first s q log out.compiled := by
  obtain ⟨providers,ws,names,rows,generated,prepared⟩ := built
  intro call a n f job
  obtain ⟨l,d,nm,priv,primary,ds,seen,member⟩ := h.primary_group job shared external generated
  obtain ⟨disk,addr,hit⟩ := (Files.installed prepared).accepted seen (.inl member)
  obtain ⟨eq,hidden⟩ := labeled primary priv names sealed
  have r := (routed_iff i f.path disk).mp ((destination_iff ..).mpr addr)
  obtain ⟨path,line,col,slots⟩ := primary.source
  refine ⟨l,disk,annotate names sealed d,⟨r,hit,hidden,nm,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [eq,primary.procedure,nm]
  · simp [eq,slots]
  · simp [eq,path]
  · simp [eq,line]
  · simp [eq,col]
  obtain ⟨body,ok,rfl⟩ := primary.issued
  exact ⟨providers,body,ok,by rw [eq]⟩

structure Placement (i : Inputs) (req : RequiredUnits) (p : Pipeline) (targets : Files.Labels) (m : PhysicalMembers)
    (first : Problem) (s : Instances) (q : Problem) (log : List Occurrence) (ms : Modules) : Prop where
  requests : Requests req p first s q log
  placed : AllPlaced i m req p targets first s q log ms

theorem materialize_workers {i : Inputs} {req : RequiredUnits} (shared : PhysicalMembers.load headers e i.scope = .ok m) (external : Clear targets)
    (checked : Pipeline.checkUnits us imports provider req.names ext one refusal params = .ok p)
    (run : materialize i e (some p) req ids targets m sealed keep = .ok out) :
    ∃ first s q log, Placement i req p targets m first s q log out.compiled := by
  obtain ⟨first,s,q,log,h⟩ := requests checked
  exact ⟨first,s,q,log,h,h.placed (members shared).clear external (materialized run).2⟩

theorem Placement.request (h : Placement i req p targets m first s q log ms) (mem : call ∈ q.templateCalls) :
    ∃ a n f l disk d, Job p first s q log call a n f ∧
      WorkerFile i ms f (physical req i.consumer call n) l disk d ∧ LoweredBody i m req p targets f l d := by
  obtain ⟨a,n,f,job⟩ := h.requests.job mem
  obtain ⟨l,disk,d,receipt⟩ := h.placed _ _ _ _ job
  exact ⟨a,n,f,l,disk,d,job,receipt⟩

/-- Equality of the actual emitted procedure names characterizes
    sharing by declaration and nominal argument. -/
theorem Placement.same (h : Placement i req p targets m first s q log ms)
    (c : Job p first s q log x a n f) (other : Job p first s q log y b n' f')
    (left : WorkerFile i ms f (physical req i.consumer x n) l path d)
    (right : WorkerFile i ms f' (physical req i.consumer y n') l' path' d') :
    d.procedure.map (·.name) = d'.procedure.map (·.name) ↔ x.template.text = y.template.text ∧ a = b := by
  have rule := arguments_iff req i.consumer targets h.requests _ _ c.key other.key c.position other.position
  rw [naming req i.consumer targets c.worker,naming req i.consumer targets other.worker] at rule
  rw [left.symbol,right.symbol,Option.some.injEq]
  simpa only [physical,Templates.key,Prod.mk.injEq] using rule

theorem WorkerFile.different {path : String} (left : WorkerFile i ms f (physical req i.consumer x n) l path d)
    (right : WorkerFile j ms' g (physical req' j.consumer y n') l' path' d')
    (public_ : req.names.contains x.template.text) (separate : i.consumer ≠ j.consumer) :
    d.procedure.map (·.name) ≠ d'.procedure.map (·.name) := by
  rw [left.symbol,right.symbol,ne_eq,Option.some.injEq,physical,physical,symbol_iff]
  simp [owner,public_,separate]

theorem emitted_local {disk : String} (h : Emitted i m req pipeline targets sealed out) (hit : out.compiled[disk]? = some src) :
    Owned i disk ∧ src.file = some disk ∧ src.declarations ≠ #[] ∧ src.dependencies = [] := by
  cases pipeline with
  | none => subst out; simp at hit
  | some p =>
    obtain ⟨_,_,_,_,_,placed⟩ := h
    simpa [local_file] using (Files.installed placed).local_module hit

end ViveProofs.Inference.Package.Workers
