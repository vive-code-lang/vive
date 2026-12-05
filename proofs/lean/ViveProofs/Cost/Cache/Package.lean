-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Cache.Check

/-! Compare complete package checks and their public semantic reports.
    Cache telemetry records the work skipped by the reader. The
    returned package and discovered dependencies are reproducible. -/
namespace ViveProofs.Cost.Cache

open Vive.Core Admission
open Vive.Compiler.Package (Product MemberReads AdmissionReport DescribeMember packageMemo admissionProgram bindData publishRow admit)

def result (p : Product) : AdmissionReport := {p.toAdmissionReport with checked := [],reused := []}

private theorem names {rs ts : List Row} (h : rs.map report = ts.map report) :
    rs.map (·.member.signature.name) = ts.map (·.member.signature.name) := by
  simpa [List.map_map,Function.comp_def,report] using congrArg (List.map fun r : Row => r.member.signature.name) h

private theorem published {rs ts : List Row} (h : rs.map report = ts.map report)
    (describe : DescribeMember) (hidden req) :
    rs.map (publishRow describe hidden req) = ts.map (publishRow describe hidden req) := by
  have map : publishRow describe hidden req ∘ report = publishRow describe hidden req := rfl
  simpa only [List.map_map,map] using congrArg (List.map (publishRow describe hidden req)) h

private def depends (r : Row) := (r.member.checked.decl.name,
  {calls := r.inputs.calls.map (·.1.name),records := r.inputs.records.map (·.name) : MemberReads})

private theorem depends_eq {rs ts : List Row} (h : rs.map report = ts.map report) :
    rs.map depends = ts.map depends := by
  have map : depends ∘ report = depends := rfl
  simpa only [List.map_map,map] using congrArg (List.map depends) h

/-- The production package result agrees with a fresh build. The
    equality covers declaration resolution, admission, refinement and publication
    failures, the complete typed image and its dependency report. -/
theorem replay (h : Eligible r prev) (f : Refine) :
    (r.produce prev f).map result = (r.produce [] f).map result := by
  unfold Request.produce admit
  apply common
  intro combined input
  apply common
  rintro ⟨source_,headers⟩ decls
  apply common
  intro env dep
  let c : SourceContext := ⟨r.identity,admissionProgram (bindData source_.program r.dataSymbols) r.origins r.edits,env,r.memoRecords⟩
  have context_ : r.context = .ok c := by
    unfold Request.context
    rw [input]; simp only [bind,Except.bind]
    rw [decls,dep]
    rfl
  dsimp only
  have recs : c.program.records = source_.program.records :=
    (Packages.Publication.declarations source_.program r.dataSymbols r.origins r.edits).1
  rw [map_bind,map_bind,←recs]
  apply follow (snapshot (h.valid context_) f)
  rintro ⟨checked_,selected,req,rs,slices⟩ ⟨_,_,_,ts,_⟩ eq
  simp only [unmarked,Snapshot.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,same,rfl⟩ := eq
  dsimp only
  rw [names same]
  apply common
  intro describe _
  dsimp only
  rw [published same]
  apply common
  rintro ⟨_,_,_⟩ _
  have refs := depends_eq same
  unfold depends at refs
  simp only [pure,Except.pure,Except.map,result,refs]

theorem reproducible (h : History r prev) (f : Refine) :
    (r.produce prev f).map result = (r.produce [] f).map result :=
  replay h.eligible f

theorem builds (a : History r xs) (b : History r ys) (f : Refine) :
    (r.produce xs f).map result = (r.produce ys f).map result :=
  (reproducible a f).trans (reproducible b f).symm

theorem regenerate (history : History r prev) (cold : r.produce [] f = .ok product) :
    ∃ replay, r.produce prev f = .ok replay ∧ result replay = result product := by
  have same := reproducible history f
  rw [cold] at same
  cases hit : r.produce prev f with
  | error _ => rw [hit] at same; contradiction
  | ok v => rw [hit] at same; exact ⟨v,rfl,Except.ok.inj same⟩

theorem diagnostic (history : History r prev) :
    r.produce prev f = .error msg ↔ r.produce [] f = .error msg := by
  have same := reproducible history f
  cases a : r.produce prev f <;> cases b : r.produce [] f <;> simp_all [Except.map]

/-- Feed any subset or permutation of an accepted package's previous
    entries back through the same production entry point. The semantic
    result is the same, including the complete typed image. -/
theorem rebuild {prev : Archive} (cold : admit identity modules deps {} origins hidden (edits := edits) (dataSymbols := symbols) = .ok product)
    (retained_ : ∀ pair ∈ prev, pair ∈ product.cache) :
    ∃ replay, admit identity modules deps {rows := prev} origins hidden (edits := edits) (dataSymbols := symbols) = .ok replay ∧
      replay.image = product.image ∧ result replay = result product := by
  let r : Request := ⟨identity,modules,deps,origins,hidden,edits,none,symbols⟩
  have start : r.produce [] plain = .ok product := cold
  have history : History r prev := (History.publish .empty plain_keeps start).retain retained_
  obtain ⟨q,success,eq⟩ := regenerate history start
  have image := congrArg AdmissionReport.image eq
  exact ⟨q,success,image,eq⟩

/-- Recheck against the current package after an implementation edit.
    The edit can change the new product; a fresh run on the edited input
    yields the same result as the incremental run using prior rows. -/
theorem edited {q : Request} (old : History r prev) (same : r.descriptor = q.descriptor) (f : Refine) :
    (q.produce prev f).map result = (q.produce [] f).map result :=
  reproducible (old.edit same) f

end ViveProofs.Cost.Cache
