-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Refinements
import ViveProofs.Packages.Memo.Report
import ViveProofs.Packages.Retained

/-! VC-012/019. Cached declarations use the typed input header for the
    current compilation. Ordinary split refinement can strengthen the
    refusal information while preserving the declaration and its name. -/
namespace ViveProofs.Packages.Memo
open Vive.Core Vive.Compiler.Package

theorem inbound (accepted : coalesce units = .ok image) (run : imported [image] = .ok lib) : Aligned lib := by
  obtain ⟨_,_,done⟩ := Result.bind_ok run
  cases Except.ok.inj done
  intro d m
  obtain ⟨member,valid,rfl⟩ := List.mem_map.mp m
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at valid
  have name := (coalesce_names accepted).aligned _ valid
  cases hit : member.body
  · simp only [hit,Option.elim_none]
    rfl
  · simp only [hit,Option.elim_some]
    simpa [Member.workerName,hit,Body.open,CheckedProc.ofCode,CheckedProc.ofFrame] using name

theorem issued (ok : Refines refine_) (label) (old) : Issued (packageMemo label old refine_) := by
  refine ⟨?_,ok⟩
  intro k calls q run
  unfold packageMemo at run
  dsimp only at run
  obtain ⟨prior,_,rest⟩ := Option.bind_eq_some.mp run
  obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp rest
  cases Option.some.inj done
  rfl

theorem ordinary : Refines (refineMember surface types) := by
  intro q total result run
  unfold refineMember at run
  repeat' first | split at run | obtain ⟨_,_,run⟩ := Result.bind_ok run
  all_goals cases Except.ok.inj run; rfl

theorem direct : Refines (fun q _ => pure q) := by rintro _ _ _ r; cases r; rfl

structure Corresponds (snap : Publication.Snapshot) (g : Checked) (rs : List Record)
    (member : Member) (orig : Admission.Row) : Prop where
  name : member.signature.name = orig.member.signature.name
  body : member.workerName = member.signature.name
  localBody : Describes rs orig.member
  checked : ∃ q, snap.checked.findProc? member.signature.name = some q ∧
    Admission.contract q.decl = Admission.declaredContract rs orig.member.signature
  positions : ∀ i, i ∈ member.abi.retained ↔ Inputs.Retained g member.signature.name i

theorem corresponds (good : Ordered rs imported_ snap.rows snap.checked) (a : Aligned imported_)
    (chosen : publicationGraph snap.checked = .ok graph) (row : r ∈ snap.rows)
    (origin : Publication.FromRow snap graph units hidden r m) : Corresponds snap graph rs m r := by
  have names := Retained.publication (good.distinct a) chosen
  refine ⟨origin.name,?_,good.members r row,?_,fun _ => Retained.described origin names⟩
  · rw [Member.workerName,origin.body,origin.name]
    change (Publication.mark _ _).name = _
    unfold Publication.mark
    split <;> exact (good.members r row).name
  · rw [origin.name]
    exact good.declaration a row

/-- Local declarations from a successful package producer have
    the declared callable header in the checked program and in
    each corresponding published row, for any saved cache contents. -/
theorem admitted (ok : Refines refine_) (ran : admit identity modules deps previous origins hidden refine_ edits = .ok product) :
    ∃ combined source headers imported_ s graph,
      coalesce deps = .ok combined ∧
      Vive.Frontend.packageDeclarations modules ([combined].flatMap (·.headers)) = .ok (source,headers) ∧
      product.image.headers = headers ∧ imported [combined] = .ok imported_ ∧
      checkPackage (admissionProgram source.program origins edits) imported_
        (packageMemo identity (.ofList previous) refine_) Publication.Snapshot.mk = .ok s ∧
      Ordered source.program.records imported_ s.rows s.checked ∧ Report s.rows product ∧
      Inputs.Distinct s.checked ∧ Inputs.Distinct graph ∧
      Publication.Published s graph [combined] hidden product.image.members ∧
      ∀ m ∈ product.image.members, ∃ row ∈ s.rows,
        Publication.FromRow s graph [combined] hidden row m ∧ Corresponds s graph source.program.records m row := by
  obtain ⟨u,src,hs,lib,s,g,merged,read,stored,imports,checked,published⟩ := Publication.admitted ran
  have ordered := (issued ok _ _).checked checked
  have recs : (admissionProgram src.program origins edits).records = src.program.records := by
    unfold admissionProgram
    split <;> rfl
  rw [recs] at ordered
  have aligned := inbound merged imports
  have unique := ordered.distinct aligned
  refine ⟨u,src,hs,lib,s,g,merged,read,stored,imports,checked,ordered,
    reports ran merged read imports checked ordered,unique,Retained.publication unique published.selected,
    published,fun m member => ?_⟩
  obtain ⟨row,r,from_⟩ := published.fromSource m member
  exact ⟨row,r,from_,corresponds ordered aligned published.selected r from_⟩

/-- A producer's image is coherent by construction, even when the
    memo restores every row. Its names are distinct and each stored
    body installs under the name in its signature. -/
theorem coherent (ok : Refines refine_)
    (ran : admit identity modules deps previous origins hidden refine_ edits = .ok product) :
    (product.image.members.map (·.signature.name)).Nodup ∧
      ∀ m ∈ product.image.members, m.workerName = m.signature.name := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,order,_,_,_,pub,good⟩ := admitted ok ran
  constructor
  · have names := order.unique
    simp only [headers,localHeaders,List.map_append,List.map_map] at names
    rw [pub.names]
    exact (List.pairwise_append.mp names).1
  · intro m hit
    obtain ⟨_,_,_,seen⟩ := good m hit
    exact seen.body

theorem ordered (ok : Refines refine_)
    (ran : admit identity modules deps previous origins hidden refine_ edits = .ok product) :
    product.cache.map Prod.fst = emitted product ∧ product.dependencies.map Prod.fst = emitted product ∧
      Partition product := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,report,_⟩ := admitted ok ran
  exact ⟨report.cache,report.order,report.partition (coherent ok ran).1⟩

end ViveProofs.Packages.Memo
