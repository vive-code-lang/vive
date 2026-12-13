-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Memo.Report
import ViveProofs.Packages.Retained

/-! VC-012/019. Cached declarations use the typed input header for the
    current compilation. -/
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

theorem issued (label) (old) : Issued (packageMemo label old) := by
  constructor
  intro k calls q run
  unfold packageMemo at run
  dsimp only at run
  obtain ⟨prior,_,rest⟩ := Option.bind_eq_some.mp run
  obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp rest
  cases Option.some.inj done
  rfl

structure Corresponds (snap : Admission.Snapshot) (g : Checked) (rs : List Record)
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
theorem admitted (ran : admit identity modules deps previous origins hidden symbols = .ok product) :
    ∃ combined source headers imported_ s graph,
      coalesce deps = .ok combined ∧
      Vive.Frontend.packageDeclarations modules ([combined].flatMap (·.headers)) = .ok (source,headers) ∧
      product.image.headers = headers ∧ imported [combined] = .ok imported_ ∧
      let program := preparedSource source.program combined symbols origins
      checkPackage program imported_ (packageMemo identity (previous.openRows program.records)) = .ok s ∧
      Ordered program.records imported_ s.rows s.checked ∧ Report s.rows product ∧
      Inputs.Distinct s.checked ∧ Inputs.Distinct graph ∧
      Publication.Published s graph [combined] hidden product.image.members ∧
      ∀ m ∈ product.image.members, ∃ row ∈ s.rows,
        Publication.FromRow s graph [combined] hidden row m ∧ Corresponds s graph program.records m row := by
  obtain ⟨u,src,hs,lib,s,g,merged,read,stored,imports,checked,published⟩ := Publication.admitted ran
  have ordered := (issued _ _).checked checked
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
theorem coherent (ran : admit identity modules deps previous origins hidden symbols = .ok product) :
    (product.image.members.map (·.signature.name)).Nodup ∧
      ∀ m ∈ product.image.members, m.workerName = m.signature.name := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,order,_,_,_,pub,good⟩ := admitted ran
  constructor
  · have names := order.unique
    simp only [headers,localHeaders,List.map_append,List.map_map] at names
    rw [pub.names]
    exact (List.pairwise_append.mp names).1
  · intro m hit
    obtain ⟨_,_,_,seen⟩ := good m hit
    exact seen.body

theorem ordered (ran : admit identity modules deps previous origins hidden symbols = .ok product) :
    product.cache.map Prod.fst = emitted product ∧ product.dependencies.map Prod.fst = emitted product ∧
      Partition product := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,report,_⟩ := admitted ran
  exact ⟨report.cache,report.order,report.partition (coherent ran).1⟩

end ViveProofs.Packages.Memo
