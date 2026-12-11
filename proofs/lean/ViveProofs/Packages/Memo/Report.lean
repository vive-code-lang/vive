-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Memo.Order

/-! The package driver consumes the memo, read records and published
    members in the same order. Checked and reused names partition
    the local signatures. -/
namespace ViveProofs.Packages.Memo
open Vive.Core Vive.Compiler.Package

def emitted (prod : Product) := prod.image.members.map (·.signature.name)
def identityOf (r : Admission.Row) := r.member.signature.name

def dependenciesOf (row : Admission.Row) : MemberReads :=
  ⟨row.inputs.calls.map (·.1.name),row.inputs.records.map (·.name)⟩

abbrev frame := SavedFrame.capture

structure Report (rows : List Admission.Row) (prod : Product) : Prop where
  published : emitted prod = rows.map identityOf
  frames : prod.cache.map (fun p => (p.1,p.2.toSavedFrame)) = rows.map (fun r => (identityOf r,frame r.member.checked))
  dependencies : prod.dependencies = rows.map fun r => (identityOf r,dependenciesOf r)
  checked : prod.checked = (rows.filter (!·.reused)).map identityOf
  reused : prod.reused = (rows.filter (·.reused)).map identityOf

theorem reports
    (run : admit identity modules deps previous origins hidden refine_ edits symbols = .ok product)
    (merged : coalesce deps = .ok combined)
    (parsed : Vive.Frontend.packageDeclarations modules ([combined].flatMap (·.headers)) = .ok (source,hs))
    (imports : imported [combined] = .ok lib)
    (checked : let program := preparedSource source.program combined symbols origins edits
      checkPackage program lib (packageMemo identity (previous.openRows program.records) refine_) = .ok snap)
    (ordered : Ordered rs lib snap.rows snap.checked) : Report snap.rows product := by
  obtain ⟨_,m,more⟩ := Result.bind_ok run
  cases Except.ok.inj (m.symm.trans merged)
  obtain ⟨_,p,more⟩ := Result.bind_ok more
  cases Except.ok.inj (p.symm.trans parsed)
  obtain ⟨_,i,more⟩ := Result.bind_ok more
  cases Except.ok.inj (i.symm.trans imports)
  obtain ⟨s,pass,done⟩ := Result.bind_ok more
  cases Except.ok.inj (pass.symm.trans checked)
  obtain ⟨_,desc,more⟩ := Result.bind_ok done
  obtain ⟨_,_,done⟩ := Result.bind_ok more
  simp only [Vive.Compiler.Package.publicationRows_eq] at done
  cases done
  obtain ⟨_,pub⟩ := Publication.published checked desc (hidden := hidden)
  refine ⟨pub.names,?_,?_,rfl,rfl⟩
  · dsimp only; rw [List.map_map]; exact List.map_congr_left (fun r m => Prod.ext (ordered.members r m).name rfl)
  · exact List.map_congr_left (fun r m => Prod.ext (ordered.members r m).name rfl)

theorem Report.saved (h : Report rows result) : result.cache.map Prod.fst = rows.map identityOf := by
  simpa only [List.map_map,Function.comp_def] using congrArg (List.map Prod.fst) h.frames

theorem Report.cache (h : Report rows result) : result.cache.map Prod.fst = emitted result :=
  h.saved.trans h.published.symm

theorem Report.order (h : Report rows result) : result.dependencies.map Prod.fst = emitted result := by
  rw [h.dependencies,List.map_map,h.published]
  rfl

theorem Report.reused_iff (h : Report rows result) :
    n ∈ result.reused ↔ ∃ r ∈ rows, identityOf r = n ∧ r.reused := by
  simp [h.reused,List.mem_map,and_left_comm,and_comm,and_assoc]

theorem Report.checked_iff (h : Report rows result) :
    n ∈ result.checked ↔ ∃ r ∈ rows, identityOf r = n ∧ r.reused = false := by
  simp [h.checked,List.mem_map,and_left_comm,and_comm,and_assoc]

structure Partition (result : Product) : Prop where
  unique : (emitted result).Nodup
  checked : result.checked.Nodup
  reused : result.reused.Nodup
  disjoint : ∀ n ∈ result.checked, n ∉ result.reused
  covers : ∀ n, n ∈ emitted result ↔ n ∈ result.checked ∨ n ∈ result.reused

theorem Report.partition (h : Report rows result) (u : (emitted result).Nodup) : Partition result := by
  have unique := h.published ▸ u
  have subset (p : Admission.Row → Bool) : ((rows.filter p).map identityOf).Nodup :=
    (List.filter_sublist.map identityOf).nodup unique
  refine ⟨u,h.checked.symm ▸ subset _,h.reused.symm ▸ subset _,?_,?_⟩
  · intro n a b
    obtain ⟨x,m,rfl,no⟩ := h.checked_iff.mp a
    obtain ⟨y,k,same,yes⟩ := h.reused_iff.mp b
    have e := findDecl?_named unique k
    rw [same,findDecl?_named unique m] at e
    cases Option.some.inj e
    rw [no] at yes
    cases yes
  · intro n
    rw [h.published,List.mem_map,h.reused_iff,h.checked_iff]
    constructor
    · rintro ⟨x,m,n⟩
      cases b : x.reused
      · exact .inl ⟨x,m,n,b⟩
      · exact .inr ⟨x,m,n,b⟩
    · rintro (⟨x,m,eq,_⟩|⟨x,m,eq,_⟩) <;> exact ⟨x,m,eq⟩

end ViveProofs.Packages.Memo
