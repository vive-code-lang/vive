-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Policies
import ViveProofs.Packages.Instances.Witness.Named
import ViveProofs.Diagnostics.Specialization.Positions

/-! A negative call-policy report for a selected concrete graph identifies
    a particular source site at the end of a path from the requested root. -/
namespace ViveProofs.Diagnostics.Policies
open Vive.Core Vive.JsonOutput Vive.Compiler.Coverage Vive.Compiler.ProofReport
open Packages.Instances

def row (d : Proc) (why : PolicyViolation) : Option Line := why.pc.bind fun pc => d.body[pc]?
def location (d : Proc) (why : PolicyViolation) := (row d why).elim d.location (·.location)

/-- The descriptor retained in the full and compact reports. -/
structure Fields (v : Value) (d : Proc) (why : PolicyViolation) : Prop where
  procedure : field? v "procedure" = some (encode d.name)
  sourceName : field? v "sourceName" = some (encode d.sourceName)
  pc : field? v "pc" = some (encode why.pc)
  site : field? v "location" = some (encode (location d why))
  instruction : field? v "instruction" = some (encode ((row d why).map (·.words)))
  reason : field? v "reason" = some (encode why.reason)

private theorem fields (d : Proc) (why : PolicyViolation) :
    ∃ v, field? (unsupportedAt d.name (some d) why.pc why.reason) "firstUnsupported" = some v ∧ Fields v d why := by
  unfold unsupportedAt
  refine ⟨_,rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
  change some (encode ((row d why).map (·.location) <|> some d.location)) = some (encode (location d why))
  unfold location
  cases row d why <;> rfl

private theorem site (input : check raw = .ok p) (select : p.prepareRoots root = .ok (g,names))
    (where_ : Witness.Located g r kind (concrete root) d path why) :
    (row d why).isSome = why.pc.isSome ∧ Specialization.Point raw p root (location d why) := by
  obtain ⟨_,_,q,_,body,rfl,_,_,cause⟩ := where_
  rw [Surface.RootSelection.cached_eq] at select
  have origin := Specialization.reachableNamed input select (findDecl?_member body).1
  cases cause with
  | header _ pos =>
    unfold location row
    rw [pos]
    exact ⟨rfl,origin.site (.inl rfl)⟩
  | instruction _ _ _ atPC _ pos =>
    obtain ⟨line,hit,point⟩ := origin.pc atPC
    simpa [location,row,pos,hit] using point

/-- A diagnostic contains a selected local issue and describes a real
    position in the input program or in a requested intrinsic. -/
def Explains (raw : Program) (p graph : Checked) (root : String) (kind : CallPolicy) (detail : Option Value) :=
  ∃ r d path why v, graph.callRestrictions [] kind = .ok r ∧
    r.witness graph kind (concrete root) = .ok (some (d,path,why)) ∧
    Witness.Located graph r kind (concrete root) d path why ∧
    (row d why).isSome = why.pc.isSome ∧ Specialization.Point raw p root (location d why) ∧
    detail = some v ∧ Fields v d why

theorem report (input : check raw = .ok p) (select : p.prepareRoots root = .ok (graph,names))
    (plain : Policy.Concrete graph) (read : callPolicy graph root kind = .ok value)
    (negative : field? value "status" ≠ some (.string "proved")) :
    Explains raw p graph root kind (field? value "firstUnsupported") := by
  have bad : kind.Excludes graph root := Classical.byContradiction fun valid =>
    negative ((Policy.callPolicy_iff read).mpr ⟨plain,valid⟩)
  simp only [callPolicy,(Policy.concrete_iff graph).mpr plain,Bool.not_true,Bool.false_eq_true,↓reduceIte] at read
  split at read
  · cases read
  rename_i r issued
  have blocked := Std.HashSet.mem_iff_contains.mp ((Checked.restrictions_exact issued).mpr bad)
  obtain ⟨d,path,why,found,loc⟩ := Witness.named plain.1 (Packages.WorkerLookup.prepared select)
    (query_workers select) issued bad
  change r.witness graph kind ⟨root,[]⟩ = _ at found
  simp only [blocked,if_true,pure_bind,found,bind,Except.bind,pure,Except.pure] at read
  cases Except.ok.inj read
  rw [unsupported,loc.lookup]
  obtain ⟨exact_,point⟩ := site input select loc
  obtain ⟨v,f,values⟩ := fields d why
  exact ⟨r,d,path,why,v,issued,found,loc,exact_,point,f,values⟩

private theorem claim (input : check raw = .ok p) (h : IssuedClaims p e d brief output i)
    (chosen : d.params.isEmpty && !d.isMethod) (plain : Policy.Concrete h.graph)
    (got : callPolicy h.graph d.name kind = .ok v) (lookup : h.rows.lookup key = some v)
    (negative : verdictAt? output i key ≠ some (.string "proved")) :
    Explains raw p h.graph d.name kind ((claimAt? output i key).bind (field? · "firstUnsupported")) := by
  have select := h.selected
  simp only [entryGraph,chosen,if_true] at select
  rw [h.verdict,verdict?,lookup] at negative
  rw [h.field,lookup]
  simp only [show recorded "firstUnsupported" = true from rfl,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_false]
  exact report input select plain got negative

theorem workerSafety (input : check raw = .ok p) (h : IssuedClaims p e d brief output i)
    (chosen : d.params.isEmpty && !d.isMethod) (plain : Policy.Concrete h.graph)
    (negative : verdictAt? output i "workerSafety" ≠ some (.string "proved")) :
    Explains raw p h.graph d.name .concurrent ((claimAt? output i "workerSafety").bind (field? · "firstUnsupported")) := by
  obtain ⟨_,_,worker,_,seen,_⟩ := h.policies
  exact claim input h chosen plain worker seen negative

theorem isolation (input : check raw = .ok p) (h : IssuedClaims p e d brief output i)
    (chosen : d.params.isEmpty && !d.isMethod) (plain : Policy.Concrete h.graph)
    (negative : verdictAt? output i "isolation" ≠ some (.string "proved")) :
    Explains raw p h.graph d.name .isolated ((claimAt? output i "isolation").bind (field? · "firstUnsupported")) := by
  obtain ⟨_,_,_,alone,_,seen⟩ := h.policies
  exact claim input h chosen plain alone seen negative

end ViveProofs.Diagnostics.Policies
