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

private theorem fields (kind : CallPolicy) (d : Proc) (steps) (why : PolicyViolation) :
    Fields (policyDetail kind d steps why) d why := by
  refine ⟨rfl,rfl,rfl,?_,rfl,rfl⟩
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

private theorem hops (route : Witness.Route p r kind root req steps) :
    ∀ hop ∈ steps, hop.worker ∈ p.procs ∧ hop.Located := by
  induction route with
  | root => simp
  | next _ body ok used _ ih =>
    intro hop mem
    rcases List.mem_append.mp mem with old | new
    · exact ih _ old
    cases List.mem_singleton.mp new
    obtain ⟨_,hit,_,_,call,eq⟩ := used
    cases Option.some.inj (hit.symm.trans body)
    exact ⟨(findDecl?_member body).1,CallRestrictions.Hop.located _ ok call eq⟩

def hopLocation (hop : CallRestrictions.Hop) :=
  (hop.pc.bind fun i => hop.worker.decl.body[i]?).elim hop.worker.decl.location (·.location)

private theorem points (input : check raw = .ok p) (select : p.prepareRoots root = .ok (g,names))
    (found : Witness.Traced g r kind (concrete root) d steps why) :
    ∀ hop ∈ steps, hop.Located ∧ Specialization.Point raw p root (hopLocation hop) := by
  obtain ⟨_,_,path,_⟩ := found
  intro hop mem
  obtain ⟨worker,loc⟩ := hops path _ mem
  refine ⟨loc,?_⟩
  rw [Surface.RootSelection.cached_eq] at select
  have origin := Specialization.reachableNamed input select worker
  rcases loc with ⟨i,pc,_,_,_,_,_,_,_,_,op,_⟩ | ⟨pc,_⟩
  · obtain ⟨_,hit,point⟩ := origin.pc op
    simpa [hopLocation,pc,hit] using point
  unfold hopLocation
  rw [pc]
  exact origin.site (.inl rfl)

private theorem issued (read : callPolicy graph root kind = .ok value)
    (status : field? value "status" = some (.string "refuted")) :
    kind.Excludes graph root ∧ ∃ r d steps why, graph.callRestrictions [] kind = .ok r ∧
      r.diagnostic graph kind (concrete root) = .ok (some (d,steps,why)) ∧
      value = policyRefuted kind d steps why := by
  by_cases plain : ¬Policy.Materialized graph
  · have abstract := mt (Policy.materialized_iff graph).mp plain
    simp only [callPolicy,Bool.eq_false_iff.mpr abstract,Bool.not_false,Bool.false_eq_true,↓reduceIte] at read
    cases Except.ok.inj read
    change some (Value.string "unsupported") = some (.string "refuted") at status
    simp at status
  have materialized := Classical.byContradiction plain
  simp only [callPolicy,(Policy.materialized_iff graph).mpr materialized,Bool.not_true,Bool.false_eq_true,↓reduceIte] at read
  split at read
  · cases read
  rename_i r issued
  split at read
  · rename_i bad
    have cause := (Checked.restrictions_exact issued).mp (Std.HashSet.mem_iff_contains.mpr bad)
    simp only [pure_bind] at read
    obtain ⟨_,run,read⟩ := Result.bind_ok read
    split at read
    · exact ⟨cause,r,_,_,_,issued,run,(Except.ok.inj read).symm⟩
    · cases Except.ok.inj read
      change some (Value.string "unsupported") = some (.string "refuted") at status
      simp at status
  · cases Except.ok.inj read
    change some (Value.string "proved") = some (.string "refuted") at status
    simp at status

/-- A refutation is for the named static policy. Each path element is
    a feasible call PC or declared callback of the actual worker. -/
theorem refuted (read : callPolicy graph root kind = .ok value)
    (status : field? value "status" = some (.string "refuted")) :
    kind.Excludes graph root ∧ ∃ r d steps why, graph.callRestrictions [] kind = .ok r ∧
      Witness.Traced graph r kind (concrete root) d steps why ∧ (∀ hop ∈ steps, hop.Located) ∧
      value = policyRefuted kind d steps why := by
  obtain ⟨cause,r,d,steps,why,derived,run,eq⟩ := issued read status
  have trace := Witness.traced run
  refine ⟨cause,r,d,steps,why,derived,trace,?_,eq⟩
  obtain ⟨_,_,path,_⟩ := trace
  exact fun s m => (hops path s m).2

/-- A diagnostic contains a selected local issue and describes a real
    position in the input program or in a requested intrinsic. -/
def Explains (raw : Program) (p graph : Checked) (root : String) (kind : CallPolicy) (detail : Option Value) :=
  ∃ r d steps why v, graph.callRestrictions [] kind = .ok r ∧
    r.diagnostic graph kind (concrete root) = .ok (some (d,steps,why)) ∧
    Witness.Traced graph r kind (concrete root) d steps why ∧
    (∀ hop ∈ steps, hop.Located ∧ Specialization.Point raw p root (hopLocation hop)) ∧
    (row d why).isSome = why.pc.isSome ∧ Specialization.Point raw p root (location d why) ∧
    detail = some v ∧ Fields v d why ∧ field? v "policy" = some (encode (policyKey kind)) ∧
    field? v "model" = some (encode "static feasible-call policy") ∧ field? v "path" = some (encode (steps.map policyHop))

theorem explains (input : check raw = .ok p) (select : p.prepareRoots root = .ok (graph,names))
    (read : callPolicy graph root kind = .ok value) (status : field? value "status" = some (.string "refuted")) :
    Explains raw p graph root kind (field? value "firstUnsupported") := by
  obtain ⟨_,r,d,steps,why,derived,hit,rfl⟩ := issued read status
  have trace := Witness.traced hit
  obtain ⟨exact_,point⟩ := site input select trace.located
  exact ⟨r,d,steps,why,_,derived,hit,trace,points input select trace,exact_,point,rfl,fields ..,rfl,rfl,rfl⟩

/-- The direct closure of the requested root suffices for completeness,
    even when the other workers retain method registrations. -/
theorem direct_iff {p : Checked} (select : p.prepareRoots root = .ok (graph,names)) (direct : Witness.Direct graph root)
    (eligible : Policy.Materialized graph) (read : callPolicy graph root kind = .ok value) :
    field? value "status" = some (.string "refuted") ↔ kind.Excludes graph root := by
  refine ⟨fun status => (refuted read status).1,?_⟩
  intro bad
  simp only [callPolicy,(Policy.materialized_iff graph).mpr eligible,Bool.not_true,Bool.false_eq_true,↓reduceIte] at read
  split at read
  · cases read
  rename_i r issued
  have blocked := Std.HashSet.mem_iff_contains.mp ((Checked.restrictions_exact issued).mpr bad)
  obtain ⟨d,path,why,found,_⟩ := Witness.direct (root := concrete root) direct (Packages.WorkerLookup.prepared select)
    (query_workers select) issued bad
  obtain ⟨steps,hit,_⟩ := Witness.recover found
  change r.diagnostic graph kind ⟨root,[]⟩ = _ at hit
  simp only [blocked,if_true,pure_bind,hit,bind,Except.bind,pure,Except.pure] at read
  cases Except.ok.inj read
  rfl

theorem reused_iff {p : Checked} (select : p.prepareRoots root = .ok (graph,[]))
    (entry : p.methods.lookup root = none)
    (callbacks : ∀ q ∈ graph.procs, ∀ n ts, q.decl.callback = some (n,ts) → p.methods.lookup n = none)
    (eligible : Policy.Materialized graph) (read : callPolicy graph root kind = .ok value) :
    field? value "status" = some (.string "refuted") ↔ kind.Excludes graph root :=
  direct_iff select (Witness.Direct.reused select entry callbacks) eligible read

theorem report (input : check raw = .ok p) (select : p.prepareRoots root = .ok (graph,names))
    (plain : Policy.Concrete graph) (read : callPolicy graph root kind = .ok value)
    (negative : field? value "status" ≠ some (.string "proved")) :
    field? value "status" = some (.string "refuted") ∧ Explains raw p graph root kind (field? value "firstUnsupported") := by
  have bad : kind.Excludes graph root := Classical.byContradiction fun valid =>
    negative ((Policy.callPolicy_iff read).mpr ⟨plain.2,valid⟩)
  have status := (direct_iff select (Witness.Direct.empty plain.1) plain.2 read).mpr bad
  exact ⟨status,explains input select read status⟩

theorem refuted_iff (input : check raw = .ok p) (select : p.prepareRoots root = .ok (graph,names))
    (plain : Policy.Concrete graph) (read : callPolicy graph root kind = .ok value) :
    field? value "status" = some (.string "refuted") ↔ kind.Excludes graph root :=
  ⟨fun status => (refuted read status).1,
    fun bad => (report input select plain read (fun ok => ((Policy.callPolicy_iff read).mp ok).2 bad)).1⟩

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
  exact (report input select plain got negative).2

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

/-- The policy name and the compact/full location payload agree
    with the static path even when the input registers other methods. -/
theorem refutedClaim (input : check raw = .ok p) (h : IssuedClaims p e d brief output i)
    (chosen : d.params.isEmpty && !d.isMethod) (kind : CallPolicy) (published : kind ≠ .noFault)
    (status : verdictAt? output i (policyKey kind) = some (.string "refuted")) :
    kind.Excludes h.graph d.name ∧
      Explains raw p h.graph d.name kind ((claimAt? output i (policyKey kind)).bind (field? · "firstUnsupported")) := by
  have pair : ∃ v, callPolicy h.graph d.name kind = .ok v ∧ h.rows.lookup (policyKey kind) = some v := by
    obtain ⟨w,a,worker,alone,seen,found⟩ := h.policies
    cases kind with
    | concurrent => exact ⟨w,worker,seen⟩
    | isolated => exact ⟨a,alone,found⟩
    | noFault => contradiction
  obtain ⟨v,read,seen⟩ := pair
  rw [h.verdict,verdict?,seen] at status
  rw [h.field,seen]
  simp only [show recorded "firstUnsupported" = true from rfl,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_false]
  exact ⟨(refuted read status).1,explains input (h.concrete chosen) read status⟩

end ViveProofs.Diagnostics.Policies
