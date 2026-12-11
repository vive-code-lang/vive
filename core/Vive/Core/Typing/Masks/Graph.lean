-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Contracts

/-! Forget and replace only the occupancy and exceptional unwind rows.
    The allocated slots, instructions, named call edges and all other
    metadata stay fixed. -/
namespace Vive.Core.Typing.Masks

abbrev Rows := Array Occupancy × Cleanup
abbrev Labels := Proc → Rows

def put (labels : Labels) (q : CheckedProc) : CheckedProc :=
  let (occupancy,cleanup) := labels q.decl
  {q with occupancy,cleanup}

def mark (p : Checked) (labels : Labels) := {p with procs := p.procs.map (put labels)}

theorem overwrites : mark (mark p old) labels = mark p labels := by
  simp only [mark,List.map_map]
  rfl

private theorem targets (name : String) :
    (mark p labels).findProc? name = (p.findProc? name).map (put labels) := by
  simp only [Checked.findProc?_eq,mark,List.find?_map]
  rfl

theorem same_env (d : Proc) : env (mark p labels) d plan = env p d plan := by
  unfold env Env.ofLookup
  have quiet : (fun n => ((mark p labels).findProc? n).any (fun q => q.decl.fixedExit q.code)) =
      (fun n => (p.findProc? n).any (fun q => q.decl.fixedExit q.code)) := by
    funext name; rw [targets]; cases p.findProc? name <;> rfl
  rw [quiet]
  dsimp only
  congr 1; funext name; rw [targets]; cases p.findProc? name <;> rfl

private theorem preservation : CallFrame.bodies (mark p labels) = CallFrame.bodies p := by
  funext n
  simp only [CallFrame.bodies,CallFrame.bodies.lookup,Thunk.get,Contracts.indexed,targets]
  cases p.findProc? n <;> rfl

theorem contexts : Contexts (mark p labels) plan (qs.map (put labels)) frames ↔ Contexts p plan qs frames := by
  induction qs generalizing frames with
  | nil => constructor <;> intro h <;> cases h <;> exact .nil
  | cons q qs ih =>
    have flow : env (mark p labels) (put labels q).decl plan = env p q.decl plan := same_env _
    constructor
    · intro h
      cases h with
      | external skip later => exact .external skip (ih.mp later)
      | worker run fixed later =>
        rw [flow] at fixed
        exact .worker run fixed (ih.mp later)
    · intro h
      cases h with
      | external skip later => exact .external skip (ih.mpr later)
      | worker run fixed later =>
        rw [← flow] at fixed
        exact .worker run fixed (ih.mpr later)

private theorem found_map : Found (x.map f) test ↔ Found x (test ∘ f) := by
  cases x <;> simp [Found]

private theorem retains : Retains (mark p labels) active keys ↔ Retains p active keys := by
  simp only [Retains,targets,found_map]
  rfl

private theorem fork : Fork (mark p labels) (put labels q) h site ctx ↔ Fork p q h site ctx := by
  simp only [Fork,targets,found_map]
  rfl

private theorem authorizes (ok : Authorized p q pc held faulty ctx ins) :
    Authorized (mark p labels) (put labels q) pc held faulty ctx ins := by
  unfold Authorized at *
  split <;> try assumption
  · rw [targets,found_map]; exact ok
  · obtain ⟨site,got,allowed⟩ := ok
    exact ⟨site,got,fork.mpr allowed⟩
  · split at ok <;> simp_all; exact ok

private theorem same_protocols : protocols (mark p labels) = protocols p := by
  simp only [protocols,mark,List.any_map]
  rfl

private theorem grants (ok : Protocols p q held faulty) :
    Protocols (mark p labels) (put labels q) held faulty := by
  refine ⟨ok.1,ok.2.1,fun pc hi state present => ?_⟩
  obtain ⟨_,hit,permit⟩ := ok.2.2 pc hi state present
  exact ⟨_,hit,authorizes permit⟩

/-- All well-recorded encodings agree on occupied bits and on every
    destructor obligation, including open resource partitions. -/
theorem agrees (old : Recorded g q pc s) (fresh : Recorded g r pc s) :
    (∀ i < g.slots.size, q.occupiedAt pc i = r.occupiedAt pc i) ∧
    (∀ i, i ∈ q.unwindAt pc ↔ i ∈ r.unwindAt pc) := by
  have both (i) (bound : i < s.frame.size) :
      q.occupiedAt pc i = r.occupiedAt pc i ∧ (i ∈ q.unwindAt pc ↔ i ∈ r.unwindAt pc) := by
    have hit : (s.frame[i],i) ∈ s.frame.toList.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [bound])
    have a := (old.2.2.2.2 _ hit).2
    have b := (fresh.2.2.2.2 _ hit).2
    exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩
  refine ⟨fun i hi => (both i (by rwa [old.2.1])).1,fun i => ?_⟩
  exact ⟨fun h => (both i (old.2.2.2.1 _ h)).2.mp h,fun h => (both i (fresh.2.2.2.1 _ h)).2.mpr h⟩

private theorem permitted (ok : Permitted g n q pc ins)
    (same : ∀ i, i ∈ q.unwindAt pc ↔ i ∈ (put labels q).unwindAt pc) :
    Permitted g n (put labels q) pc ins := by
  refine ⟨ok.1,ok.2.1,fun duty hit => ok.2.2 _ ?_⟩
  simp only [needs] at hit ⊢
  cases effect : ins.faultArgsWith (fun name _ => n.faulty.contains name) <;> rw [effect] at hit <;> dsimp only at *
  · exact hit
  rcases List.mem_append.mp hit with local_ | unwind
  · exact List.mem_append_left _ local_
  obtain ⟨i,hi,h⟩ := List.mem_filterMap.mp unwind
  exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨i,(same _).mpr hi,h⟩)

theorem preserves (typed : WellTyped p root n)
    (restore : ∀ q ∈ p.procs, body q → ∀ pc < q.code.size, ∀ s, n.point q.decl.name pc = some s →
      Recorded (env p q.decl n.plan) q pc s → Recorded (env p q.decl n.plan) (put labels q) pc s) :
    WellTyped (mark p labels) root n := by
  refine ⟨?_,?_,typed.records,typed.fields,?_,typed.permissions,retains.mpr typed.shared,?_,?_⟩
  · rw [targets,found_map]; exact typed.entry
  · simp only [mark,List.map_map]; exact typed.procedures
  · rw [CallFrame.validates,preservation]; exact typed.preservation
  · rw [same_protocols]
    intro enabled q mem
    obtain ⟨_,hit,rfl⟩ := List.mem_map.mp mem
    exact grants (typed.grants enabled _ hit)
  intro proc member
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp member
  obtain ⟨boundary,sites⟩ := typed.atProc q hq
  simp only [Procedure,same_env]
  refine ⟨boundary,?_⟩
  have same : body (put labels q) = body q := rfl
  rw [same]
  by_cases impl : body q
  · rw [if_pos impl] at sites ⊢
    refine ⟨sites.1,sites.2.1,fun pc hi s hit => ?_⟩
    obtain ⟨old,ins,here,may,use,edges⟩ := sites.2.2 pc hi s hit
    have fresh := restore q hq impl pc hi s hit old
    exact ⟨fresh,ins,here,permitted may (agrees old fresh).2,use,edges⟩
  rw [if_neg impl] at sites ⊢
  exact sites

private def original (p : Checked) (d : Proc) : Rows :=
  (p.findProc? d.name).elim (#[],.explicit #[]) fun q => (q.occupancy,q.cleanup)

private theorem found {qs : List CheckedProc} (mem : q ∈ qs) (names : (qs.map (fun x : CheckedProc => x.decl.name)).Nodup) :
    qs.find? (·.decl.name == q.decl.name) = some q := by
  induction qs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | more
    · simp
    have others := List.nodup_cons.mp names
    have diff : x.decl.name ≠ q.decl.name := fun h => others.1 (by dsimp; rw [h]; exact List.mem_map_of_mem more)
    simp [diff,ih more others.2]

private theorem original_put (mem : q ∈ p.procs) (names : (p.procs.map (·.decl.name)).Nodup) :
    put (original p) (put labels q) = q := by
  simp [put,original,Checked.findProc?_eq,found mem names]

theorem unmark (typed : WellTyped (mark p labels) root n)
    (restore : ∀ q ∈ p.procs, body q → ∀ pc < q.code.size, ∀ s, n.point q.decl.name pc = some s →
      Recorded (env p q.decl n.plan) (put labels q) pc s → Recorded (env p q.decl n.plan) q pc s) :
    WellTyped p root n := by
  have names : (p.procs.map (·.decl.name)).Nodup := by
    have known := typed.procedures
    simp only [mark,List.map_map] at known
    exact known
  have same : mark (mark p labels) (original p) = p := by
    have list : (p.procs.map (put labels)).map (put (original p)) = p.procs := by
      rw [List.map_map]
      exact (List.map_congr_left (fun _ h => original_put h names)).trans (List.map_id _)
    simp only [mark,list]
  rw [← same]
  apply preserves typed
  intro q mem inside pc hi s hit old
  obtain ⟨q,h,rfl⟩ := List.mem_map.mp mem
  rw [same_env,original_put h names]
  rw [same_env] at old
  exact restore q h inside pc hi s hit old

end Vive.Core.Typing.Masks
