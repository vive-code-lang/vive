import Vive.Core.Clamped.Plan
import Std.Data.HashMap.Lemmas
import Vive.Core.OwnerCapacity.Plan
import Vive.Core.Optimize.IncomingArity
import Vive.Core.ConservedBounds
import Vive.Core.Range.Select

namespace Vive.Core.CallBounds
open Reference

private def covered (cut : Clamped.Split caller pc) (capacity : OwnerCapacity.Certificate p caller cut.left.cap)
    (args : List Nat) (guard : Nat × Nat) : Bool :=
  ((args[guard.1]?).any fun owner => capacity.admits pc owner) &&
    ((args[guard.2]?).any fun i => [cut.left.base,cut.left.dst,cut.right.dst].contains i)

structure Site (p : Checked) (caller : CheckedProc) (pc : Nat) (args : List Nat)
    (cfg : Conserved.Config) (guards : List (Nat × Nat)) where
  cut : Clamped.Split caller pc
  inFrame : cut.right.dst < caller.decl.slots.length
  arity : incomingArity p caller = true
  capacity : OwnerCapacity.Certificate p caller cut.left.cap
  first : args[cfg.first]? = some cut.left.base
  middle : args[cfg.middle]? = some cut.left.dst
  stop : args[cfg.stop]? = some cut.right.dst
  covers : (cfg.fullGuards guards).all (covered cut capacity args) = true

def certify (p : Checked) (caller : CheckedProc) (arity : incomingArity p caller) (pc : Nat) (args : List Nat)
    (cut : Clamped.Split caller pc) (cfg : Conserved.Config) (guards : List (Nat × Nat)) :
    Option (Site p caller pc args cfg guards) := do
  if bounded : cut.right.dst < caller.decl.slots.length then
    if roles : args[cfg.first]? = some cut.left.base ∧ args[cfg.middle]? = some cut.left.dst ∧
        args[cfg.stop]? = some cut.right.dst then
      match done : OwnerCapacity.solve p caller cut.left.cap with
      | some table =>
        let capacity : OwnerCapacity.Certificate p caller cut.left.cap := ⟨table,done⟩
        if safe : (cfg.fullGuards guards).all (covered cut capacity args) then
          return ⟨cut,bounded,arity,capacity,roles.1,roles.2.1,roles.2.2,safe⟩
        else none
      | none => none
    else none
  else none

/-- A plain call preceded by a provable pair of clamped endpoints. -/
private structure Call (p : Checked) (name : String) where
  caller : CheckedProc
  member : caller ∈ p.procs
  arity : incomingArity p caller
  pc : Nat
  args : List Nat
  cut : Clamped.Split caller pc
  source : ∃ types yes no, caller.code[pc]? = some (.step (.call name types args []) yes no)

private def clampedCalls (p : Checked) : Std.DHashMap String (fun name => List (Call p name)) := Id.run do
  let arities := incomingArities p
  let mut calls := {}
  for member : caller in p.procs do
    unless Range.Search.eligible caller do continue
    unless caller.code.any (fun | .step (.select .lt ..) .. | .step (.select .le ..) .. => true | _ => false) do continue
    for pc in [:caller.code.size] do
      match atPC : caller.code[pc]? with
      | some (.step (.call name types args []) yes no) =>
        if let some cut := Clamped.split? caller pc then
          if agrees : arities.agrees caller then
            let call := ⟨caller,member,(incomingArities_eq p caller) ▸ agrees,pc,args,cut,types,yes,no,atPC⟩
            calls := calls.insert name (call :: calls.getD name [])
      | _ => pure ()
  return calls

/-- Native code generation consumes the same solved range and store tables that
    authorized callers to enter this procedure's specialized body. -/
structure Worker where
  proc : CheckedProc
  ranges : Range.Plan proc
  stores : Option (Conserved.Plan proc) := none
  callers : List (String × Nat) := []

private def planWorker (p : Checked) (proc : CheckedProc) (calls : List (Call p proc.decl.name)) : Worker := Id.run do
  if proc.decl.nativeLeaf.isSome then return ⟨proc,{},none,[]⟩
  let ranges := Range.select proc
  let base : Worker := ⟨proc,ranges,none,[]⟩
  if calls.isEmpty then return base
  let some full := Conserved.select proc ranges | return base
  let sites := calls.filterMap fun c =>
    if (certify p c.caller c.arity c.pc c.args c.cut full.config ranges.guards).isSome then
      some (c.caller.decl.name,c.pc) else none
  if sites.isEmpty then return base
  return ⟨proc,ranges,some full,sites⟩

def plan (p : Checked) : List Worker :=
  let calls := clampedCalls p
  p.procs.map fun proc => planWorker p proc (calls.getD proc.decl.name [])

/-- Each successful direct call is a plain instruction on the resolved
    graph and carries all the specialized worker's entry predicates. -/
def Authorized (p : Checked) (w : Worker) (name : String) (pc : Nat) :=
  ∃ caller ∈ p.procs, caller.decl.name = name ∧ ∃ args types yes no full,
    caller.code[pc]? = some (.step (.call w.proc.decl.name types args []) yes no) ∧
    w.stores = some full ∧ Nonempty (Site p caller pc args full.config w.ranges.guards)

private theorem issued (p : Checked) (proc : CheckedProc) (calls : List (Call p proc.decl.name)) :
    let w := planWorker p proc calls
    w.proc = proc ∧ ∀ name pc, (name,pc) ∈ w.callers → Authorized p w name pc := by
  unfold planWorker
  dsimp only [Id.run,bind,pure,Id.instMonad]
  split <;> try simp
  split <;> try simp
  split <;> try (solve | simp)
  split <;> try (solve | simp)
  refine ⟨rfl,?_⟩
  intro name pc member
  obtain ⟨c,_,hit⟩ := List.mem_filterMap.mp member
  split at hit <;> try contradiction
  rename_i available
  cases Option.some.inj hit
  obtain ⟨tys,yes,no,site⟩ := c.source
  exact ⟨_,c.member,rfl,_,_,_,_,_,site,rfl,⟨Option.get _ available⟩⟩

theorem plan_procedures (p : Checked) : (plan p).map (·.proc) = p.procs := by
  have source (q : CheckedProc) (cs : List (Call p q.decl.name)) : (planWorker p q cs).proc = q :=
    (issued p q cs).1
  simp [plan,List.map_map,Function.comp_def,source]

theorem planned (member : w ∈ plan p) :
    w.proc ∈ p.procs ∧ ∀ name pc, (name,pc) ∈ w.callers → Authorized p w name pc := by
  obtain ⟨proc,mem,rfl⟩ := List.mem_map.mp member
  have h := issued p proc ((clampedCalls p).getD proc.decl.name [])
  exact ⟨h.1.symm ▸ mem,h.2⟩

theorem determined (l : x ∈ plan p) (r : y ∈ plan p) (same : x.proc = y.proc) : x = y := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp l
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp r
  have eq : a = b := (issued ..).1.symm.trans (same.trans (issued ..).1)
  subst b; rfl

private def route (pcs : Std.HashMap String (List Nat)) (call : String × Nat) :=
  pcs.insert call.1 (call.2 :: pcs.getD call.1 [])

def directCalls (workers : List Worker) : Std.HashMap String (List Nat) :=
  workers.foldl (fun pcs w => w.callers.foldl route pcs) {}

private theorem route_eq (calls : List (String × Nat)) (pcs : Std.HashMap String (List Nat)) (name : String) :
    (calls.foldl route pcs).getD name [] =
      ((calls.filter (·.1 == name)).map Prod.snd).reverse ++ pcs.getD name [] := by
  induction calls generalizing pcs with
  | nil => simp
  | cons call rest ih =>
    rw [List.foldl_cons,ih]
    by_cases same : call.1 = name <;> simp [route,Std.HashMap.getD_insert,same,List.append_assoc]

/-- Each caller receives its routed sites in reverse visitation order, including duplicates. -/
theorem directCalls_eq (workers : List Worker) (name : String) :
    (directCalls workers).getD name [] =
      (((workers.flatMap (·.callers)).filter (·.1 == name)).map Prod.snd).reverse := by
  have flat : directCalls workers = (workers.flatMap (·.callers)).foldl route {} := by
    simp only [directCalls,List.flatMap_def,List.foldl_flatten,List.foldl_map]
  rw [flat,route_eq]
  simp

theorem direct_member (hit : pc ∈ (directCalls workers).getD name []) :
    ∃ w ∈ workers, (name,pc) ∈ w.callers := by
  rw [directCalls_eq,List.mem_reverse,List.mem_map] at hit
  obtain ⟨⟨n,k⟩,picked,rfl⟩ := hit
  obtain ⟨member,same⟩ := List.mem_filter.mp picked
  cases eq_of_beq same
  exact List.mem_flatMap.mp member

end Vive.Core.CallBounds
