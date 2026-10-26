import Vive.Values.Clamped
import Vive.Values.OwnerCapacity
import Vive.Values.ConservedReference

namespace Vive.Values.CallBounds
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

def certify (p : Checked) (caller : CheckedProc) (pc : Nat) (args : List Nat)
    (cut : Clamped.Split caller pc) (cfg : Conserved.Config) (guards : List (Nat × Nat)) :
    Option (Site p caller pc args cfg guards) := do
  if bounded : cut.right.dst < caller.decl.slots.length then
    if roles : args[cfg.first]? = some cut.left.base ∧ args[cfg.middle]? = some cut.left.dst ∧
        args[cfg.stop]? = some cut.right.dst then
      match done : OwnerCapacity.solve p caller cut.left.cap with
      | some table =>
        let capacity : OwnerCapacity.Certificate p caller cut.left.cap := ⟨table,done⟩
        if safe : (cfg.fullGuards guards).all (covered cut capacity args) = true ∧ incomingArity p caller = true then
          return ⟨cut,bounded,safe.2,capacity,roles.1,roles.2.1,roles.2.2,safe.1⟩
        else none
      | none => none
    else none
  else none

private theorem any_some {o : Option α} (h : o.any test = true) : ∃ x, o = some x ∧ test x = true := by
  cases o with
  | none => contradiction
  | some x => exact ⟨x,rfl,h⟩

/-- The caller supplies every entry predicate used to omit a callee load or
    store check. Each word and owner is mapped through the actual argument list. -/
theorem Site.guards (site : Site p caller pc args cfg gates)
    (trace : History p policy caller start pc s) (shape : s.size = caller.decl.slots.length) :
    cfg.guardsHold gates (entrySlots callee (args.map (fun i => s[i]!)).toArray) := by
  have inside : site.cut.right.dst < s.size := by simpa only [shape] using site.inFrame
  obtain ⟨lo,mid,hi,cap,l,m,h,n,lm,mh,hn⟩ := site.cut.values trace.toRaw inside
  have first := OwnerHeaders.entry_word (callee := callee) (List.mem_zipIdx_iff_getElem?.mpr site.first) l
  have middle := OwnerHeaders.entry_word (callee := callee) (List.mem_zipIdx_iff_getElem?.mpr site.middle) m
  have stop := OwnerHeaders.entry_word (callee := callee) (List.mem_zipIdx_iff_getElem?.mpr site.stop) h
  have lm := UInt64.le_iff_toNat_le.mp lm
  have mh := UInt64.le_iff_toNat_le.mp mh
  have hn := UInt64.le_iff_toNat_le.mp hn
  refine ⟨by rw [first,middle]; exact lm,by rw [middle,stop]; exact mh,?_⟩
  intro g member
  obtain ⟨owner,word⟩ := g
  have accepted := List.all_eq_true.mp site.covers (owner,word) member
  obtain ⟨holds,memberWord⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨storage,atOwner,admitted⟩ := any_some holds
  obtain ⟨scalar,atWord,used⟩ := any_some memberWord
  have capacity := (site.capacity.reference_bound trace admitted).extent n
  have gotOwner : (storage,owner) ∈ args.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atOwner
  have gotWord : (scalar,word) ∈ args.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atWord
  rw [OwnerHeaders.entry_extent gotOwner]
  apply Nat.le_trans _ capacity
  simp only [List.contains_iff_mem,List.mem_cons,List.mem_nil_iff,or_false] at used
  rcases used with rfl | rfl | rfl
  · rw [OwnerHeaders.entry_word gotWord l]
    exact Nat.le_trans lm (Nat.le_trans mh hn)
  · rw [OwnerHeaders.entry_word gotWord m]
    exact Nat.le_trans mh hn
  · rw [OwnerHeaders.entry_word gotWord h]
    exact hn

/-- The call gate holds on all actual interpreter prefixes, including one
    whose continuation later faults or runs out of fuel. -/
theorem Site.on_prefix (site : Site p caller pc args cfg gates)
    (reach : Reachable p policy root rootArgs initial caller pc s)
    (member : root ∈ p.procs) (arity : rootArgs.size = root.decl.args.length) :
    cfg.guardsHold gates (entrySlots callee (args.map (fun i => s[i]!)).toArray) := by
  obtain ⟨_,path⟩ := reach.history
  exact site.guards path (reach.frame_size member arity site.arity)

/-- A plain call preceded by a provable pair of clamped endpoints. -/
private structure Call where
  caller : CheckedProc
  pc : Nat
  args : List Nat
  cut : Clamped.Split caller pc

private def clampedCalls (p : Checked) : Std.HashMap String (List Call) := Id.run do
  let mut calls := {}
  for caller in p.procs do
    if caller.code.size > 96 || caller.decl.slots.length > 32 then continue
    unless caller.code.any (fun | .step (.select .lt ..) .. | .step (.select .le ..) .. => true | _ => false) do continue
    for (instr,pc) in caller.code.toList.zipIdx do
      let .step (.call name _ args []) .. := instr | continue
      let some cut := Clamped.split? caller pc | continue
      calls := calls.insert name (⟨caller,pc,args,cut⟩ :: calls.getD name [])
  return calls

/-- Native code generation consumes the same solved range and store tables that
    authorized callers to enter this procedure's specialized body. -/
structure Worker where
  proc : CheckedProc
  ranges : Range.Plan proc
  stores : Option (Conserved.Plan proc) := none
  callers : List (String × Nat) := []

private def planWorker (p : Checked) (calls : List Call) (proc : CheckedProc) : Worker := Id.run do
  if proc.decl.foreignSymbol.isSome || proc.decl.byteMap.isSome then return ⟨proc,{},none,[]⟩
  let ranges := Range.select proc
  let base : Worker := ⟨proc,ranges,none,[]⟩
  if calls.isEmpty then return base
  let some full := Conserved.select proc ranges | return base
  let sites := calls.filterMap fun c =>
    if (certify p c.caller c.pc c.args c.cut full.config ranges.guards).isSome then
      some (c.caller.decl.name,c.pc) else none
  if sites.isEmpty then return base
  return ⟨proc,ranges,some full,sites⟩

def plan (p : Checked) : List Worker :=
  let calls := clampedCalls p
  p.procs.map fun proc => planWorker p (calls.getD proc.decl.name []) proc

def directCalls (workers : List Worker) : Std.HashMap String (List Nat) := Id.run do
  let mut pcs := {}
  for w in workers do
    for (name,pc) in w.callers do
      pcs := pcs.insert name (pc :: pcs.getD name [])
  return pcs

end Vive.Values.CallBounds
