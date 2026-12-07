-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Saved

namespace Vive.Core.SSA.Builder

/-- If all incoming edges are the exits of one instruction and the slot
    survives both, the join cannot change its incoming name. -/
private theorem Named.forward {cfg : CFG}
    (order : cfg.predecessors[pc]! = [.from prev x,.from prev y])
    (yes : cfg.effects[prev]!.success.lookup i = none)
    (no : cfg.effects[prev]!.refusal.lookup i = none)
    (source : Named cfg prev i v) : Named cfg pc i v := by
  have reached (e : Exit) : Incoming cfg (.from prev e) i v := by
    refine .kept ?_ source
    cases e <;> first | exact yes | exact no | rfl
  by_cases self : v = .param pc i
  · rw [self]; exact .parameter
  refine .common [(.from prev y,v),(.from prev x,v)] (by simp [order]) ?_ ?_
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> apply reached
  · simp [Value.commonIncoming?,self,guard]

private abbrev Writes := Std.TreeMap Nat Nat

private def mark (pc : Nat) (ws : List (Nat × Definition)) (seen : Writes) :=
  ws.foldl (fun m w => m.insert w.1 pc) seen

private theorem skipped {ws : List (Nat × Definition)} {seen : Writes}
    (miss : (mark pc ws seen)[i]? ≠ some pc) :
    (mark pc ws seen)[i]? = seen[i]? ∧ ws.lookup i = none := by
  induction ws generalizing seen with
  | nil => exact ⟨rfl,rfl⟩
  | cons w tail ih =>
    obtain ⟨k,v⟩ := w
    have ⟨same,none_⟩ := ih (seen:=seen.insert k pc) miss
    change (mark pc tail (seen.insert k pc))[i]? = seen[i]? ∧ _
    rw [same,Std.TreeMap.getElem?_insert]
    split
    · exfalso; apply miss; change (mark pc tail (seen.insert k pc))[i]? = _; simp_all
    · rename_i ne
      have diff : (i == k) = false := by simp; rintro rfl; simp at ne
      simp [List.lookup,diff,none_]

private structure Chain (cfg : CFG) (pc : Nat) where
  start : Nat
  writes : Writes
  back : ∀ i v, Named cfg (writes[i]?.getD start) i v → Named cfg pc i v

private def beginChain (cfg : CFG) (pc : Nat) : Chain cfg pc :=
  ⟨pc,{},by simp⟩

private def Chain.extend (prior : Chain cfg prev) (pc : Nat)
    (order : ∃ x y, cfg.predecessors[pc]! = [.from prev x,.from prev y]) : Chain cfg pc :=
  let effect := cfg.effects[prev]!
  let ws := mark pc effect.refusal (mark pc effect.success prior.writes)
  ⟨prior.start,ws,by
    intro i v src
    by_cases hit : ws[i]? = some pc
    · simpa only [hit,Option.getD_some] using src
    obtain ⟨tail,no⟩ := skipped hit
    obtain ⟨earlier,yes⟩ := skipped (tail ▸ hit)
    obtain ⟨_,_,order⟩ := order
    exact Named.forward order yes no (prior.back i v (by simpa only [ws,tail,earlier] using src))⟩

private abbrev Chains (cfg : CFG) := Std.DHashMap Nat (Chain cfg)

private def parent? (cfg : CFG) (pc : Nat) :
    Option {prev // ∃ x y, cfg.predecessors[pc]! = [.from prev x,.from prev y]} :=
  match cfg.predecessors[pc]! with
  | [.from a x,.from b y] =>
    if same : a = b ∧ a < pc then some ⟨a,x,y,by rw [same.1]⟩ else none
  | _ => none

/-- In a sequence of rejoined exits, keep the first join and the last
    join that writes each slot. Adjacent rows share their unchanged keys. -/
private def chains (cfg : CFG) : Chains cfg := Id.run do
  let mut out : Chains cfg := {}
  for pc in [:cfg.predecessors.size] do
    let some p := parent? cfg pc | continue
    unless (parent? cfg p.val).isSome do continue
    let prior := out.getD p.val (beginChain cfg p.val)
    out := out.insert pc (prior.extend pc p.property)
  return out

private structure Renaming (s : Type) where
  cfg : CFG
  chains : Thunk (Chains cfg)
  values : ST.Ref s (Stored cfg)
  parameters : ST.Ref s (Parameters cfg)
  edges : Array (List Edge × Nat)
  order : edges = cfg.predecessors.map (fun es => (es.reverse,es.length))

private theorem Renaming.plan (r : Renaming s) (pc : Nat) (rows : List (Edge × Value))
    (read : rows.map Prod.fst = r.cfg.predecessors[pc]!.reverse) :
    r.edges[pc]! = (rows.map Prod.fst,rows.length) := by
  have length : r.cfg.predecessors[pc]!.length = rows.length := by simpa using (congrArg List.length read).symm
  rw [read,←length,r.order]
  simp only [getElem!_def,Array.getElem?_map]
  cases r.cfg.predecessors[pc]? <;> rfl

private abbrev Link (cfg : CFG) (first : Edge) (slot : Nat) :=
  {e : Edge // ∀ v, Incoming cfg e slot v → Incoming cfg first slot v}

private theorem Link.back (link : Link cfg first slot) (h : link.val = e) (proof : Incoming cfg e slot v) :
    Incoming cfg first slot v := link.property v (h.symm ▸ proof)

private def Renaming.earlier? (r : Renaming s) (pc i : Nat) :
    Option {prev // ∀ v, Named r.cfg prev i v → Named r.cfg pc i v} := do
  let p ← parent? r.cfg pc
  guard (parent? r.cfg p.val).isSome
  let chain ← r.chains.get.get? pc
  let start := chain.writes[i]?.getD chain.start
  guard (start != pc)
  return ⟨start,chain.back i⟩

/-- Memoize demanded bindings in place. Install a join's provisional name
    before following its backedges. Single predecessors forward directly. -/
private partial def Renaming.read (r : Renaming s) (pc slot : Nat) : ST s (Name r.cfg pc slot) := do
  if hold : r.cfg.fixedInputs[slot]! then return ⟨.input slot,.fixed hold⟩
  if let some v := (← r.values.get).find pc slot then return v
  let head := r.cfg.heads[pc]!
  let fromEdge : (e : Edge) → ST s (InputName r.cfg e slot) := fun first => do
    let mut link : Link r.cfg first slot := ⟨first,fun _ proof => proof⟩
    repeat
      let route := link
      match current : route.val with
      | .entry => return ⟨if r.cfg.entry[slot]! then .input slot else .vacant,route.back current .entry⟩
      | .from prev exit =>
        match h : r.cfg.effects[prev]!.definition exit slot with
        | some (.value v) => return ⟨v,route.back current (.write h)⟩
        | some (.copy src) =>
          let v ← Renaming.read r prev src
          return ⟨v.val,route.back current (.copied h v.property)⟩
        | none =>
          -- An incoming operand can cross many unchanged edges. Only joins
          -- and actual IR uses need a binding in the persistent SSA table.
          if let some v := (← r.values.get).find prev slot then return ⟨v.val,route.back current (.kept h v.property)⟩
          match hit : r.cfg.previous prev slot with
          | some (_, .value v) => return ⟨v,route.back current (.kept h (.write hit))⟩
          | some (atPC, .copy src) =>
            let v ← Renaming.read r atPC src
            return ⟨v.val,route.back current (.kept h (.copied hit v.property))⟩
          | none =>
            let head := r.cfg.heads[prev]!
            match one : r.cfg.predecessors[head]! with
            | [_] =>
              link := ⟨r.cfg.sharedIncoming[head]!,fun _ src => route.back current (.kept h (.head hit (.earlier one src)))⟩
            | _ =>
              let v ← Renaming.read r head slot
              return ⟨v.val,route.back current (.kept h (.head hit v.property))⟩
    return default
  let v : Name r.cfg pc slot ← match hit : r.cfg.previous pc slot with
    | some (_, .value v) => pure ⟨v,.write hit⟩
    | some (atPC, .copy src) => do
      let v ← Renaming.read r atPC src
      pure ⟨v.val,.copied hit v.property⟩
    | none =>
      if head != pc then do
        let v ← Renaming.read r head slot
        pure ⟨v.val,.head hit v.property⟩
      else match order : r.cfg.predecessors[pc]! with
        | [] => pure ⟨.vacant,.orphan order⟩
        | [edge] => do
          let v ← fromEdge edge
          pure ⟨v.val,.sole order v.property⟩
        | edges => do
          if let some prior := r.earlier? pc slot then
            let v ← Renaming.read r prior.val slot
            pure ⟨v.val,prior.property _ v.property⟩
          else
            let key := Value.param pc slot
            r.values.modify (·.record pc slot ⟨key,.parameter⟩)
            let incoming ← Parameter.rows fromEdge edges
            have next : incoming.1.map Prod.fst = r.cfg.predecessors[pc]!.reverse := by rw [order]; exact incoming.2.1
            let plan := r.edges[pc]!
            have packed : Supplied r.cfg (Parameter.pack key plan.1 plan.2 incoming.val) := by
              rw [show plan = _ from r.plan pc _ next]
              exact .pack _ _ _ next incoming.2.2
            r.parameters.modify (·.push key plan incoming.val packed)
            match common : key.commonIncoming? (incoming.val.map Prod.snd) with
            | some v => pure ⟨v,.common _ next incoming.2.2 common⟩
            | none => pure ⟨key,.parameter⟩
  r.values.modify (·.record pc slot v)
  return v

def nameValues (cfg : CFG) (size : Nat) : Renamed cfg × Parameter.Batch := runST fun s => do
  let effects := cfg.effects
  let names : Renaming s := ⟨cfg,Thunk.mk (fun _ => chains cfg), ← ST.mkRef (Stored.empty size), ← ST.mkRef Parameters.empty,
    cfg.predecessors.map (fun es => (es.reverse, es.length)),rfl⟩
  -- Only copies and block parameters can acquire a different storage home.
  -- Remember those uses in source order while their definitions are in hand.
  let mut homeUses := #[]
  for h : pc in [:effects.size] do
    for i in effects[pc].reads do
      let v := (← names.read pc i).val
      if (v matches .param ..) || v.home?.any (· != i) then
        homeUses := homeUses.push (pc,i,v)
  let parameters ← names.parameters.get
  let first := aliases parameters.val
  for (pc,i,v) in homeUses do
    let value := if first.isEmpty then v else first.resolve v
    if let some other := value.home? then
      if i != other then discard <| names.read pc other
  let allParams ← names.parameters.get
  let a := if allParams.val.size == parameters.val.size then first else aliases allParams.val
  have generated : ∃ p : Parameters cfg, aliases p.1 = a := by
    unfold a
    split <;> first | exact ⟨parameters,rfl⟩ | exact ⟨allParams,rfl⟩
  let raw ← names.values.get
  let values := raw.rename a generated
  let ps := allParams.batch
  let params := if a.isEmpty then ps else ps.rename a.contains a.resolve
  return (values,params)

end Vive.Core.SSA.Builder
