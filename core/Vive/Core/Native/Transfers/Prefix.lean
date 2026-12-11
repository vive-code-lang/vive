-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Transfers.Local
import Vive.Core.CLayout.Inventory
import Vive.Core.Check.Flow.AccessFacts
import Vive.Core.Check.Flow.Presence
import Vive.Core.Reference.FrameOccupancy.Entry
import Vive.Core.Typing.Traversal

/-! A private array and its construction prefix can occupy the same storage.
    Only the handoff touches both places. The host provides the common address
    of the prefix and its first field, the array. -/

namespace Vive.Core.Native.PrefixHome

private theorem free (notBusy : !(blocked q pairs).contains a)
    (pair : pairs[a]? = some c) (other : pairs[c]? = some a) (hit : q.code[pc]? = some (.step op y n))
    (use_ : a ∈ touched op) (own : q.occupiedAt pc c ∨ c ∈ touched op) :
    handoff op a c ∨ handoff op c a := by
  by_cases forward : handoff op a c
  · exact .inl forward
  by_cases reverse : handoff op c a
  · exact .inr reverse
  have active : pairs.contains a := by simp [Std.HashMap.contains_eq_isSome_getElem?,pair]
  have active' : pairs.contains c := by simp [Std.HashMap.contains_eq_isSome_getElem?,other]
  have inside : a ∈ conflicts q pairs pc := by
    simp [conflicts,hit,use_,pair,own,forward,reverse,active,active',Std.HashSet.contains_ofList]
  have pcOK := (Array.getElem?_eq_some_iff.mp hit).1
  have used : a ∈ (List.range q.code.size).flatMap (conflicts q pairs) :=
    List.mem_flatMap.mpr ⟨pc,List.mem_range.mpr pcOK,inside⟩
  simp [blocked,Std.HashSet.contains_ofList,used] at notBusy

theorem pair_separated (ok : compatible (blocked q pairs) pairs a c)
    (hit : q.code[pc]? = some (.step op y n)) :
    handoff op a c ∨ handoff op c a ∨
    (a ∈ touched op → ¬(q.occupiedAt pc c ∨ c ∈ touched op)) ∧
    (c ∈ touched op → ¬(q.occupiedAt pc a ∨ a ∈ touched op)) := by
  by_cases fwd : handoff op a c
  · exact Or.inl fwd
  by_cases rev : handoff op c a
  · exact Or.inr (Or.inl rev)
  simp only [compatible,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨ac,ca⟩,af⟩,cf⟩ := ok
  refine Or.inr (Or.inr ⟨fun use_ live => ?_,fun use_ live => ?_⟩)
  · exact (free af ac ca hit use_ live).elim fwd rev
  · exact (free cf ca ac hit use_ live).elim rev fwd

theorem pair_unique (first : compatible blockedPairs pairs a c)
    (second : compatible blockedPairs pairs x c) : a = x := by
  simp only [compatible,Bool.and_eq_true,beq_iff_eq] at first second
  exact Option.some.inj (first.1.1.2.symm.trans second.1.1.2)

theorem installed (hit : (install q pairs homes choices)[a]? = some place)
    (fresh : homes[a]? ≠ some place) :
    place.2 = [0] ∧ compatible (blocked q pairs) pairs a place.1 ∧ (a,place.1) ∈ choices := by
  let valid := fun (s : Homes) => s[a]? = some place →
    place.2 = [0] ∧ compatible (blocked q pairs) pairs a place.1 ∧ (a,place.1) ∈ choices
  suffices ready : valid (install q pairs homes choices) from ready hit
  apply List.foldlRecOn
  · exact fun present => (fresh present).elim
  rintro prior ih ⟨x,c⟩ member
  by_cases admitted : compatible (blocked q pairs) pairs x c
  · simp only [admitted,↓reduceIte]
    intro here
    rw [Std.HashMap.getElem?_insert] at here
    split at here
    · rename_i same
      cases eq_of_beq same
      cases Option.some.inj here
      exact ⟨rfl,admitted,member⟩
    exact ih here
  · simpa [admitted] using ih

theorem fresh_local (ok : fresh e (reserved homes) i) :
    i ≥ e.argumentCount ∧ ¬ e.slots[i]!.canForget ∧
    ∀ x root path, homes[x]? = some (root,path) → i ≠ x ∧ i ≠ root := by
  simp only [fresh,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  refine ⟨ok.1.1,by simpa using ok.2,?_⟩
  intro x root path h
  have inside := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h
  have reservedAt (k : Nat) (member : k ∈ [x,root]) : (reserved homes).contains k := by
    simp only [reserved,Std.HashSet.contains_ofList,List.contains_iff_mem]
    exact List.mem_flatMap.mpr ⟨_,inside,member⟩
  constructor <;> intro eq <;> subst i
  · have := reservedAt x (.head _)
    simp_all
  · have := reservedAt root (.tail _ (.head _))
    simp_all

/-- All new placements use a single matching. Older field placements
    and physical procedure arguments stay separate. -/
theorem planned (e : Emitter) (homes : Homes) : ∃ pairs, ∀ a place,
    (plan e homes)[a]? = some place → homes[a]? ≠ some place →
    place.2 = [0] ∧ compatible (blocked e.proc pairs) pairs a place.1 ∧
      fresh e (reserved homes) a ∧ fresh e (reserved homes) place.1 ∧
      e.proc.code.any implicitAccess = false ∧ e.proc.occupancy.size = e.proc.code.size ∧
      ∃ n y z, .step (.object (.closePrefix a place.1 n)) y z ∈ e.proc.code.toList := by
  simp only [plan]
  split
  · exact ⟨{},fun _ _ found absent => (absent found).elim⟩
  rename_i checked
  split
  · exact ⟨{},fun _ _ found absent => (absent found).elim⟩
  simp only [Bool.or_eq_true, not_or,bne_iff_ne] at checked
  let choices := (e.proc.code.filterMap (candidate? e (reserved homes))).toList
  let pairs := choices.foldl (fun (map : Pairs) (a,c) => (map.insert a c).insert c a) {}
  refine ⟨pairs,fun a place hit absent => ?_⟩
  obtain ⟨field,unique,member⟩ := installed hit absent
  rw [Array.toList_filterMap] at member
  obtain ⟨ins,inProc,hit⟩ := List.mem_filterMap.mp member
  unfold candidate? at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  cases Option.some.inj hit
  simp only [Bool.and_eq_true] at *
  rename_i accepted
  exact ⟨field,unique,accepted.1,accepted.2,by simpa using checked.2,by simpa using checked.1.1.2,_,_,_,inProc⟩

open Check.Flow.AccessFacts in
theorem exclusive (move_ : op = .object (.openPrefix dst src n) ∨ op = .object (.closePrefix dst src n))
    (allowed : Check.transfer ctx pc (SlotState.hasLoan s) s op = .ok out)
    (linear : ¬ (ctx.slot dst).canForget) :
    Present s src true ∧ Present s dst false ∧ Free s src ∧ Free s dst := by
  have simpleOp : simple op := by rcases move_ with rfl | rfl <;> rfl
  have h := primitive (s := s) (c := ctx) (pc := pc) simpleOp
  unfold Result.Ensures at h
  have facts := h out allowed
  rcases move_ with rfl|rfl <;>
    change (True ∧ Free s dst ∧ Fresh ctx s dst) ∧ Present s src true ∧ Free s src at facts <;>
    exact ⟨facts.2.1,facts.1.2.2.resolve_left linear,facts.2.2,facts.1.2.1⟩

theorem absent {q : CheckedProc} {pc i : Nat} (states : Check.Flow.Agrees false mask live)
    (physical : Reference.FrameOccupancy.Realizes live slots)
    (occupancy : q.occupancy[pc]? = some mask)
    (definite : live[i]!.present.isSome) (empty : ¬ q.occupiedAt pc i) :
    slots[i]?.join = none := by
  rw [CheckedProc.occupiedAt,occupancy] at empty
  change ¬ mask.contains i at empty
  rw [states] at empty
  apply physical.absent
  cases h : live[i]! <;> simp [h,Check.Flow.bit,SlotState.present,inline] at *

theorem touches_operands (op : Op) : touched op = (Typing.operands op).1.map Prod.snd := by
  apply Operation.foldOperands_rel op (fun (is : List Nat) (xs : List (IR.Role × Nat) × List Nat) =>
    is = xs.1.map Prod.snd)
  · rfl
  · intro r i prev xs same
    simpa using same
  · intro w prev xs same
    cases w <;> exact same

theorem types (e : Emitter) {g : Typing.Env}
    (valid : ∀ a c n y z, .step (.object (.closePrefix a c n)) y z ∈ e.proc.code.toList →
      Typing.Object g (.closePrefix a c n))
    (hit : (plan e homes)[a]? = some place) (novel : homes[a]? ≠ some place) :
    ∃ n ty, g.ty place.1 = .arrayPrefix n ty ∧ g.ty a = .array n ty := by
  obtain ⟨_,selected⟩ := planned e homes
  obtain ⟨_,_,_,_,_,_,n,y,z,site⟩ := selected _ _ hit novel
  obtain ⟨ty,_,same⟩ := valid a _ n y z site
  exact ⟨n,ty,same⟩

theorem placed {e : Emitter} (a c : Nat) (labels : e.labels c = .indexed)
    (returned : e.fieldHomes[a]? = some (c,[0])) (cursor : e.fieldHomes[c]? = none)
    (localArray : e.sharedInput? a = none) (localCursor : e.sharedInput? c = none) :
    e.place a = e.place c ++ ".f0" := by
  simp [Emitter.place,labels,returned,cursor,localArray,localCursor,C.Objects.Labels.descend,
    C.Objects.Labels.isIndexed,String.append_assoc,show ".f" ++ toString (0 : Nat) = ".f0" by decide]

open Reference Transfers

/-- A call mentioning either place cannot occupy the other on either
    return, regardless of the callee's writes before returning. -/
theorem stays_vacant {plan : List Argument} {pc i : Nat}
    (ok : compatible (blocked q pairs) pairs a c)
    (site : q.code[pc]? = some (.step (.call name ts xs ws) y z))
    (states : Check.Flow.Agrees false mask live) (physical : FrameOccupancy.Realizes live slots)
    (occupancy : q.occupancy[pc]? = some mask) (definite : live[i]!.present.isSome)
    (call : Transfers.Layout xs ws plan) (paired : (i = a ∧ c ∈ xs) ∨ (i = c ∧ a ∈ xs)) :
    slots[i]?.join = none ∧ (Transfers.leave slots reply plan)[i]?.join = none := by
  have separate := pair_separated ok site
  simp only [handoff,Bool.false_eq_true,false_or,touches_operands,Typing.Traversal.calling,
    List.map_map,Function.comp_def,List.map_id',List.mem_reverse] at separate
  have other : ¬(q.occupiedAt pc i ∨ i ∈ xs) := by
    rcases paired with ⟨rfl,seen⟩|⟨rfl,seen⟩
    · exact separate.2 seen
    · exact separate.1 seen
  have first := absent states physical occupancy definite (fun h => other (.inl h))
  refine ⟨first,?_⟩
  have no : plan.zipIdx.find? (fun (t,_) => t.slot == i && t.writes) = none := by
    apply List.find?_eq_none.mpr
    rintro ⟨t,j⟩ inPlan writes
    have mem := (call.place j t (List.mem_zipIdx_iff_getElem?.mp inPlan)).1
    simp only [Bool.and_eq_true,beq_iff_eq] at writes
    exact other (.inr (writes.1 ▸ List.mem_of_getElem? mem))
  by_cases inside : i < slots.size
  · simpa [Transfers.leave,inside,no] using first
  · rw [getElem?_neg _ _ (by simpa [Transfers.leave] using inside)]; rfl

theorem layout (ok : Layout.make g roots = .ok l) (stored : .arrayPrefix n ty ∈ l.types) :
    .array n ty ∈ l.types ∧ l.types.idxOf (.array n ty) < l.types.idxOf (.arrayPrefix n ty) := by
  have inv := Layout.make_exact ok
  have shape : declarationDependencies g (.arrayPrefix n ty) = .ok [.array n ty] := by
    rfl
  exact ⟨inv.inventory.closed.contains stored ⟨_,rfl,.head _⟩, inv.earlier _ stored _ ⟨_,shape,.head _⟩⟩

private theorem unchanged (ok : Live e addr cells s) (same : addr (e.place src) = addr (e.place dst))
    (reads : s[src]? = some (some value)) :
    Live e addr cells ((s.set! src none).set! dst (some value)) := by
  intro i v read
  by_cases eq : i = dst
  · subst i
    by_cases h : dst < s.size <;> simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,h] at read
    simpa [same,read] using ok _ _ reads
  · rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne (Ne.symm eq)] at read
    exact ok.hide src i v read

theorem openShared (ok : Live e addr cells s) (same : addr (e.place a) = addr (e.place c))
    (reads : s[a]? = some (some value)) :
    ∃ r : Effect, runOp policy s m (.object (.openPrefix c a n)) = .ok r ∧
      r.ok = true ∧ r.mem = m ∧ Live e addr cells r.slots := by
  simp only [runOp,objectOp,liveAt,reads,Option.join,Option.bind,id_eq,bind,Except.bind,pure,Except.pure]
  exact ⟨_,rfl,rfl,rfl,unchanged ok same reads⟩

theorem closeShared (ok : Live e addr cells s) (same : addr (e.place c) = addr (e.place a))
    (reads : s[c]? = some (some (.record items))) :
    ∃ r : Effect, runOp policy s m (.object (.closePrefix a c n)) = .ok r ∧
      r.ok = (items.length == n) ∧ r.mem = m ∧ Live e addr cells r.slots := by
  simp only [runOp,objectOp,liveAt,reads,Option.join,Option.bind,id_eq,bind,Except.bind,pure,Except.pure]
  by_cases h : items.length = n
  · simp only [h,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,beq_self_eq_true]
    exact ⟨⟨true,_,m⟩,rfl,rfl,rfl,unchanged ok same reads⟩
  · simp [h,ok]

theorem openCode (same : e.place a = e.place c ++ ".f0") :
    Object.render e pc (.openPrefix c a n) yes no =
      .ok (("" : String) ++ s!"{e.place c}.len = {n}; " ++ C.go yes) := by
  simp [Object.render,same,pure,Except.pure]

theorem closeCode (same : e.place a = e.place c ++ ".f0") :
    Object.render e pc (.closePrefix a c n) yes no =
      .ok ("if (" ++ s!"{e.place c}.len != {n}" ++ ") " ++ C.go no ++ " " ++ ("" : String) ++ C.go yes) := by
  simp [Object.render,same,pure,Except.pure]

end Vive.Core.Native.PrefixHome
