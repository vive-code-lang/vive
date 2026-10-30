import Vive.Values.IR.Program
import Vive.Optimize.Flow

namespace Vive.Values.Range

/-- One candidate relation between a cursor, its exclusive limit and a storage
    length in elements. Slots can have different roles in other rules. -/
structure Rule where
  storage : Nat
  index : Nat
  limit : Nat
  deriving DecidableEq, Inhabited

structure State where
  length : Nat
  index : Nat
  limit : Nat

structure Facts where
  cap : Bool := false
  inside : Bool := false
  deriving DecidableEq, Inhabited

def Valid (f : Facts) (s : State) :=
  (f.cap = true → s.limit ≤ s.length) ∧ (f.inside = true → s.index < s.length)

def join (l r : Facts) : Facts := ⟨l.cap && r.cap, l.inside && r.inside⟩

theorem join_right (valid : Valid r s) : Valid (join l r) s :=
  ⟨fun h => valid.1 (Bool.and_eq_true_iff.mp h).2,fun h => valid.2 (Bool.and_eq_true_iff.mp h).2⟩

/-- A transition records which observations survive, whether an unsigned
    comparison succeeded, and whether the limit was read from this storage. -/
structure Effect where
  sameLength : Bool := false
  sameIndex : Bool := false
  sameLimit : Bool := false
  compared : Bool := false
  measured : Bool := false

def Effect.permits (e : Effect) (s t : State) :=
  (e.sameLength = true → t.length = s.length) ∧
  (e.sameIndex = true → t.index = s.index) ∧
  (e.sameLimit = true → t.limit = s.limit) ∧
  (e.compared = true → t.index < t.limit) ∧
  (e.measured = true → t.limit ≤ t.length)

def Effect.apply (e : Effect) (f : Facts) : Facts :=
  let cap := e.measured || f.cap && e.sameLength && e.sameLimit
  ⟨cap, (f.inside && e.sameLength && e.sameIndex) || (cap && e.compared)⟩

theorem Effect.apply_sound {e : Effect} (valid : Valid f s) (permitted : e.permits s t) : Valid (e.apply f) t := by
  obtain ⟨len,idx,lim,compared,measured⟩ := permitted
  have cap : (e.apply f).cap = true → t.limit ≤ t.length := by
    intro hit
    rcases Bool.or_eq_true_iff.mp hit with read | same
    · exact measured read
    · obtain ⟨pair,sameLim⟩ := Bool.and_eq_true_iff.mp same
      obtain ⟨had,sameLen⟩ := Bool.and_eq_true_iff.mp pair
      rw [lim sameLim,len sameLen]
      exact valid.1 had
  refine ⟨cap,?_⟩
  intro hit
  rcases Bool.or_eq_true_iff.mp hit with same | test
  · obtain ⟨pair,sameIdx⟩ := Bool.and_eq_true_iff.mp same
    obtain ⟨had,sameLen⟩ := Bool.and_eq_true_iff.mp pair
    rw [idx sameIdx,len sameLen]
    exact valid.2 had
  · obtain ⟨hasCap,taken⟩ := Bool.and_eq_true_iff.mp test
    exact Nat.lt_of_lt_of_le (compared taken) (cap hasCap)

def Rule.writes (r : Rule) (destinations : List Nat) : Effect :=
  ⟨!destinations.contains r.storage,!destinations.contains r.index,!destinations.contains r.limit,false,false⟩

def Rule.comparison (r : Rule) : Cmp → Arg → Arg → Bool → Bool
  | .lt,.reg i,.reg n,true | .le,.reg n,.reg i,false => i == r.index && n == r.limit
  | _,_,_,_ => false

/-- Slots that can change on this edge. An unknown operation clears every
    observation. A call can replace each of its arguments on either return. -/
def writtenSlots (ok : Bool) : Op → Option (List Nat)
  | .equalWordSlices d .. | .set d _ | .countZeros _ d _ | .bin _ d .. | .select _ d .. | .len d _ | .sfind d .. | .smask d .. | .drop d => some [d]
  | .scalar d _ | .load d .. | .store d .. | .copyWithin d .. | .extendWithin d .. | .reverseRange d .. | .copyFromSlice d .. | .appendSlice d .. | .smoveWithin d .. | .srotate d .. | .lookup d _ | .byteLoad d .. => some (if ok then [d] else [])
  | .move src dst => some [src,dst]
  | .pack dst fields | .unpack dst fields => some (dst :: fields)
  | .divmod q r .. => some (if ok then [q,r] else [])
  | .cmp .. | .byteStore .. => some []
  | .call _ _ args _ => some args
  | _ => none

/-- A known success footprint excludes a slot on both ordinary returns. -/
abbrev preservesSlot (i : Nat) (op : Op) :=
  (writtenSlots true op).any fun changed => !changed.contains i

@[simp] theorem preservesSlot_call (i name types args windows) :
    preservesSlot i (.call name types args windows) = !args.contains i := rfl

theorem preservesSlot_on_edge {op : Op} {i : Nat} (kept : preservesSlot i op = true) (ok : Bool) :
    ∃ changed, writtenSlots ok op = some changed ∧ i ∉ changed := by
  cases op <;> cases ok <;> simp_all [preservesSlot,writtenSlots,List.contains_iff_mem]

def Rule.effect (r : Rule) (ok : Bool) (op : Op) : Effect :=
  let base := ((writtenSlots ok op).map r.writes).getD {}
  match op with
  | .store .. => { base with sameLength := true }
  | .cmp fn a b => { base with compared := r.comparison fn a b ok }
  | .len d s => { base with measured := d == r.limit && s == r.storage && d != s }
  | _ => base

def Rule.edges (r : Rule) : Instr → List (Nat × Effect)
  | .jump dst => [(dst,r.writes [])]
  | .step op yes no => [(yes,r.effect true op), (no,r.effect false op)]
  | _ => []

def Rule.graph (r : Rule) (proc : CheckedProc) := proc.code.map r.edges

def Step (g : Array (List (Nat × Effect))) (pc : Nat) (s : State) (dst : Nat) (t : State) :=
  ∃ e, (dst,e) ∈ g[pc]?.getD [] ∧ e.permits s t

def advance (g : Array (List (Nat × Effect))) (pc : Nat) (f : Facts) :=
  (g[pc]?.getD []).map fun (dst,e) => (dst,e.apply f)

def Rule.solve (r : Rule) (proc : CheckedProc) (gate : Bool) :=
  Optimize.forward proc.code.size ⟨gate,false⟩ join (advance (r.graph proc))

structure Certificate (proc : CheckedProc) (gated : Bool) where
  rule : Rule
  table : Array (Option Facts)
  closed : rule.solve proc gated = some table

def Certificate.admits (c : Certificate proc gated) (pc owner : Nat) (idx : Arg) :=
  owner == c.rule.storage && (match idx with | .reg i => i == c.rule.index | _ => false) &&
    (c.table[pc]?).join.any (·.inside)

theorem Certificate.in_bounds {c : Certificate proc gated} (entry : gated = true → start.limit ≤ start.length)
    (trace : Optimize.Visit (Step (c.rule.graph proc)) start pc s)
    (admitted : c.admits pc owner idx = true) : s.index < s.length := by
  have initial : Valid ⟨gated,false⟩ start := ⟨entry,by simp⟩
  obtain ⟨f,found,valid⟩ := Optimize.facts_on_visit c.closed initial
    (fun h ok => beq_iff_eq.mp h ▸ join_right ok) (fun ok step => by
      obtain ⟨e,member,permitted⟩ := step
      exact ⟨_,List.mem_map.mpr ⟨(_,e),member,rfl⟩,e.apply_sound ok permitted⟩) trace
  change (c.table[pc]?).join = some f at found
  have hit := (Bool.and_eq_true_iff.mp admitted).2
  simp only [found,Option.any_some] at hit
  exact valid.2 hit

end Vive.Values.Range
