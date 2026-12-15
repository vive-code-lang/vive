-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Calls
import Vive.Analysis.Indexed.Tables
import Vive.Analysis.Indexed.Monadic
import Vive.Identifier.Distinct

/-! Resolve the caller variable and the callee parameter mode before
    entering a nested C worker. An addressed actual supplies its
    object, including vacancy. Other actuals read the value or
    construct a temporary with the indicated parent and bounds. -/
namespace Vive.C.Views.Call
open Scalar (Place)

structure Route where
  slot : Nat
  writes : Bool
  window : Option Window := none
  deriving DecidableEq, Repr

def Route.pointer (r : Route) := if r.writes then some r.slot else none

def Operand.route (vars : Vars) (formal : Variable) : Operand → Option Route
  | .actual arg => do
    guard (arg.pointer == formal.mode.pointer)
    return ⟨← typed? vars arg.place formal.mode.kind,formal.mode.pointer,none⟩
  | .copy ty p => do
    guard (formal.mode == ⟨.word,true⟩ && ty == (if formal.word32 then .u32 else .u64))
    return ⟨← number? vars p,false,none⟩
  | .borrow ptr p => do
    guard (formal.mode == ⟨.bytes false,ptr⟩)
    return ⟨← view? vars p,false,none⟩
  | .child ptr edit w => do
    guard (formal.mode == ⟨.bytes edit,ptr⟩)
    return ⟨← view? vars w.parent edit,false,some w⟩

/-- The address is that of a new object with the formal's word
    carrier. Its initial contents come from the named source and it
    has no writeback into that source on return. -/
theorem temporary {v : Variable} (h : (Operand.copy ty p).route vars v = some r) :
    v.mode = ⟨.word,true⟩ ∧ ty = (if v.word32 then .u32 else .u64) ∧
      number? vars p = some r.slot ∧ r.writes = false ∧ r.window = none := by
  obtain ⟨_,ok,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨i,src,eq⟩ := Option.bind_eq_some.mp h
  cases Option.some.inj eq
  have check {b : Bool} {x : Unit} (accept : guard b = some x) : b := by
    cases b <;> simp [guard] at *
  obtain ⟨mode,kind⟩ := Bool.and_eq_true_iff.mp (check ok)
  exact ⟨eq_of_beq mode,eq_of_beq kind,src,rfl,rfl⟩

abbrev matchesWidths (vars params : Vars) (rs : List Route) :=
  ∀ row ∈ rs.zipIdx, (word32 params row.2 → word32 vars row.1.slot) ∧
    (row.1.writes → word32 vars row.1.slot = word32 params row.2)

/-- Address and kind tests use the same first declaration as the single-operand reader. -/
private def routeReader (vars : Vars) : {read // read = Operand.route vars} := by
  let positions := Analysis.Indexed.firstPositions vars Variable.place
  have hit (p : Place) : p.index? vars Variable.name (·.mode.pointer) = positions[p]? := by
    rw [Place.index?_eq,List.idxOf?,List.findIdx?_map,Analysis.Indexed.firstPositions_eq]
    rfl
  let slots := Analysis.Indexed.ordinals vars
  unfold Operand.route number? typed? view? index? namedAt
  simp only [hit,slots.property]
  exact ⟨_,rfl⟩

private instance (vars params : Vars) (bindings : List Route) : Decidable (matchesWidths vars params bindings) := by
  let source := Analysis.Indexed.ordinals vars
  let target := Analysis.Indexed.ordinals params
  unfold matchesWidths word32
  simp only [source.property,target.property]
  infer_instance

def Site.routes (s : Site) (vars params : Vars) : Option (List Route) := do
  guard (s.args.length = params.length)
  let reader := routeReader vars
  let bindings ← Analysis.Indexed.mapPairsM s.args params fun _ arg p => reader.val p arg
  letI := decideDistinct (bindings.filterMap Route.pointer)
  guard ((bindings.filterMap Route.pointer).Nodup ∧ matchesWidths vars params bindings)
  return bindings

theorem Operand.addressable {a : Operand} (h : a.route vars mode = some r) : namedAt vars r.slot := by
  cases a
  all_goals
    obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨i,slot,eq⟩ := Option.bind_eq_some.mp h
    cases Option.some.inj eq
    first | exact named_number slot | exact named_index (Option.filter_eq_some.mp slot).1

private theorem assigned {pairs : List (Operand × Variable)} (h : pairs.mapM (fun (a,p) => a.route vars p) = some rs)
    (mem : r ∈ rs) : ∃ pair ∈ pairs, pair.1.route vars pair.2 = some r := by
  induction pairs generalizing rs with
  | nil => cases h; contradiction
  | cons a as ih =>
    rw [List.mapM_cons] at h
    obtain ⟨q,pos,rest⟩ := Option.bind_eq_some.mp h
    obtain ⟨tail,more,eq⟩ := Option.bind_eq_some.mp rest
    cases Option.some.inj eq
    rcases List.mem_cons.mp mem with rfl | t
    · exact ⟨a,.head _,pos⟩
    · obtain ⟨pair,member,read⟩ := ih more t
      exact ⟨pair,.tail _ member,read⟩

theorem Site.routed {s : Site} (h : s.routes vars params = some rs) (mem : r ∈ rs) :
    ∃ pair ∈ s.args.zip params, pair.1.route vars pair.2 = some r := by
  simp only [Site.routes,(routeReader vars).property,Analysis.Indexed.mapPairsM_unindexed] at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨rows,found,finish⟩ := Option.bind_eq_some.mp h
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp finish
  cases Option.some.inj eq
  exact assigned found mem

theorem addressable {s : Site} (h : s.routes vars params = some rs) (mem : r ∈ rs) : namedAt vars r.slot := by
  obtain ⟨_,_,valid⟩ := Site.routed h mem
  exact Operand.addressable valid

def Site.rejected (s : Site) (get : Scalar.Lookup) :=
  s.preflight.elim (some false) fun (cond,_) => test get cond

/-- Supply the current contents of an addressed local word to a child
    borrowing it. The call plan pins that object up to its return. -/
def actual (s : Slots) (i : Nat) :=
  match s[i]? with
  | some (some (.loan (some k) _)) => (readWord s k).map (fun x => some (Value.loan (some k) x))
  | value => value

def Route.pass (vars : Vars) (s : Slots) (m : Heap) (r : Route) : Option (Option Value) :=
  match r.window with
  | none => if r.writes then actual s r.slot else (actual s r.slot).join.map some
  | some w => do
    let d ← readView s r.slot
    let offset ← value (lookup vars s) w.start
    let count ← value (lookup vars s) w.count
    return some (.view (← d.child? m (offset * w.stride.toUInt64) count))

def gather (vars : Vars) (s : Slots) (m : Heap) (bindings : List Route) : Option Slots :=
  (bindings.mapM (Route.pass vars s m)).map List.toArray

def restore (caller child : Slots) (bindings : List Route) : Slots :=
  Array.ofFn fun i : Fin caller.size =>
    match bindings.zipIdx.find? (fun (r,_) => r.slot == i.val && r.writes) with
    | some (_,j) => child[j]!
    | none => caller[i]

end Vive.C.Views.Call
