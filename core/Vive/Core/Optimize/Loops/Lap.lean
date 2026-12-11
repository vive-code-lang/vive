-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.FixedGroups
import Vive.Core.Optimize.Loops.Info

namespace Vive.Core.Loops

/-- Original instructions, in execution order along their success edges.
    A copied instruction still takes its original refusal when that edge
    differs from the success continuation. -/
inductive Route (p : CheckedProc) (stop : Nat) : Nat → List Nat → Prop where
  | done : Route p stop stop []
  | jump : p.code[pc]? = some (.jump next) → Route p stop next tail → Route p stop pc (pc::tail)
  | step : p.code[pc]? = some (.step op next no) → Route p stop next tail → Route p stop pc (pc::tail)

def Route.read (p : CheckedProc) (stop : Nat) :
    (pc fuel : Nat) → Option { pcs : List Nat // Route p stop pc pcs }
  | pc, fuel => do
    if atStop : pc = stop then return ⟨[],atStop ▸ .done⟩
    let fuel + 1 := fuel | none
    match source : p.code[pc]? with
    | some (.jump next) =>
      let tail ← read p stop next fuel
      return ⟨pc::tail.val,.jump source tail.property⟩
    | some (.step _ next _) =>
      let tail ← read p stop next fuel
      return ⟨pc::tail.val,.step source tail.property⟩
    | _ => none

/-- One successful lap of a pre-tested loop. Side exits keep their original PCs. -/
structure Spine (p : CheckedProc) where
  head : Nat
  first : Nat
  finish : Nat
  latch : Nat
  index : Nat
  limit : Arg
  pcs : List Nat
  header : p.code[head]? = some (.step (.cmp .lt (.reg index) limit) first finish)
  back : p.code[latch]? = some (.jump head)
  route : Route p latch first pcs

def Spine.body (s : Spine p) := s.pcs ++ [s.latch]

def Spine.read? (p : CheckedProc) (r : Region) : Option (Spine p) := do
  match header : p.code[r.header]? with
  | some (.step (.cmp .lt (.reg index) limit) first finish) =>
    let [latch] := r.latches.toList | none
    match back : p.code[latch]? with
    | some (.jump dest) =>
      if closes : dest = r.header then
        let path ← Route.read p latch first r.size
        return ⟨r.header,first,finish,latch,index,limit,path.val,header,closes ▸ back,path.property⟩
      none
    | _ => none
  | _ => none

/-- Every outcome that continues in this copy has the same modular
    increment. A refusal that coalesces with success counts too. -/
structure Advance (p : CheckedProc) (index pc next : Nat) where
  delta : UInt64
  atEdge : ∀ {ok}, (next,ok) ∈ FixedGroups.targets p pc →
    FixedGroups.Describes p pc index ok next delta

/-- A word update is independent of the selected outcome. When the slot
    is untouched, the success write set bounds both outcomes. -/
private theorem continuingChange {yes no next : Nat} {ok : Bool}
    (change : FixedGroups.Change slot op (decide (yes = next)) delta)
    (target : (if ok then yes else no) = next) : FixedGroups.Change slot op ok delta := by
  by_cases h : yes = next
  · simp [h] at change
    cases change with
    | update matched => exact .update matched
    | unchanged known apart =>
      have kept : Range.preservesSlot slot op := by simp [Range.preservesSlot,known,apart]
      obtain ⟨_,writes,away⟩ := Range.preservesSlot_on_edge kept ok
      exact .unchanged writes away
  · have refused : ok = false := by cases ok <;> simp_all
    simpa [h,refused] using change

def Advance.read? (p : CheckedProc) (index pc next : Nat) : Option (Advance p index pc next) := do
  match source : p.code[pc]? with
  | some (.jump dst) =>
    if h : dst = next then
      return ⟨0,fun _ => h ▸ .jump source⟩
    none
  | some (.step op yes no) =>
    let success := decide (yes = next)
    guard (success || no == next)
    let delta ← FixedGroups.change? p pc index op yes no source success
    return ⟨delta.val, by
      intro ok member
      have target : (if ok then yes else no) = next := by
        cases ok <;> simpa [FixedGroups.targets,source,eq_comm] using member
      exact target ▸ .step source (continuingChange delta.property target)⟩
  | _ => none

inductive Advances (p : CheckedProc) (index stop : Nat) : List Nat → UInt64 → Prop where
  | done : Advances p index stop [] 0
  | step (edge : Advance p index pc (pcs.head?.getD stop)) :
      Advances p index stop pcs delta → Advances p index stop (pc::pcs) (edge.delta + delta)

def Advances.read? (p : CheckedProc) (index stop : Nat) :
    (pcs : List Nat) → Option { delta : UInt64 // Advances p index stop pcs delta }
  | [] => some ⟨0,.done⟩
  | pc::pcs => do
    let edge ← Advance.read? p index pc (pcs.head?.getD stop)
    let tail ← read? p index stop pcs
    return ⟨edge.delta + tail.val,.step edge tail.property⟩

private def keptAt (p : CheckedProc) (slot pc next : Nat) :=
  match p.code[pc]? with
  | some (.step op yes no) =>
    if yes == next then Range.preservesSlot slot op
    else no != next || FixedGroups.untouched p pc slot false
  | _ => true

/-- Preservation only needs the outcomes that follow this original spine. -/
def keeps (p : CheckedProc) (slot stop : Nat) : List Nat → Bool
  | [] => true
  | pc :: pcs => keptAt p slot pc (pcs.head?.getD stop) && keeps p slot stop pcs

/-- The success write set covers refusal too when both edges continue. -/
theorem keeps_cons (p : CheckedProc) (slot stop pc : Nat) (pcs : List Nat) :
    keeps p slot stop (pc::pcs) =
      ((FixedGroups.targets p pc).all (fun (dst,ok) =>
        dst != pcs.head?.getD stop || FixedGroups.untouched p pc slot ok) && keeps p slot stop pcs) := by
  rw [keeps]
  congr 1
  match source : p.code[pc]? with
  | none | some (.jump _) | some (.ret _) | some .fault =>
    simp [keptAt,FixedGroups.targets,FixedGroups.untouched,source]
  | some (.step op yes no) =>
    by_cases hit : yes = pcs.head?.getD stop
    · have success : FixedGroups.untouched p pc slot true = Range.preservesSlot slot op := by
        simp [FixedGroups.untouched,source,Range.preservesSlot]
      cases h : Range.preservesSlot slot op
      · simp [keptAt,FixedGroups.targets,source,hit,success,h]
      · obtain ⟨_,writes,apart⟩ := Range.preservesSlot_on_edge h false
        have refusal : FixedGroups.untouched p pc slot false := by simp [FixedGroups.untouched,source,writes,apart]
        simp [keptAt,FixedGroups.targets,source,hit,success,h,refusal]
    · simp [keptAt,FixedGroups.targets,source,hit]

def keepsArg (p : CheckedProc) (stop : Nat) (pcs : List Nat) : Arg → Bool
  | .lit _ => true
  | .reg slot => keeps p slot stop pcs

/-- The extra facts required to predict subsequent trips or fit a whole byte range. -/
structure UnitTrip (s : Spine p) : Prop where
  stable : keepsArg p s.head s.body s.limit = true
  advances : Advances p s.index s.head s.body 1

def Spine.unitTrip? (s : Spine p) : Option (PLift (UnitTrip s)) := do
  let body := s.body
  if stable : keepsArg p s.head body s.limit = true then
    let changes ← Advances.read? p s.index s.head body
    if unit : changes.val = 1 then return ⟨⟨stable,unit ▸ changes.property⟩⟩
  none

private theorem head_take {pcs : List Nat} {i pc stop : Nat} (located : pcs[i]? = some pc) :
    (pcs.take i).head?.getD pc = pcs.head?.getD stop := by
  cases pcs with
  | nil => simp at located
  | cons first rest => cases i <;> simp_all

theorem keeps_take (located : pcs[i]? = some pc) (stable : keeps p slot stop pcs = true) :
    keeps p slot pc (pcs.take i) = true := by
  induction pcs generalizing i with
  | nil => simp at located
  | cons atPC rest ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have inside : rest[i]? = some pc := by simpa using located
      obtain ⟨one,tail⟩ := Bool.and_eq_true_iff.mp stable
      have next := head_take (stop := stop) inside
      simpa [List.take_succ_cons,keeps,next,one] using ih inside tail

/-- One traversal records the phase before each instruction. A cursor used by
    many fields shares both its full-lap proof and its phase array. -/
private inductive Phases (p : CheckedProc) (slot stop : Nat) :
    UInt64 → List Nat → List UInt64 → UInt64 → Prop where
  | done : Phases p slot stop start [] [] start
  | step (e : Advance p slot pc (pcs.head?.getD stop)) :
      Phases p slot stop (start + e.delta) pcs offsets finish →
      Phases p slot stop start (pc::pcs) (start::offsets) finish

private def Phases.read? (p : CheckedProc) (slot stop : Nat) :
    (start : UInt64) → (pcs : List Nat) →
      Option { row : List UInt64 × UInt64 // Phases p slot stop start pcs row.1 row.2 }
  | start, [] => some ⟨([],start),.done⟩
  | start, pc :: pcs => do
    let edge ← Advance.read? p slot pc (pcs.head?.getD stop)
    let rest ← read? p slot stop (start + edge.delta) pcs
    return ⟨(start::rest.val.1,rest.val.2),.step edge rest.property⟩

private theorem Phases.whole (path : Phases p slot stop start pcs phases finish) :
    ∃ delta, Advances p slot stop pcs delta ∧ start + delta = finish := by
  induction path with
  | done => exact ⟨0,.done,by simp⟩
  | step edge tail ih =>
    obtain ⟨delta,changes,last⟩ := ih
    exact ⟨_,.step edge changes,by simpa [UInt64.add_assoc] using last⟩

private theorem Phases.before (path : Phases p slot stop start pcs phases finish) (located : pcs[i]? = some pc) :
    ∃ phase delta, phases[i]? = some phase ∧ Advances p slot pc (pcs.take i) delta ∧ start + delta = phase := by
  induction path generalizing i with
  | done => simp at located
  | @step current s rest tail _ edge _ ih =>
    cases i with
    | zero => exact ⟨_,0,rfl,.done,by simp⟩
    | succ i =>
      have inside : rest[i]? = some pc := by simpa using located
      obtain ⟨phase,delta,atI,changes,sum⟩ := ih inside
      let continued : Advance p slot current ((rest.take i).head?.getD pc) :=
        ⟨edge.delta,by rw [head_take (stop := stop) inside]; exact fun member => edge.atEdge member⟩
      exact ⟨phase,_,by simpa using atI,.step continued changes,by simpa [continued,UInt64.add_assoc] using sum⟩

structure Cursor (p : CheckedProc) (slot stop : Nat) (pcs : List Nat) where
  stride : UInt64
  phases : Array UInt64
  full : Advances p slot stop pcs stride
  atSite : ∀ (i pc : Nat), pcs[i]? = some pc →
    Advances p slot pc (pcs.take i) ((phases[i]?).getD 0)

def Cursor.read? (p : CheckedProc) (slot stop : Nat) (pcs : List Nat) : Option (Cursor p slot stop pcs) := do
  let row ← Phases.read? p slot stop 0 pcs
  return {
    stride := row.val.2, phases := row.val.1.toArray
    full := by
      obtain ⟨delta,changes,last⟩ := row.property.whole
      simpa [← last] using changes
    atSite := by
      intro i pc located
      obtain ⟨phase,delta,atI,changes,sum⟩ := row.property.before located
      simpa [atI,← sum] using changes }

end Vive.Core.Loops
