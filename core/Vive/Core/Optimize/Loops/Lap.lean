-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.FixedGroups
import Vive.Core.Optimize.Loops.Info

namespace Vive.Core.Loops

@[inline] private def next? (p : CheckedProc) (pc : Nat) := match p.code[pc]? with
  | some (.jump target) | some (.step _ target _) => some target
  | _ => none

/-- Follow success edges up to the first arrival at the latch.
    Refusals that leave this route keep their original targets. -/
inductive Route (p : CheckedProc) (stop : Nat) : Nat → List Nat → Prop where
  | done : Route p stop stop []
  | next : pc ≠ stop → next? p pc = some target → Route p stop target tail → Route p stop pc (pc::tail)

def Route.read (p : CheckedProc) (stop start fuel : Nat) : Option {pcs // Route p stop start pcs} :=
  walk start [] fuel id
where
  walk (pc : Nat) (rev : List Nat) (fuel : Nat)
      (close : ∀ {tail}, Route p stop pc tail → Route p stop start (rev.reverse ++ tail)) :
      Option {pcs // Route p stop start pcs} :=
    if last : pc = stop then
      some ⟨rev.reverse,by subst pc; simpa using close .done⟩
    else match fuel with
    | 0 => none
    | n+1 =>
      match edge : next? p pc with
      | none => none
      | some target =>
        walk target (pc::rev) n fun path => by simpa using close (.next last edge path)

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

/-- Preservation only needs the outcomes that follow this spine.
    The success footprint bounds refusal when both edges continue. -/
def keeps (p : CheckedProc) (slot stop : Nat) : List Nat → Bool
  | [] => true
  | pc :: pcs =>
    let next := pcs.head?.getD stop
    let held := match p.code[pc]? with
      | some (.step op yes no) =>
        if yes == next then Range.preservesSlot slot op
        else no != next || FixedGroups.untouched p pc slot false
      | _ => true
    held && keeps p slot stop pcs

def keepsArg (p : CheckedProc) (stop : Nat) (pcs : List Nat) : Arg → Bool
  | .lit _ => true
  | .reg slot => keeps p slot stop pcs

/-- The extra facts required to predict subsequent trips or fit a whole byte range. -/
structure UnitTrip (s : Spine p) : Prop where
  stable : keepsArg p s.head s.body s.limit = true
  advances : Advances p s.index s.head s.body 1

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
      simp only [List.take_succ_cons,keeps,next,Bool.and_eq_true]
      exact ⟨one,ih inside tail⟩

/-- One traversal records the phase before each instruction. A cursor used by
    many fields shares both its full-lap proof and its phase array. -/
private inductive Phases (p : CheckedProc) (slot stop : Nat) :
    UInt64 → List Nat → List UInt64 → UInt64 → Prop where
  | done : Phases p slot stop start [] [] start
  | step (e : Advance p slot pc (pcs.head?.getD stop)) :
      Phases p slot stop (start + e.delta) pcs offsets finish →
      Phases p slot stop start (pc::pcs) (start::offsets) finish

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

def Cursor.read? (p : CheckedProc) (slot stop : Nat) (pcs : List Nat) : Option (Cursor p slot stop pcs) :=
  walk 0 pcs #[] fun path => path
where
  walk (start : UInt64) (rest : List Nat) (phases : Array UInt64)
      (close : ∀ {tail finish}, Phases p slot stop start rest tail finish →
        Phases p slot stop 0 pcs (phases.toList ++ tail) finish) : Option (Cursor p slot stop pcs) :=
    match rest with
    | [] =>
      have path : Phases p slot stop 0 pcs phases.toList start := by simpa using close .done
      some {
        stride := start, phases := phases
        full := by
          obtain ⟨delta,changes,last⟩ := path.whole
          simpa [← last] using changes
        atSite := by
          intro i pc located
          obtain ⟨phase,delta,atI,changes,sum⟩ := path.before located
          simp only [Array.getElem?_toList] at atI
          simpa [atI,← sum] using changes }
    | pc::tail => do
      let edge ← Advance.read? p slot pc (tail.head?.getD stop)
      walk (start + edge.delta) tail (phases.push start) fun path => by
        simpa using close (.step edge path)

end Vive.Core.Loops
