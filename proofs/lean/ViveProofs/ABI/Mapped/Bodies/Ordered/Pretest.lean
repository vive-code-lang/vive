-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Bodies.Ordered.Updates
import ViveProofs.ABI.Mapped.Bodies.Frames

/-! The preheader reads initialized source operands. Each successful
admission and each backedge prepare a frame whose comparison agrees
with the original loop. Only private cells may change. -/
namespace ViveProofs.ABI.Mapped.Bodies.Ordered
open Vive.Core Native.MappedC.Bodies Native.MappedC.Bodies.Ordered
open Vive.C.Mapped
open Body (Cells Vars Space Span Gate Region Iteration Updates Branch Block)

variable {ctx : Cursor} {s : Cells} {vs : Vars} {forms : Forms} {r : Region} {g : Gate} {row : Row}
variable {schema : Native.MappedC.Schema} {mem : Reference.Memory} {space : Space} {slots : Reference.Slots}

private theorem slice (at_ : sequence row i) : ∃ ty, (i,.host (.slice ty)) ∈ row := by
  obtain ⟨⟨k,ty⟩,member,ok⟩ := List.any_eq_true.mp at_
  obtain ⟨same,kind⟩ := Bool.and_eq_true_iff.mp ok
  have : k = i := beq_iff_eq.mp same
  subst k
  cases ty <;> try contradiction
  case host h =>
    cases h <;> try contradiction
    exact ⟨_,member⟩

def Agreed (row : Row) (pre post : Cells) := ∀ i ∈ row.map Prod.fst, post i = pre i

theorem Agreed.holds (h : Agreed row s post) (current : Holds schema space mem row s slots) :
    Holds schema space mem row post slots := by
  intro i t has
  rw [h i (List.mem_map.mpr ⟨_,has,rfl⟩)]
  exact current has

private theorem Agreed.base (h : Agreed row s post) (know : initialized g row) (saved : Base g ctx s) :
    Base g ctx post := by
  apply saved.update (h _ (List.mem_map.mpr ⟨_,know.2.1,rfl⟩))
  intro i used
  obtain ⟨_,slot⟩ := slice (know.2.2 i used)
  exact h _ (List.mem_map.mpr ⟨_,slot,rfl⟩)

private theorem capacity (current : Holds schema space mem row s slots) (have_ : ∀ i ∈ views, sequence row i) :
    Gate.fits hi scale s views = some false ∨ Gate.fits hi scale s views = some true ∧ Covered s hi scale views := by
  induction views with
  | nil => exact .inr ⟨rfl,by simp [Covered]⟩
  | cons i vs ih =>
    obtain ⟨_,kind⟩ := slice (have_ i (.head _))
    obtain ⟨v,_,found,_,rep⟩ := current.get kind
    have cell : ∃ desc, s i = some (.sequence desc) := by
      cases rep
      exact ⟨_,found⟩
    obtain ⟨desc,found⟩ := cell
    by_cases ok : hi ≤ desc.count / scale
    · rcases ih (fun k inside => have_ k (.tail _ inside)) with miss | ⟨yes,covered⟩
      · left; simp [Gate.fits,found,ok,miss]
      right
      refine ⟨by simp [Gate.fits,found,ok,yes],?_⟩
      intro k used
      rcases List.mem_cons.mp used with rfl | rest
      · exact ⟨_,found,ok⟩
      · exact covered _ rest
    · left; simp [Gate.fits,found,ok]

private theorem distance (lo hi : UInt64) : (Gate.distance lo hi).toNat = hi.toNat-lo.toNat := by
  have := lo.toNat_lt
  have := hi.toNat_lt
  unfold Gate.distance
  split <;> simp [UInt64.lt_iff_toNat_lt,UInt64.toNat_sub] at * <;> omega

private theorem probe (current : Holds schema space mem row s slots) (read : initialized g row) (scale : g.scale ≠ 0) :
    g.select s = some none ∨ ∃ ctx, g.select s = some (some ctx.laps) ∧
      s g.counter = some (.word ctx.i) ∧ ctx.lap = 0 ∧ Base g ctx s ∧ Balance ctx ∧ ¬ctx.laps < g.minimum := by
  obtain ⟨lo,left,_⟩ := current.word (arg := .reg g.counter) read.1
  obtain ⟨hi,right,_⟩ := current.word (arg := .reg g.limit) read.2.1
  let count := Gate.distance lo hi
  by_cases short : Gate.distance lo hi < g.minimum
  · left; simp [guard,Gate.select,ofCell left,ofCell right,short]
  rcases capacity (hi := hi) (scale := g.scale) current read.2.2 with miss | ⟨fit,covered⟩
  · left; simp [guard,Gate.select,ofCell left,ofCell right,short,scale,miss]
  right
  refine ⟨⟨lo,hi,0,count⟩,?_,left,rfl,⟨right,covered⟩,distance lo hi,short⟩
  simp [guard,Gate.select,ofCell left,ofCell right,short,scale,fit,count]

/-- A positive minimum makes the first post-test lap eligible to read
    every preflighted view, before executing the first comparison. -/
theorem firstLap (current : Holds schema space mem row s slots) (legal : Legal vs row r forms)
    (direct : r.iteration = none ∧ r.gate.minimum > 0) :
    r.gate.select s = some none ∨ ∃ n, r.gate.select s = some (some n) ∧ Sound (some ⟨r,forms⟩) s := by
  rcases probe current legal.2.2.2.1 legal.1 with miss | ⟨c,go,tick,zero,base,balance,long⟩
  · exact .inl miss
  obtain ⟨after_,ran,clocks,known⟩ := seed_known tick zero legal
  have eq : s = after_ := by simpa [direct.1,Body.seed] using ran
  subst after_
  have active : c.active := balance.same.mp (by
    have pos := direct.2
    rw [zero]
    simp only [UInt64.lt_iff_toNat_lt] at *
    omega)
  exact .inr ⟨_,go,.active ⟨base,clocks,balance,known⟩ active⟩

def Prepared (space : Space) (vs : Vars) (row : Row) (r : Region) (entry : Bool) (forms : Forms) (s : Cells) :=
  r.execute entry space s vs .specified = r.slow.run space s ∨
    ∃ after_ c, r.execute entry space s vs .specified = r.fast.run space after_ ∧
      Agreed row s after_ ∧ Ready r forms c after_

theorem prepare (current : Holds schema space mem row s slots) (sound : Sound mode s)
    (legal : Legal vs row r forms) (valid : Always vs mode r forms entry) :
    Prepared space vs row r entry forms s := by
  have plan := legal
  obtain ⟨scale,_,_,loaded,private_,_,_,cells⟩ := legal
  cases entry with
  | true =>
    rcases probe current loaded scale with cold | ⟨c,go,tick,zero,base,balance,_⟩
    · left; simp [Region.execute,cold]
    · right
      obtain ⟨after_,ran,clocks,known⟩ := seed_known tick zero plan
      have same : Agreed row s after_ := fun i inside => Body.seed_keeps (private_ i inside) ran
      exact ⟨after_,c,by simp [Region.execute,go,ran],same,⟨same.base loaded base,clocks,balance,known⟩⟩
  | false =>
    right
    obtain ⟨t,some_,checked⟩ := someOfAny (valid.resolve_left Bool.false_ne_true)
    subst mode
    obtain ⟨eq,rise⟩ := of_decide_eq_true checked
    cases sound with
    | @active _ c _ ready lt =>
      rw [eq] at ready
      obtain ⟨after_,ran,clocks,known⟩ := increment_known ready.clock ready.known cells rise
      have same : Agreed row s after_ := fun i inside => Body.increment_keeps (private_ i inside) ran
      exact ⟨after_,c.next,by simp [Region.execute,ran],same,
        ⟨same.base loaded ready.base,clocks,ready.balance.next lt,known⟩⟩

theorem tests (legal : Legal vs row r forms) (ready : Ready r forms ctx s) :
    r.slow.test.eval space s = some (decide (ctx.i < ctx.limit)) ∧
    r.fast.test.eval space s = some (decide (ctx.i < ctx.limit)) := by
  obtain ⟨_,slow,fast,_,_,_,key,_⟩ := legal
  have counter : s r.gate.counter = some (.word ctx.i) := by simpa using ready.known key
  have ok : (slowTest r.gate).eval space s = some (decide (ctx.i < ctx.limit)) := by
    simp [slowTest,Body.Test.eval,ofCell counter,ofCell ready.base.1,Body.compare]
  rw [slow,fast]
  refine ⟨ok,?_⟩
  unfold fastTest
  cases seen : r.iteration with
  | none => exact ok
  | some it =>
    obtain ⟨lap,laps⟩ := ready.clock it seen
    simp [Body.Test.eval,ofCell lap,ofCell laps,Body.compare,ready.balance.same]

end ViveProofs.ABI.Mapped.Bodies.Ordered
