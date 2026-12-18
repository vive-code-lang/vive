-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Comparison.Proof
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
  have bound : Body.word post g.limit = Body.word s g.limit := by
    cases arg : g.limit with
    | lit => rfl
    | reg i =>
      have slot : (i,.word) ∈ row := by simpa [arg,hasWord] using know.2.1
      simp [Body.word,Body.value,h _ (List.mem_map.mpr ⟨_,slot,rfl⟩)]
  apply saved.update bound
  intro i used
  obtain ⟨_,slot⟩ := slice (know.2.2 i used)
  exact h _ (List.mem_map.mpr ⟨_,slot,rfl⟩)

private theorem capacity (current : Holds schema space mem row s slots) (have_ : ∀ i ∈ views, sequence row i)
    (visits : Visited g lo hi count) :
    let fits := Vive.C.Views.Preheader.every (g.check .standard s lo hi count) views
    fits = some false ∨ fits = some true ∧ Covered s g lo count views := by
  induction views with
  | nil => exact .inr ⟨rfl,by simp [Covered]⟩
  | cons i vs ih =>
    obtain ⟨_,kind⟩ := slice (have_ i (.head _))
    obtain ⟨v,_,found,_,rep⟩ := current.get kind
    have cell : ∃ desc, s i = some (.sequence desc) := by
      cases rep
      exact ⟨_,found⟩
    obtain ⟨desc,found⟩ := cell
    rcases check_covers visits found with miss | ⟨hit,ok⟩
    · left; simp [Vive.C.Views.Preheader.every,miss]
    rcases ih (fun k inside => have_ k (.tail _ inside)) with miss | ⟨yes,covered⟩
    · left; simp [Vive.C.Views.Preheader.every,hit,miss]
    right
    refine ⟨by simp [Vive.C.Views.Preheader.every,hit,yes],?_⟩
    intro k used
    rcases List.mem_cons.mp used with rfl | rest
    · exact ⟨_,found,ok⟩
    · exact covered _ rest

private theorem probe (current : Holds schema space mem row s slots) (read : initialized g row) (scale : g.scale ≠ 0) :
    g.select s = some none ∨ ∃ ctx, g.select s = some (some ctx.laps) ∧
      s g.counter = some (.word ctx.i) ∧ ctx.lap = 0 ∧ Base g ctx s ∧ Balance g ctx ∧ ¬ctx.laps < g.minimum := by
  obtain ⟨lo,left,_⟩ := current.word (arg := .reg g.counter) read.1
  obtain ⟨hi,right,_⟩ := current.word (arg := g.limit) read.2.1
  have bound : Body.word s g.limit = some hi := by simp [Body.word,right]
  rcases count_visits g lo hi with reject | ⟨count,accepted,visits⟩
  · left; simp [Gate.select,ofCell left,bound,reject]
  by_cases short : count < g.minimum
  · left; simp [Gate.select,ofCell left,bound,accepted,short]
  rcases capacity current read.2.2 visits with miss | ⟨fit,covered⟩
  · left; simp [guard,Gate.select,ofCell left,bound,accepted,short,scale,miss]
  right
  refine ⟨⟨lo,hi,0,count,lo⟩,?_,left,rfl,⟨bound,covered⟩,⟨visits,by simp,by simp⟩,short⟩
  simp [guard,Gate.select,ofCell left,bound,accepted,short,scale,fit]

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
  have active : c.active := by
    unfold Cursor.active
    have pos := direct.2
    rw [zero]
    simp only [UInt64.lt_iff_toNat_lt] at *
    omega
  exact .inr ⟨_,go,.active ⟨base,clocks,balance,known⟩ active⟩

def Prepared (space : Space) (vs : Vars) (row : Row) (r : Region) (entry : Bool) (forms : Forms) (s : Cells) :=
  r.execute entry space s vs .specified = r.slow.run space s ∨
    ∃ after_ c, r.execute entry space s vs .specified = r.fast.run space after_ ∧
      Agreed row s after_ ∧ Tested r.gate c.lap.toNat ∧ Ready r forms c after_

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
      exact ⟨after_,c,by simp [Region.execute,go,ran],same,.inr valid,⟨same.base loaded base,clocks,balance,known⟩⟩
  | false =>
    right
    obtain ⟨t,some_,checked⟩ := someOfAny valid
    subst mode
    obtain ⟨eq,rise⟩ := of_decide_eq_true checked
    cases sound with
    | @active _ c _ ready lt =>
      rw [eq] at ready
      obtain ⟨after_,ran,clocks,known⟩ := increment_known ready.clock ready.known cells rise
      have same : Agreed row s after_ := fun i inside => Body.increment_keeps (private_ i inside) ran
      exact ⟨after_,c.next r.gate.delta,by simp [Region.execute,ran],same,.inl (by rw [Cursor.advanced lt]; omega),
        ⟨same.base loaded ready.base,clocks,ready.balance.next lt,known⟩⟩

private theorem choice (bit pass : Bool) (test : bit = pass ↔ lap < laps) :
    bit = (decide ((lap:UInt64) < laps) == pass) := by
  cases bit <;> cases pass <;> simp_all

private theorem decision (same : Gate.compares g pass test_)
    (counter : s g.counter = some (.word ctx.i)) (limit : Body.word s g.limit = some ctx.limit)
    (visit : g.relation.holds ctx.i.toNat ctx.limit.toNat ↔ ctx.lap < ctx.laps) :
    test_.eval space s = some (decide (ctx.lap < ctx.laps) == pass) := by
  cases test_ <;> try contradiction
  rename_i cmp x y
  rcases same with ⟨rfl,rfl,rel⟩ | ⟨rfl,rfl,rel⟩
  · rw [←rel,IR.Cmp.edge_iff] at visit
    simp [Body.Test.eval,ofCell counter,limit]
    exact choice _ _ visit
  · rw [←rel,IR.WordRelation.flip_iff,IR.Cmp.edge_iff] at visit
    simp [Body.Test.eval,ofCell counter,limit]
    exact choice _ _ visit

theorem tests (legal : Legal vs row r forms) (ready : Ready r forms ctx s)
    (tested : Tested r.gate ctx.lap.toNat) :
    let yes := decide (ctx.lap < ctx.laps) == r.continuesOnTrue
    r.slow.test.eval space s = some yes ∧ r.fast.test.eval space s = some yes := by
  obtain ⟨_,slow,fast,_,_,_,key,_⟩ := legal
  have counter : s r.gate.counter = some (.word ctx.i) := by simpa using ready.known key
  have visit := ready.balance.visits _ ready.balance.within tested
  rw [←ready.balance.at_] at visit
  have matched := decision (space := space) slow counter ready.base.1 visit
  rw [fast]
  refine ⟨matched,?_⟩
  unfold fastTest
  cases seen : r.iteration with
  | none => exact matched
  | some it =>
    cases dir : r.continuesOnTrue
    · simpa [dir] using matched
    obtain ⟨lap,laps⟩ := ready.clock it seen
    simp [Body.Test.eval,ofCell lap,ofCell laps,Body.compare]

end ViveProofs.ABI.Mapped.Bodies.Ordered
