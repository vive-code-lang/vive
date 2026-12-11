-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Affine.PointFrame
import Vive.Core.Optimize.Loops.Affine.Envelope
import Vive.Core.Optimize.Loops.Affine.Transpose

namespace Vive.Core.Loops.Affine.Point
open Reference Optimizer.Elision
variable {stage : Stage} {p : CheckedProc} {es : List Event} {start : Slots}

/-- These are the ordered subtraction and division tests of an extent
    guard. A zero stride consumes no part of the remaining interval. -/
def passes (a : Access) (rows cols base size : Nat) :=
  let initial := a.address.offset + a.width
  let free := size - initial - base
  let x := (rows - 1) / a.address.rowDivisor
  let y := (cols - 1) / a.address.columnDivisor
  let r := a.address.row
  let c := a.address.column
  initial ≤ size ∧ base ≤ size - initial ∧
  (0 < r → x ≤ free / r) ∧ (0 < c → y ≤ (free - x*r) / c)

private theorem allowance (h : 0 < k → x ≤ free/k) : k*x ≤ free := by
  cases k with
  | zero => simp
  | succ n => simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mp (h (Nat.succ_pos n))

theorem fits (test : passes a rows cols base size) (row : i < rows) (col : j < cols) :
    a.address.atPoint i j base + a.width ≤ size := by
  apply a.address.fitted row col
  unfold passes at test
  dsimp only at test
  have r := allowance test.2.2.1
  have c := allowance test.2.2.2
  rw [Nat.mul_comm ((rows-1) / a.address.rowDivisor)] at c
  unfold Address.atPoint
  omega

/-- The preflight observes entry descriptors, constants and loop limits.
    The two scheduled counts are captured once, before entering a tile. -/
structure Guarded (r : Region) (start : Slots) (rows cols : Nat) : Prop where
  constants : ∀ i w, r.constants.lookup i = some w → Range.word start i = w.toNat
  test : ∀ stage ∈ r.stages.toList, ∀ a ∈ stage.accesses.toList,
    passes a rows cols ((a.address.base.map (Range.word start)).getD 0) (extent start a.view)
  limit : ∀ stage ∈ r.stages.toList, ∀ axis d i k, columnAxis stage < axis →
    stage.dimensions[axis]? = some d → d.limit = .reg i → d.maximum = some k → Range.word start i ≤ k

abbrev Coordinates := Nat → UInt64

/-- Unbound inner axes cannot contribute to an address. Choose coordinates
    inside their dimensions, leaving each actual induction value unchanged. -/
def coordinate (stage : Stage) (u : Coordinates) (i : Nat) : Nat :=
  if i ≤ columnAxis stage then (u i).toNat else
  match (stage.dimensions[i]?).bind (·.maximum) with
  | none => (u i).toNat
  | some n => min (u i).toNat (n-1)

theorem word_coordinate (stage : Stage) (u : Coordinates) (i : Nat) : coordinate stage u i < 2^64 := by
  have := (u i).toNat_lt
  unfold coordinate; split <;> try omega
  split <;> omega

private theorem inner {u : Coordinates} (sizes : stage.dimensions.toList.all (fun d => d.maximum.all (· > 0)))
    (after : columnAxis stage < axis) (atDim : stage.dimensions[axis]? = some d) (some_ : d.maximum = some n) :
    coordinate stage u axis < n := by
  have member : d ∈ stage.dimensions.toList := by
    simpa using (Array.mem_of_getElem? atDim)
  have size := List.all_eq_true.mp sizes d member
  simp [some_] at size
  simp [coordinate,Nat.not_le.mpr after,atDim,some_]; omega

def rowAt (stage : Stage) (u : Coordinates) := if stage.row.isSome then (u 0).toNat else 0

private theorem projected (u : Coordinates) (present : stage.row.isSome || a.row == 0) :
    Address.atCoordinates a (coordinate stage u) origin stage.row.isSome =
      a.atPoint (rowAt stage u) (u (columnAxis stage)).toNat ((a.base.map origin).getD 0) := by
  cases hit : stage.row.isSome <;> simp [hit] at present
  · simp [Address.atCoordinates,Address.atPoint,rowAt,columnAxis,hit,present,coordinate]
  · simp [Address.atCoordinates,Address.atPoint,rowAt,columnAxis,hit,coordinate]

private theorem some_of_any {x : Option α} (yes : x.any f) : ∃ y, x = some y ∧ f y := by
  cases x <;> simp_all

theorem covered_bound (guarded : Guarded region start rows cols)
    (member : stage ∈ region.stages.toList)
    (x : rowAt stage u < rows) (y : (u (columnAxis stage)).toNat < cols)
    (shape : p.decl.slots.length ≤ start.size) (past : Visited p policy (events region) start s)
    (changes : changed? p (events region) = some global)
    (fixed : stage.accesses.toList.all (fun a => !global.contains a.view && (stage.row.isSome || a.address.row == 0)))
    (sizes : stage.dimensions.toList.all (fun d => d.maximum.all (· > 0)))
    (held : Env.Holds env (coordinate stage u) (Range.word start) s)
    (access : Optimizer.Access.ofOp op = some a) (checked : covered stage env op)
    (read : readArg s a.index = .ok w) : w.toNat + a.width ≤ extent s a.owner := by
  simp only [covered,access] at checked
  obtain ⟨expr,ev,there⟩ := some_of_any checked
  obtain ⟨field,atField,used⟩ := some_of_any there
  obtain ⟨found,owner⟩ := Bool.and_eq_true_iff.mp used
  rw [← Array.any_toList] at found
  obtain ⟨f,known,eq⟩ := List.any_eq_true.mp found
  cases of_decide_eq_true eq
  have view := beq_iff_eq.mp owner
  obtain ⟨untouched,present⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp fixed field known)
  have same : extent s field.view = extent start field.view :=
    Int.ofNat.inj (past.keeps shape changes (x := .size field.view) (by simpa using untouched))
  have high := (Relation.project_covers_inner _ (coordinate stage u) (Range.word start)
    (fun _ _ _ after dim cap => inner sizes after dim cap) atField).2
  rw [projected u present] at high
  have full := fits (guarded.test stage member field known) x y
  have value := held.operand ev read
  rw [value,Nat.toUInt64,UInt64.toNat_ofNat',← view,same]
  have limited := Nat.mod_le (expr.eval (coordinate stage u) (Range.word start)) (2^64)
  dsimp only at high
  omega


/-- A prefix of the rendered point. Every site takes its checked operation.
    Earlier iterations may follow any path through the same operations.
    A nested coordinate always comes from the loop's saved count. -/
inductive At (p : CheckedProc) (policy : RunPolicy) (stage : Stage) (u : Coordinates) :
    Code → Slots → Nat → Slots → Prop where
  | here : At p policy stage u (.site pc rest) s pc s
  | step (edge : RawStep p policy i s dst t) (next : At p policy stage u rest t pc end_) :
      At p policy stage u (.site i rest) s pc end_
  | bind (next : At p policy stage u rest (assign s i (u axis)) pc end_) :
      At p policy stage u (.bind axis i rest) s pc end_
  | within (count : readArg s stage.dimensions[axis]!.limit = .ok w) (inside : (u axis).toNat < w.toNat)
      (past : Visited p policy (.bind stage.dimensions[axis]!.home :: body.events stage) s t)
      (next : At p policy stage u body (assign t stage.dimensions[axis]!.home (u axis)) pc end_) :
      At p policy stage u (.axis axis body rest) s pc end_
  | after (past : Visited p policy (.bind stage.dimensions[axis]!.home :: body.events stage) s t)
      (next : At p policy stage u rest t pc end_) : At p policy stage u (.axis axis body rest) s pc end_

private theorem entered (guarded : Guarded region start rows cols) (member : stage ∈ region.stages.toList)
    (past : Visited p policy (events region) start s)
    (shape : p.decl.slots.length ≤ start.size) (changes : changed? p (events region) = some global)
    (after : columnAxis stage < axis) (found : stage.dimensions[axis]? = some dim)
    (test : validLimit global dim) (count : readArg s dim.limit = .ok w) (inside : (u axis).toNat < w.toNat) :
    coordinate stage u axis = (u axis).toNat := by
  obtain ⟨k,cap,valid⟩ := some_of_any test
  have le : w.toNat ≤ k := by
    have fits := (Bool.and_eq_true_iff.mp valid).2
    cases h : dim.limit <;> rw [h] at count fits
    · cases count; exact of_decide_eq_true fits
    · rename_i i
      have kept := past.keeps shape changes (x := .word i) (by simpa using fits)
      have eq : Range.word s i = Range.word start i := Int.ofNat.inj kept
      rw [← Range.seen count,eq]
      exact guarded.limit stage member axis dim i k after found h cap
  simp [coordinate,found,cap]
  omega

private theorem site_ok (ok : check p stage global env (.site pc rest)) :
    ∃ op yes no ds, p.code[pc]? = some (.step op yes no) ∧ writes? p (.site pc) = some ds ∧
      covered stage env op ∧ check p stage global (advance p.decl.slots.length env op ds) rest := by
  unfold check check.run at ok
  split at ok <;> try contradiction
  rename_i op yes no ds site writes
  exact ⟨_,_,_,_,site,writes,Bool.and_eq_true_iff.mp ok⟩

private theorem inside_ok (ok : check p stage global env (.axis i body rest)) :
    let d := stage.dimensions[i]!
    ∃ changed, changed? p (.bind d.home :: body.events stage) = some changed ∧
      columnAxis stage < i ∧ i < stage.dimensions.size ∧ d.home < p.decl.slots.length ∧ validLimit global d ∧
      check p stage global ((env.forget changed).put d.home (.coordinate i)) body ∧
      check p stage global (env.forget changed) rest := by
  obtain ⟨_,read,passed⟩ := some_of_any ok
  exact ⟨_,read,by simpa only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] using passed⟩

private theorem At.passed (guarded : Guarded region start rows cols)
    (member : stage ∈ region.stages.toList) (shape : p.decl.slots.length ≤ start.size)
    (changes : changed? p (events region) = some global)
    (path : At p policy stage u block s pc t)
    (past : Visited p policy (events region) start s) (sub : block.events stage ⊆ events region)
    (ok : check p stage global env block) (held : Env.Holds env (coordinate stage u) (Range.word start) s) :
    ∃ env op yes no, p.code[pc]? = some (.step op yes no) ∧ covered stage env op ∧
      Env.Holds env (coordinate stage u) (Range.word start) t ∧ Visited p policy (events region) start t := by
  induction path generalizing env with
  | here =>
    obtain ⟨op,yes,no,_,site,_,covered_,_⟩ := site_ok ok
    exact ⟨_,_,_,_,site,covered_,held,past⟩
  | step edge _ next =>
    obtain ⟨op,yes,no,ds,site,writes,_,checked⟩ := site_ok ok
    exact next (past.op (sub List.mem_cons_self) edge) (fun _ h => sub (List.mem_cons_of_mem _ h)) checked
      (held.next (word_coordinate stage u) (by rwa [past.size]) edge site writes)
  | @bind rest s home axis _ _ _ next =>
    simp only [check,check.run,Bool.and_eq_true,decide_eq_true_eq] at ok
    have updated := held.coordinate (axis := axis) (Nat.lt_of_lt_of_le ok.1.2 (by rwa [past.size]))
    simp only [coordinate,ok.1.1,if_true,Nat.toUInt64,UInt64.ofNat_toNat] at updated
    exact next (past.counter (sub List.mem_cons_self)) (fun _ h => sub (List.mem_cons_of_mem _ h)) ok.2 updated
  | @within s axis w body t pc end_ rest count inside earlier _ next =>
    obtain ⟨inner_,read,after,size,enough,valid,checked,_⟩ := inside_ok ok
    have dim : stage.dimensions[axis]? = some stage.dimensions[axis]! := by
      rw [Array.getElem?_eq_getElem size,getElem!_pos stage.dimensions _ size]
    have bound := entered guarded member past shape changes after dim valid count inside
    have carried := held.forget earlier (by rwa [past.size]) read
    have updated := carried.coordinate (axis := axis) (Nat.lt_of_lt_of_le enough (by rwa [earlier.size,past.size]))
    rw [bound,Nat.toUInt64,UInt64.ofNat_toNat] at updated
    have previous := past.continueWith earlier (fun _ h => sub (List.mem_append_left _ h))
    exact next (previous.counter (sub (List.mem_append_left _ List.mem_cons_self)))
      (fun _ h => sub (List.mem_append_left _ (List.mem_cons_of_mem _ h))) checked updated
  | after earlier _ next =>
    obtain ⟨inner_,read,_,_,_,_,_,checked⟩ := inside_ok ok
    exact next (past.continueWith earlier (fun _ h => sub (List.mem_append_left _ h)))
      (fun _ h => sub (List.mem_append_right _ h)) checked (held.forget earlier (by rwa [past.size]) read)


/-- Any reached address in any selected stage fits the current descriptor.
    No projected relation, summary or SSA value is assumed correct. -/
theorem point_bound (plan : Approved p) (guarded : Guarded plan.toRegion start rows cols)
    (member : stage ∈ plan.stages.toList) (shape : p.decl.slots.length ≤ start.size)
    (x : rowAt stage u < rows) (y : (u (columnAxis stage)).toNat < cols)
    (past : Visited p policy (events plan.toRegion) start s)
    (path : At p policy stage u (program stage) s pc t)
    (site : p.code[pc]?.bind Optimizer.Access.atInstr = some a)
    (read : readArg t a.index = .ok w) : w.toNat + a.width ≤ extent t a.owner := by
  obtain ⟨global,changes,all⟩ := some_of_any plan.checked
  have issued : (stage,program stage) ∈ programs plan.toRegion :=
    List.mem_map.mpr ⟨stage,member,rfl⟩
  have accepted := List.all_eq_true.mp all _ issued
  simp only [Bool.and_eq_true,← Array.all_toList] at accepted
  have sub : (program stage).events stage ⊆ events plan.toRegion :=
    fun _ h => List.mem_flatMap.mpr ⟨_,issued,h⟩
  obtain ⟨env,op,_,_,actual,checked,held,there⟩ := path.passed guarded member shape changes past sub
    accepted.2 (past.known shape changes guarded.constants)
  rw [actual] at site
  exact covered_bound guarded member x y shape there changes accepted.1.1 accepted.1.2 held site checked read


def packedStart (s : Slots) (a : Access) (i j : Nat) : Nat :=
  (a.address.base.map (Range.word s)).getD 0 + a.address.offset + i*a.address.row + j*a.address.column

/-- A source vector spans consecutive rows and a destination vector spans
    consecutive columns. Width one in lanes covers the scalar fringes. -/
theorem packed_bound (plan : Plan p) (chosen : plan.transposeCopy? = some copy)
    (gate : Guarded plan.toRegion start rows cols)
    (across : j + lanes ≤ cols) (down : i + lanes ≤ rows) (line : k < lanes) :
    packedStart start copy.input i j + k*copy.input.address.column + lanes*copy.input.width ≤ extent start copy.input.view ∧
    packedStart start copy.output i j + k*copy.output.address.row + lanes*copy.input.width ≤ extent start copy.output.view := by
  obtain ⟨⟨same,inp,out,ri,ci,ro,co⟩,st,mem,left,right⟩ := plan.copy_covered chosen
  cases lanes with
  | zero => omega
  | succ n =>
    have a := fits (gate.test st mem copy.input left) (i := i+n) (j := j+k) (by omega) (by omega)
    have b := fits (gate.test st mem copy.output right) (i := i+k) (j := j+n) (by omega) (by omega)
    simp only [Address.atPoint,ri,ci,ro,co,Nat.div_one,Nat.mul_add,inp,out,← same] at a b
    simp only [packedStart,inp,out,Nat.succ_mul,Nat.mul_comm i,Nat.mul_comm j,Nat.mul_comm n,Nat.mul_comm k]
    omega

end Vive.Core.Loops.Affine.Point
