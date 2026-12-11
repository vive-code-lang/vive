-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results.Bindings
import Vive.Compiler.ValueABI.Results.Arithmetic

/-! Relate a symbolic description of one step to the actual value
worker. Comparisons can add facts about the selected successor.
Assignments carry a known word or introduce a fresh symbol. -/
namespace Vive.Compiler.ValueABI.Results
open Vive.Core Reference Reference.Machine

structure Site (entry : Plan) where
  pc : Nat
  bound : Bindings entry

variable {q : CheckedProc} {entry : Plan} {s : Site entry}

def Advances (q : CheckedProc) (s : Site entry) (next : List (Site entry)) :=
  ∀ slots w, Known s.bound slots w → ∃ t ∈ next, ∃ updated z, Known t.bound updated z ∧
    ∀ graph policy m, advance graph policy ⟨q,s.pc,slots⟩ [] m = .ok (.next ⟨q,t.pc,updated⟩ [] m)

theorem jump (site : q.code[s.pc]? = some (.jump pc)) :
    Advances q s [⟨pc,s.bound⟩] := by
  intro slots w h
  exact ⟨_,.head _,slots,w,h,fun _ _ _ => by simp [advance,site,pure,Except.pure]⟩

theorem clear (site : q.code[s.pc]? = some (.step (.clear i) y n)) :
    Advances q s [⟨y,s.bound.forget i⟩] := by
  intro slots w h
  exact ⟨_,.head _,_,w,h.forget,fun _ _ _ => by simp [advance,site,runOp,bind,Except.bind,pure,Except.pure]⟩

theorem assign (site : q.code[s.pc]? = some (.step (.set i x) y n))
    (read : operand s.bound.homes x = some a) :
    Advances q s [⟨y,s.bound.put i a⟩] := by
  intro slots w h
  have arg := h.env.read read
  refine ⟨_,.head _,_,w,h.put a,?_⟩
  intro _ _ _
  simp [advance,site,runOp,arg,bind,Except.bind,pure,Except.pure]

private def projection (f : Bin) (x y : Atom) : Option Atom :=
  match x,y with
  | .constant a,.constant b => .some (.constant (f.eval a b))
  | _,_ => match f with
    | .xor => if y = .constant sign then some (flip x) else none
    | _ => none

private theorem projection_sound (h : projection op a b = some c) :
    c.get w = op.eval (a.get w) (b.get w) := by
  unfold projection at h
  split at h
  · cases h; rfl
  · split at h
    · split at h <;> cases h
      rw [flip_get,‹b = .constant sign›]
      rfl
    · cases h

/-- Accept either orientation and polarity of an edge that orders these words. -/
private def Ordered (fs : Facts) (x y : Atom) : Prop :=
  x = y ∨ ∃ f ∈ fs,
    let r := f.test.op.edge f.taken
    (x = f.test.a ∧ y = f.test.b ∧ r.impliesLE) ∨
    (x = f.test.b ∧ y = f.test.a ∧ r.flip.impliesLE)

private instance : Decidable (Ordered fs x y) := by unfold Ordered; infer_instance

private theorem Holds.le (fs : Holds w facts) (h : Ordered facts x y) : x.get w ≤ y.get w := by
  rcases h with rfl | ⟨f,hit,orientation⟩
  · exact UInt64.le_refl _
  apply UInt64.le_iff_toNat_le.mpr
  have edge := (f.test.op.edge_iff f.taken _ _).mpr (fs f hit)
  rcases orientation with ⟨rfl,rfl,le⟩ | ⟨rfl,rfl,le⟩
  · exact IR.WordRelation.le_of_edge edge le
  · exact IR.WordRelation.le_of_edge (IR.WordRelation.flip_sound edge) le

private def resultBound (b : Bindings entry) (f : Bin) (x y : Atom) :=
  let left := b.infer x
  let right := b.infer y
  match f with
  | .sub =>
    if Ordered b.facts y x then left.difference right else Interval.binary .sub left right
  | _ => Interval.binary f left right

private theorem Known.resultBound (h : Known b slots w) :
    (resultBound b f x y).Covers (f.eval (x.get w) (y.get w)) := by
  unfold Results.resultBound
  split
  · split
    · rename_i hit
      exact Interval.difference_cover (h.infer x) (h.infer y) (h.path.le hit)
    · exact Interval.binary_cover (h.infer x) (h.infer y)
  · exact Interval.binary_cover (h.infer x) (h.infer y)

def computed (b : Bindings entry) (i : Nat) (op : Bin) (x y : Atom) :=
  match projection op x y with
  | none => b.bounded i (resultBound b op x y)
  | some a => b.put i a

theorem binary (site : q.code[s.pc]? = some (.step (.bin f i x y) yes no))
    (left : operand s.bound.homes x = some a) (right : operand s.bound.homes y = some b) :
    Advances q s [⟨yes,computed s.bound i f a b⟩] := by
  intro slots w h
  let value := f.eval (a.get w) (b.get w)
  let next := slots.set! i (some (.word value))
  have exists_ : ∃ z, Known (computed s.bound i f a b) next z := by
    unfold computed
    cases eq : projection f a b with
    | none => exact h.bounded h.resultBound
    | some c => exact ⟨w,by simpa [next,value,← projection_sound eq] using h.put (i := i) c⟩
  obtain ⟨z,remain⟩ := exists_
  exact ⟨_,.head _,next,z,remain,fun _ _ _ => by
    simp [advance,site,runOp,next,value,h.env.read left,h.env.read right,bind,Except.bind,pure,Except.pure]⟩

def branches (state : Bindings entry) (test : Test) (to : Bool → Site entry) :=
  match predict state.context state.facts test with
  | some tag => [to tag]
  | none => [to true,to false]

theorem target_mem (known : Known state slots w) : to (test.run w) ∈ branches state test to := by
  unfold branches
  cases eq : predict _ _ _ with
  | none => cases test.run w <;> simp
  | some b => rw [predict_sound known.context known.path eq]; exact .head _

/-- A relationship between two variables transports their bounds.
For instance, a loop index below the trip count is also below the
declared upper bound on that count. -/
def observe (s : Bindings entry) (t : Test) (taken : Bool) : Bindings entry :=
  let seen := s.learn t taken
  match t.a,t.b with
  | .constant _,_ | _,.constant _ => seen
  | _,_ =>
    let a := (s.infer t.b).tested t.op taken
    let b := (s.infer t.a).reversed t.op taken
    (seen.narrow t.a a).narrow t.b b

theorem Known.observe (h : Known b slots w) (ok : t.run w = taken) : Known (observe b t taken) slots w := by
  unfold Results.observe
  split
  · exact h.learn ok
  · exact h.learn ok
  · exact ((h.learn ok).narrow (Interval.tested_cover (h.infer _) ok)).narrow (Interval.reversed_cover (h.infer _) ok)

def branch (s : Site entry) (test : Test) (yes no : Nat) (b : Bool) : Site entry :=
  ⟨if b then yes else no,observe s.bound test b⟩

theorem compare (site : q.code[s.pc]? = some (.step (.cmp op x y) yes no))
    (left : operand s.bound.homes x = some a) (right : operand s.bound.homes y = some b) :
    let test := Test.mk op a b
    Advances q s (branches s.bound test (branch s test yes no)) := by
  intro test slots w h
  let chosen := test.run w
  refine ⟨branch s test yes no chosen,target_mem h,slots,w,h.observe rfl,?_⟩
  intro graph policy m
  simp [advance,site,runOp,h.env.read left,h.env.read right,bind,Except.bind,pure,Except.pure,branch,chosen,test,Test.run]

def selected (s : Site entry) (t : Test) (target dst : Nat) (a b : Atom) (chosen : Bool) : Site entry :=
  ⟨target,(observe s.bound t chosen).put dst (if chosen then a else b)⟩

theorem choose (site : q.code[s.pc]? = some (.step (.select op dst x y a b) target no))
    (left : operand s.bound.homes x = some u) (right : operand s.bound.homes y = some v)
    (yesCase : operand s.bound.homes a = some l) (noCase : operand s.bound.homes b = some r) :
    let t := Test.mk op u v
    Advances q s (branches s.bound t (selected s t target dst l r)) := by
  intro t slots w h
  let taken := t.run w
  let arg := if taken then l else r
  refine ⟨selected s t target dst l r taken,target_mem h,_,w,(h.observe rfl).put arg,?_⟩
  intro graph policy m
  cases pick : op.eval (u.get w) (v.get w) <;>
    simp [advance,site,runOp,h.env.read left,h.env.read right,h.env.read yesCase,h.env.read noCase,
      bind,Except.bind,pure,Except.pure,selected,arg,taken,t,Test.run,pick]

def divided (s : Site entry) (a b : Atom) (dst rem yes no : Nat) (zero : Bool) : Site entry :=
  let seen := s.bound.learn ⟨.eq,b,.constant 0⟩ zero
  if zero then ⟨no,seen⟩ else
    ⟨yes,(seen.bounded dst {hi := (s.bound.infer a).hi}).bounded rem {hi := (s.bound.infer b).hi - 1}⟩

theorem divmod (site : q.code[s.pc]? = some (.step (.divmod dst rem x y) yes no))
    (left : operand s.bound.homes x = some a) (right : operand s.bound.homes y = some b) :
    Advances q s (branches s.bound ⟨.eq,b,.constant 0⟩ (divided s a b dst rem yes no)) := by
  intro slots w h
  let t := Test.mk .eq b (.constant 0)
  let splitAt := divided s a b dst rem yes no
  have hit : splitAt (t.run w) ∈ branches s.bound t splitAt := target_mem h
  have past := h.learn (t := t) rfl
  cases zero : t.run w <;> rw [zero] at hit past
  · have nz : b.get w ≠ 0 := by simpa [t,Test.run,IR.Cmp.eval,Atom.get] using zero
    have coverQ : ({hi := (s.bound.infer a).hi} : Interval).Covers (a.get w / b.get w) := by
      simp only [Interval.Covers,UInt64.toNat_div]
      exact ⟨Nat.zero_le _,Nat.le_trans (Nat.div_le_self ..) (h.infer a).2⟩
    have coverR : ({hi := (s.bound.infer b).hi-1} : Interval).Covers (a.get w % b.get w) := by
      have pos : 0 < (b.get w).toNat := by simp [← UInt64.toNat_inj] at nz; omega
      have := Nat.mod_lt (a.get w).toNat pos
      have := (h.infer b).2
      simp only [Interval.Covers,UInt64.toNat_mod]
      omega
    obtain ⟨_,knows⟩ := past.bounded (i := dst) coverQ
    obtain ⟨_,next⟩ := knows.bounded (i := rem) coverR
    exact ⟨_,hit,_,_,next,fun _ _ _ => by
      simp [advance,site,runOp,h.env.read left,h.env.read right,nz,divided,splitAt,bind,Except.bind,pure,Except.pure]⟩
  · have z : b.get w = 0 := eq_of_beq zero
    exact ⟨_,hit,_,w,past,fun _ _ _ => by
      simp [advance,site,runOp,h.env.read left,h.env.read right,z,divided,splitAt,bind,Except.bind,pure,Except.pure]⟩

end Vive.Compiler.ValueABI.Results
