-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Search.Adapter
import Vive.Core.Reference.Library.Search.Window

/-! Recover the actual preflight and call sequence of windowed clients.
    When the range is valid, apply the direct certificate to the selected
    child. Rejected ranges must return through guard instructions alone. -/
namespace Vive.Core.Reference.Library.Search.Window
open Adapter

private inductive Mark where
  | first | last | key | width | size | field (index : Nat)
  deriving DecidableEq

private inductive View where
  | parent | child
  deriving DecidableEq

private inductive State where
  | reversed | beyond | ready
  deriving DecidableEq

private def State.fact (parent child : Words) (first last : UInt64) : State → Prop
  | .reversed => ¬first ≤ last
  | .beyond => first ≤ last ∧ ¬last.toNat ≤ parent.size
  | .ready => project parent first last = some child ∧ Sorted child

private structure Sample (state : State) where
  parent : Words
  child : Words
  fit : fits parent
  key : UInt64
  first : UInt64
  last : UInt64
  facts : state.fact parent child first last
  policy : RunPolicy
  memory : Memory

private def values (q : Query) (d : Sample status) : Env Mark View where
  scalar
    | .first => d.first
    | .last => d.last
    | .key => d.key
    | .width => d.last - d.first
    | .size => d.parent.size.toUInt64
    | .field i => (q.payload d.child d.key)[i]!
  object
    | .parent => .span d.parent
    | .child => .span d.child
  policy := d.policy
  memory := fun _ => d.memory

private abbrev env (q : Query) (d : Sample status) := (values q d).structured
private abbrev Frame := Structured Mark View
private abbrev arg (m : Mark) : Symbol Mark (Payload Mark View) := .word (.ref m)
private def role : Parameter → Symbol Mark (Payload Mark View)
  | .parent => .object (.atom .parent)
  | .first => arg .first
  | .last => arg .last
  | .key => arg .key

private def fields (q : Query) : Frame :=
  q.symbols ((List.range q.width).map (fun i => .ref (.field i)))

private theorem field_values (d : Sample status) :
    (env q d).slots (fields q) = q.result d.child d.key := by
  cases q <;> first | rfl | (rename_i side; cases side <;> rfl)

private theorem roles (d : Sample status) (params : Order) :
    (env q d).slots (params.map role).toArray = arguments params d.parent d.first d.last d.key := by
  have h : (env q d).value ∘ role = Parameter.value d.parent d.first d.last d.key := by
    funext role_; cases role_ <;> rfl
  simp [arguments,Env.slots,List.map_map,h]

private def args (params : Order) (q : Query) : Frame :=
  (params.map role).toArray ++ Array.replicate q.fields .vacant

private def out (params : Order) (q : Query) : Frame := (params.map role).toArray ++ fields q

private theorem concreteArgs (d : Sample status) :
    (env q d).slots (args params q) = inputs params q d.parent d.first d.last d.key := by
  unfold inputs args
  rw [←roles d params (q := q)]
  simp [Env.slots,Env.value]

private theorem concreteOut (d : Sample status) :
    (env q d).slots (out params q) = outputs params q d.parent d.child d.first d.last d.key := by
  unfold outputs out
  rw [←roles d params (q := q),←field_values d (q := q)]
  simp [Env.slots]

private def directArgs (q : Query) : Frame := #[.object (.atom .child),arg .key] ++ Array.replicate q.fields .vacant
private def directOut (q : Query) : Frame := #[.object (.atom .child),arg .key] ++ fields q

private def summary (d : Direct p proc q) (public_ : q ≠ .binary) :
    Summary (env q (status := .ready)) p (entry (env q) proc (directArgs q)) m :=
  ⟨true,directOut q,m,⟨d.steps,0⟩,false,fun x => by
    have before : (env q x).slots (directArgs q) = q.args x.child x.key := by
      simp [directArgs,Env.slots,Env.value,Query.args,arg,env,values,Env.structured,Payload.value,Env.number]
    have after : (env q x).slots (directOut q) = q.out x.child x.key := by
      rw [Query.out,←field_values x]
      simp [directOut,Env.slots,Env.value,arg,env,values,Env.structured,Payload.value,Env.number]
    have res := d.returns x.child (representable x.facts.1) x.facts.2 x.key x.policy x.memory
    simp only [Query.exit,if_neg public_] at res
    simp only [entry,before,after]
    exact res,by intro h; contradiction⟩

private def worker? [DecidableEq Instr] (state : State) (q : Query) (p : Checked) :
    Summarize (env q (status := state)) p :=
  match state with
  | .ready => fun proc s _ => do
    if h : s = directArgs q ∧ q ≠ .binary then
      let d ← Direct.certify? p proc q
      return h.1 ▸ summary d h.2
    none
  | _ => fun _ _ _ => none

private theorem ordered (d : Sample state) : (decide (d.first ≤ d.last)) = (state != .reversed) := by
  cases state with
  | reversed => exact decide_eq_false d.facts
  | beyond => exact decide_eq_true d.facts.1
  | ready => exact decide_eq_true (projected d.facts.1).1

private theorem inside (d : Sample state) (h : state ≠ .reversed) :
    (decide (d.last ≤ d.parent.size.toUInt64)) = (state == .ready) := by
  have size_ : d.parent.size.toUInt64.toNat = d.parent.size := UInt64.toNat_ofNat_of_lt' d.fit
  simp only [UInt64.le_iff_toNat_le,size_]
  cases state with
  | reversed => contradiction
  | beyond => exact decide_eq_false d.facts.2
  | ready => exact decide_eq_true (projected d.facts.1).2.1

private def compare? (state : State) (q : Query) (f : IR.Cmp) (a b : Number Mark) :
    Option (Comparison (env q (status := state)) f a b) :=
  match f,a,b with
  | .le, .ref .first, .ref .last => some ⟨state != .reversed,ordered⟩
  | .le, .ref .last, .ref .size =>
    if h : state ≠ .reversed then some ⟨state == .ready,fun x => inside x h⟩ else none
  | _,_,_ => none

private def openChild (ordered : state ≠ .reversed) {s : Frame} (source : s.object? src = some (.atom .parent))
    (start : s.number? a = some (.ref .first)) (count : s.number? b = some (.ref .width)) :
    Adapter.Effect (env q (status := state)) (.openSpan dst src a b) s m :=
  let ok := state == .ready
  ⟨ok,if ok then s.set! dst (.object (.atom .child)) else s,m,fun x => by
    have parent : readWords ((env q x).slots s) src = .ok x.parent := by
      simp only [readWords,Env.held _ source,bind,Except.bind]; rfl
    have first : readArg ((env q x).slots s) a = .ok x.first := Env.arg _ start
    have width : readArg ((env q x).slots s) b = .ok (x.last-x.first) := Env.arg _ count
    simp only [runOp,projectWindow,parent,first,width,bind,Except.bind,pure,Except.pure]
    cases state
    case reversed => contradiction
    case ready =>
      rw [(projected x.facts.1).2.2]
      simp only [show ok = true from rfl,↓reduceIte,Env.put]; rfl
    case beyond =>
      have h := UInt64.le_iff_toNat_le.mp x.facts.1
      have outside := x.facts.2
      rw [UInt64.toNat_sub_of_le _ _ h,Span.project,dif_neg (by omega)]
      rfl⟩

private def primitive (q : Query) (state : State) (op : Op) (s : Frame) (m : Nat) :
    Option (Adapter.Effect (env q (status := state)) op s m) := do
  match op with
  | .len dst src =>
    if h : s.object? src = some (.atom .parent) then
      return ⟨true,s.set! dst (arg .size),m,fun x => by
        have size : readLength ((env q x).slots s) src = .ok x.parent.size := by
          unfold readLength; rw [Env.held _ h]; rfl
        simp only [runOp,size,Env.put,bind,Except.bind,pure,Except.pure]; rfl⟩
    none
  | .openSpan _ src first count =>
    if g : state ≠ .reversed ∧ s.object? src = some (.atom .parent) ∧ s.number? first = some (.ref .first) ∧
        s.number? count = some (.ref .width) then
      return openChild g.1 g.2.1 g.2.2.1 g.2.2.2
    none
  | .drop i =>
    let ⟨.atom v,h⟩ ← Reader.object s i | none
    return ⟨true,s.set! i .vacant,m,fun x => by
      simp only [runOp,Env.held _ h,Env.put,bind,Except.bind,pure,Except.pure]
      cases v <;> simp [env,values,Env.structured,Payload.value,release,Env.value]⟩
  | op => structured? (values q) op s m

private def reader [DecidableEq Instr] (p : Checked) (q : Query) (state : State) :
    Reader (env q (status := state)) p where
  worker := worker? state q p
  compare := compare? state q
  calculate f a b := match f,a,b with
    | .sub, .ref .last, .ref .first => some ⟨.ref .width,fun _ => rfl⟩
    | _,_,_ => none
  primitive := primitive q state

private abbrev Admitted (p : Checked) (proc : CheckedProc) (q : Query) (params : Order) (state : State) :=
  let valid := state == .ready
  CheckedReturn (env q (status := state)) p proc (args params q)
    (if valid then out params q else args params q) valid (!valid) 0 0

private def validate [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Query)
    (params : Order) (state : State) : Option (Admitted p proc q params state) :=
  let valid := state == .ready
  (reader p q state).check proc (args params q)
    (if valid then out params q else args params q) valid (!valid)

private theorem Admitted.success (a : Admitted p proc q params .ready) (d : Sample .ready)
    (enough : a.cost.fixed ≤ n) :
    Returns p d.policy n (Machine.frame proc (inputs params q d.parent d.first d.last d.key)) d.memory
      true (outputs params q d.parent d.child d.first d.last d.key) d.memory := by
  have h := (a.executes d).extend enough
  change Returns p _ _ _ _ true ((env q d).slots (out params q)) _ at h
  rw [entry,concreteArgs,concreteOut] at h
  exact h

private theorem Admitted.refused (a : Admitted p proc q params state) (d : Sample state) (bad : state ≠ .ready)
    (enough : a.cost.fixed ≤ n) :
    let args := inputs params q d.parent d.first d.last d.key
    Returns p d.policy n (Machine.frame proc args) d.memory false args d.memory ∧
      Preflight d.policy (Machine.frame proc args) d.memory := by
  have ran := (a.executes d).extend enough
  have guard_ := a.preflight (by simp [bad]) d
  rw [entry,concreteArgs] at ran guard_
  have refused : (state == .ready) = false := Bool.eq_false_iff.mpr (fun h => bad (eq_of_beq h))
  simp [refused,concreteArgs] at ran
  exact ⟨ran,guard_⟩

/-- Check the selected worker under the two independent preflight
    failures and the successful projection. The latter reaches a
    certified query on the child and returns its exact payload. -/
def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Query) (params : Order := order) :
    Option (Certificate p proc q params) := do
  let shape ← if h : signature proc q params then some (PLift.up h) else none
  let reversed ← validate p proc q params .reversed
  let beyond ← validate p proc q params .beyond
  let ready ← validate p proc q params .ready
  return ⟨shape.down,max ready.cost.fixed (max reversed.cost.fixed beyond.cost.fixed),by
    intro parent child fit sorted key first last selected policy m
    exact ready.success ⟨parent,child,fit,key,first,last,⟨selected,sorted⟩,policy,m⟩ (by omega),by
    intro parent fit key first last failed policy m
    by_cases h : first ≤ last
    · have le := UInt64.le_iff_toNat_le.mp h
      have bad : ¬last.toNat ≤ parent.size := by
        intro bound
        have valid := (opens parent first last).mpr ⟨le,bound⟩
        rw [failed] at valid
        contradiction
      exact beyond.refused ⟨parent,parent,fit,key,first,last,⟨h,bad⟩,policy,m⟩ (by decide) (by omega)
    · exact reversed.refused ⟨parent,parent,fit,key,first,last,h,policy,m⟩ (by decide) (by omega)⟩

def inspect? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (params : Order := order) :
    Option (Σ q, Certificate p proc q params) := do
  for q in Query.all.erase .binary do
    if let some cert := certify? p proc q params then return ⟨q,cert⟩
  none

end Vive.Core.Reference.Library.Search.Window
