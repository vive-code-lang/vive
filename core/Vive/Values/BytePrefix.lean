import Vive.Values.Reference.Machine

/-! A sequence of field reads and comparisons can share an entry length check
    when its only early exit is an ordinary refusal and it changes only locals. -/
namespace Vive.Values.BytePrefix
open Reference Reference.Machine

private def testOp (op : Cmp) (dst : Nat) (word : UInt64) (left : Bool) : Op :=
  if left then .cmp op (.lit word) (.reg dst) else .cmp op (.reg dst) (.lit word)

inductive Chain (proc : CheckedProc) (source failure : Nat) :
    Nat → Option Nat → Nat → Nat → Prop where
  | stop : Chain proc source failure pc last 0 0
  | read (hit : proc.code[pc]? = some (.step (.byteLoad dst source (.lit i) layout) yes failure))
      (localWord : proc.decl.args.length ≤ dst) (slot : dst < proc.decl.slots.length)
      (away : dst ≠ source) (rest : Chain proc source failure yes (some dst) need count) :
      Chain proc source failure pc last (max (i.toNat + layout.bytes) need) (count+1)
  | test (hit : proc.code[pc]? = some (.step (testOp op dst w left) yes failure))
      (rest : Chain proc source failure yes (some dst) need count) :
      Chain proc source failure pc (some dst) need (count+1)

structure Prefix (proc : CheckedProc) (source failure pc : Nat) (last : Option Nat) where
  need : Nat
  count : Nat
  checked : Chain proc source failure pc last need count

private def collect (proc : CheckedProc) (source failure pc : Nat) (last : Option Nat) :
    Nat → Prefix proc source failure pc last
  | 0 => ⟨0,0,.stop⟩
  | fuel+1 => Id.run do
    match hit : proc.code[pc]? with
    | some (.step (.byteLoad dst s (.lit i) layout) yes no) =>
      if h : s = source ∧ no = failure ∧ yes = pc+1 ∧ proc.decl.args.length ≤ dst ∧
          dst < proc.decl.slots.length ∧ dst ≠ source then
        let rest := collect proc source failure yes (some dst) fuel
        return ⟨max (i.toNat+layout.bytes) rest.need, rest.count+1,
          .read (h.2.1 ▸ h.1 ▸ hit) h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 rest.checked⟩
      return ⟨0,0,.stop⟩
    | some (.step (.cmp _ (.reg dst) (.lit _)) yes no) =>
      if h : last = some dst ∧ no = failure ∧ yes = pc+1 then
        let rest := collect proc source failure yes (some dst) fuel
        return ⟨rest.need,rest.count+1,h.1.symm ▸ .test (left := false) (h.2.1 ▸ hit) rest.checked⟩
      return ⟨0,0,.stop⟩
    | some (.step (.cmp _ (.lit _) (.reg dst)) yes no) =>
      if h : last = some dst ∧ no = failure ∧ yes = pc+1 then
        let rest := collect proc source failure yes (some dst) fuel
        return ⟨rest.need,rest.count+1,h.1.symm ▸ .test (left := true) (h.2.1 ▸ hit) rest.checked⟩
      return ⟨0,0,.stop⟩
    | _ => return ⟨0,0,.stop⟩

structure Entry (proc : CheckedProc) where
  source : Nat
  failure : Nat
  fields : Prefix proc source failure 0 none
  refused : proc.code[failure]? = some (.ret false)

def entry? (proc : CheckedProc) : Option (Entry proc) := do
  let some (.step (.byteLoad _ src (.lit i) layout) _ no) := (proc.code[0]? : Option Instr) | none
  let arg ← proc.decl.args[src]?
  guard (arg.live && (arg.ty == .bytes || arg.ty == .mutbytes))
  match ret : proc.code[no]? with
  | some (.ret false) =>
    let fields := collect proc src no 0 none 24
    guard (i.toNat + layout.bytes < fields.need)
    return ⟨src,no,fields,ret⟩
  | _ => none

def SameArgs (count : Nat) (s t : Slots) : Prop :=
  ∀ i, i < count → s[i]? = t[i]?

private def Ready (slots : Slots) : Option Nat → Prop
  | none => True
  | some i => ∃ w, readArg slots (.reg i) = .ok w

/-- The real machine reaches the refusal PC with identical memory, saved stack
    and formals. Any remaining fuel then executes from that frame verbatim. -/
def Reaches (p : Checked) (policy : RunPolicy) (proc : CheckedProc) (failure pc : Nat)
    (stack : List Continuation) (mem : Memory) (slots : Slots) (budget : Nat) : Prop :=
  ∃ (steps : Nat) (out : Slots), steps ≤ budget ∧ SameArgs proc.decl.args.length slots out ∧
    ∀ fuel, exec p policy (steps+fuel) ⟨proc,pc,slots⟩ stack mem =
      exec p policy fuel ⟨proc,failure,out⟩ stack mem

private theorem here {failure : Nat} : Reaches p policy proc failure failure stack mem slots budget :=
  ⟨0,slots,Nat.zero_le _,fun _ _ => rfl,fun fuel => by simp⟩

private theorem before {failure : Nat} (step : advance p policy ⟨proc,pc,slots⟩ stack mem =
      .ok (.next ⟨proc,next,updated⟩ stack mem))
    (same : SameArgs proc.decl.args.length slots updated)
    (tail : Reaches p policy proc failure next stack mem updated budget) :
    Reaches p policy proc failure pc stack mem slots (budget+1) := by
  obtain ⟨steps,out,cost,agree,run⟩ := tail
  refine ⟨steps+1,out,by omega,fun i hi => (same i hi).trans (agree i hi),?_⟩
  intro fuel
  rw [show steps+1+fuel = (steps+fuel)+1 by omega]
  simpa only [exec,step,bind,Except.bind] using run fuel

private theorem testStep (hit : proc.code[pc]? = some (.step (testOp op dst w left) yes no))
    (read : readArg slots (.reg dst) = .ok value) :
    ∃ pass : Bool, advance p policy ⟨proc,pc,slots⟩ stack mem =
      .ok (.next ⟨proc,if pass then yes else no,slots⟩ stack mem) := by
  have lit : readArg slots (.lit w) = .ok w := rfl
  cases left with
  | false =>
    refine ⟨op.eval value w, ?_⟩
    simp [advance,hit,testOp,runOp,read,lit,bind,Except.bind,pure,Except.pure]
  | true =>
    refine ⟨op.eval w value, ?_⟩
    simp [advance,hit,testOp,runOp,read,lit,bind,Except.bind,pure,Except.pure]

theorem Chain.short {failure : Nat} (fields : Chain proc src failure pc last need count)
    (seen : liveAt slots src = .ok (.byteView view)) (ready : Ready slots last)
    (frameSize : proc.decl.slots.length ≤ slots.size) (short : view.length < need) :
    Reaches p policy proc failure pc stack mem slots count := by
  induction fields generalizing slots with
  | stop => exact (Nat.not_lt_zero _ short).elim
  | @read pc dst yes need count _ i layout hit localWord slot away rest ih =>
    obtain ⟨value,raw⟩ := literalByteLoad policy slots mem src dst view seen layout i
    by_cases fit : i.toNat + layout.bytes ≤ view.length
    · let updated := slots.set! dst (some (.word value))
      have stepped : advance p policy ⟨proc,pc,slots⟩ stack mem = .ok (.next ⟨proc,yes,updated⟩ stack mem) := by
        simp [advance,hit,raw,fit,updated,bind,Except.bind,pure,Except.pure]
      have seen' : liveAt updated src = .ok (.byteView view) := by
        simpa [updated,liveAt,Array.set!_eq_setIfInBounds,away] using seen
      have inside : dst < slots.size := Nat.lt_of_lt_of_le slot frameSize
      have ready' : Ready updated (some dst) := by
        refine ⟨value,?_⟩
        simp [updated,readArg,liveAt,Array.set!_eq_setIfInBounds,
          Array.getElem?_setIfInBounds_self_of_lt inside,bind,Except.bind,pure,Except.pure]
      have same : SameArgs proc.decl.args.length slots updated := by
        intro j inArgs
        have neq : dst ≠ j := by omega
        simp [updated,Array.set!_eq_setIfInBounds,neq]
      apply before stepped same
      apply ih seen' ready' (by simpa [updated,Array.set!_eq_setIfInBounds] using frameSize)
      omega
    · have stepped : advance p policy ⟨proc,pc,slots⟩ stack mem = .ok (.next ⟨proc,failure,slots⟩ stack mem) := by
        simp [advance,hit,raw,fit,bind,Except.bind,pure,Except.pure]
      exact before stepped (fun _ _ => rfl) here
  | test hit rest ih =>
    obtain ⟨value,read⟩ := ready
    obtain ⟨pass,step⟩ := testStep (p := p) (policy := policy) (stack := stack) (mem := mem) hit read
    cases pass with
    | false => exact before (by simpa using step) (fun _ _ => rfl) here
    | true => exact before (by simpa using step) (fun _ _ => rfl) (ih seen ⟨value,read⟩ frameSize short)

private theorem SameArgs.set (same : SameArgs count s t) (j : Nat) (v : Option Value) :
    SameArgs count (s.set! j v) (t.set! j v) := by
  intro i hi
  simp only [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
  by_cases h : j = i
  · subst j
    have bound : (i < s.size) = (i < t.size) := by
      apply propext
      constructor <;> intro inside
      · exact (Array.getElem?_eq_some_iff.mp ((same i hi).symm.trans (Array.getElem?_eq_getElem inside))).1
      · exact (Array.getElem?_eq_some_iff.mp ((same i hi).trans (Array.getElem?_eq_getElem inside))).1
    simp [bound]
  · simp [h,same i hi]

private theorem SameArgs.parents (same : SameArgs count s t) (views : List (Nat × ByteView)) :
    SameArgs count (restoreParents views s) (restoreParents views t) := by
  induction views generalizing s t with
  | nil => exact same
  | cons x xs ih => exact ih (same.set x.1 (some (.byteView x.2)))

private theorem slot_eq (s : Slots) (i : Nat) : s[i]! = s[i]?.join := by
  by_cases h : i < s.size
  · simp [getElem!_pos s i h,Array.getElem?_eq_getElem h]
  · simp [getElem!_neg s i h,Array.getElem?_eq_none (Nat.le_of_not_gt h)]
    rfl

private theorem SameArgs.restore (same : SameArgs count s t) (formals : args.length ≤ count)
    (saved : Slots) : restoreArgs saved args s = restoreArgs saved args t := by
  let assign (src : Slots) (acc : Slots) (pair : Nat × Nat) := acc.set! pair.1 src[pair.2]!
  have fold (pairs : List (Nat × Nat)) (inRange : ∀ pair ∈ pairs, pair.2 < count) (acc : Slots) :
      pairs.foldl (assign s) acc = pairs.foldl (assign t) acc := by
    induction pairs generalizing acc with
    | nil => rfl
    | cons pair tail ih =>
      have equal : s[pair.2]! = t[pair.2]! := by
        rw [slot_eq,slot_eq,same pair.2 (inRange _ (List.mem_cons_self))]
      simp only [List.foldl_cons,assign,equal]
      exact ih (fun x hx => inRange x (.tail _ hx)) _
  exact fold args.zipIdx (fun pair hp => Nat.lt_of_lt_of_le
    (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)).1 formals) saved

/-- A short root returns false with unchanged memory and formal slots. -/
theorem Entry.root_refuses (entry : Entry proc) (seen : liveAt slots entry.source = .ok (.byteView view))
    (frameSize : proc.decl.slots.length ≤ slots.size) (short : view.length < entry.fields.need) :
    ∃ steps out, steps ≤ entry.fields.count+1 ∧ SameArgs proc.decl.args.length slots out ∧ ∀ fuel,
      exec p policy (steps+fuel) ⟨proc,0,slots⟩ [] mem = .ok (.returned false out,mem) := by
  obtain ⟨steps,out,cost,same,run⟩ := entry.fields.checked.short (p := p) (policy := policy)
    (stack := []) (mem := mem) seen trivial frameSize short
  refine ⟨steps+1,out,by omega,same,?_⟩
  intro fuel
  rw [show steps+1+fuel = steps+(fuel+1) by omega,run]
  simp [exec,advance,entry.refused,bind,Except.bind,pure,Except.pure]

/-- Under a caller, taking the refusal immediately restores exactly the frame
    the original instructions would restore, including projected byte views. -/
theorem Entry.called_refuses (entry : Entry proc) (k : Continuation)
    (arity : k.args.length ≤ proc.decl.args.length) (seen : liveAt slots entry.source = .ok (.byteView view))
    (frameSize : proc.decl.slots.length ≤ slots.size) (short : view.length < entry.fields.need) :
    ∃ steps ≤ entry.fields.count+1, ∀ fuel,
      exec p policy (steps+fuel) ⟨proc,0,slots⟩ (k::stack) mem =
      exec p policy fuel { k.caller with
        pc := k.no
        slots := restoreArgs k.caller.slots k.args (restoreParents k.parents slots) } stack mem := by
  obtain ⟨steps,out,cost,same,run⟩ := entry.fields.checked.short (p := p) (policy := policy)
    (stack := k::stack) (mem := mem) seen trivial frameSize short
  have restored := (same.parents k.parents).restore arity k.caller.slots
  refine ⟨steps+1,by omega,?_⟩
  intro fuel
  rw [show steps+1+fuel = steps+(fuel+1) by omega,run]
  simp [exec,advance,entry.refused,bind,Except.bind,pure,Except.pure,restored]

end Vive.Values.BytePrefix
