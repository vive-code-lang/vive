import Vive.ComputabilityLimit
import Vive.SystemCounters

/-! An ordinary checked System caller acquires one heap cell, parks its owner
    in a call frame and releases it after a two-counter computation returns.
    Counter stacks may grow without a fixed bound. `ComputabilityLimit.CM2`
    implements the machine whose halting problem is undecidable in
    [Dudenhefner, Theorem 6](https://doi.org/10.4230/LIPIcs.FSCD.2022.16). -/
namespace Vive.ReleaseLimit

open Universality
open ComputabilityLimit
open SystemCounters (rows)

private def exchange (entry j : Fin (n+1)) := if j = 0 then entry else if j = entry then 0 else j

@[simp] private theorem exchange_start (entry : Fin (n+1)) : exchange entry 0 = entry := by simp [exchange]
@[simp] private theorem exchange_entry (entry : Fin (n+1)) : exchange entry entry = 0 := by
  by_cases zero : entry = 0 <;> simp [exchange, zero]
@[simp] private theorem exchange_twice (entry j : Fin (n+1)) : exchange entry (exchange entry j) = j := by
  by_cases zero : j = 0 <;> by_cases atEntry : j = entry <;> simp_all [exchange]

private def moveTargets (f : Fin n → Fin n) : Instr r n → Instr r n
  | .halt => .halt
  | .inc i u => .inc i (f u)
  | .dec i u v => .dec i (f u) (f v)

private def moveGraph (entry : Fin (n+1)) (g : Graph r (n+1)) : Graph r (n+1) :=
  fun pc => moveTargets (exchange entry) (g (exchange entry pc))

private def moveConfig (entry : Fin (n+1)) (c : Config r (n+1)) : Config r (n+1) :=
  {c with pc := c.pc.map (exchange entry)}

private theorem move_tick (g : Graph r (n+1)) (entry) (c : Config r (n+1)) :
    tick (moveGraph entry g) (moveConfig entry c) = moveConfig entry (tick g c) := by
  cases pc : c.pc with
  | none => simp [tick, moveConfig, pc]
  | some j =>
    cases op : g j with
    | halt | inc => simp [tick, moveGraph, moveConfig, pc, op, moveTargets]
    | dec i l r => cases v : c.regs i <;> simp [tick, moveGraph, moveConfig, pc, op, moveTargets, v]

private theorem move_prefix (g : Graph r (n+1)) (entry) (c : Config r (n+1)) (k : Nat) :
    after (moveGraph entry g) (moveConfig entry c) k = moveConfig entry (after g c k) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => simp only [after, move_tick, ih]

private def entry (p : CM2.Program) (s : CM2.State) : Fin (p.length+1) := (CM2.config p s).pc.getD 0
def graph (p : CM2.Program) (s : CM2.State) := moveGraph (entry p s) (CM2.graph p)
def initialConfig (s : CM2.State) (n : Nat) : Config 2 (n+1) := ⟨some 0, s.regs⟩

private theorem source_halt (p : CM2.Program) (s : CM2.State) (k : Nat) :
    CM2.run p s k = none ↔ (after (graph p s) (initialConfig s p.length) k).pc = none := by
  have start : moveConfig (entry p s) (CM2.config p s) = initialConfig s p.length := by
    have pc : (CM2.config p s).pc = some (entry p s) := rfl
    simp only [moveConfig,pc,initialConfig]
    change (⟨some (exchange (entry p s) (entry p s)),s.regs⟩ : Config 2 (p.length+1)) = ⟨some 0,s.regs⟩
    rw [exchange_entry]
  rw [CM2.prefixes, ← start, graph, move_prefix]
  simp [moveConfig]

abbrev State := SystemCounters.State
private def proc : SystemCounters.Proc :=
  let free : System.Ctx := [.word, .word, .vacant]
  let held : System.Ctx := [.word, .word, .owner]
  ⟨free, (free, free), [(free, .prim (.allocate 2 (.lit 1)) 1 4),
    (held, .call 2 0 2 2), (held, .prim (.release 2) 3 4), (free, .ret true), (free, .ret false)]⟩

def program (g : Graph 2 n) : SystemCounters.Program := [SystemCounters.proc g, proc]

theorem accepted (g : Graph 2 n) : Language.check System.rules (program g) = true := by
  have orig := SystemCounters.compile_accepted g
  simp only [SystemCounters.compile, program, Language.check, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, List.all_eq_true] at orig ⊢
  refine ⟨⟨orig.1, ?_⟩, ?_⟩
  · intro block h
    have checked := orig.2 block h
    rcases List.mem_append.mp h with body | sentinel
    · obtain ⟨pc, rfl⟩ := List.mem_ofFn.mp body
      cases op : g pc <;> simp_all [SystemCounters.emit, Language.checkBlock]
    · have e : block = (SystemCounters.ctx 2, .ret false) := by simpa using sentinel
      subst block; exact checked
  · have check : (Language.edge System.rules proc proc.entry 0 && proc.blocks.all
        (fun (t,i) => Language.checkBlock System.rules [SystemCounters.proc g,proc] proc t i)) = true := rfl
    simpa only [Bool.and_eq_true, List.all_eq_true] using check

def owner : System.Row := ⟨2, 1, .owner 0 #[0], [], []⟩
def released : System.Row := ⟨2, 1, .vacant, [0], []⟩

def start (rs : Regs 2) : State := .active 1 0 (rows rs ++ [System.Row.empty 2])
private def acquired (rs : Regs 2) : State := .active 1 1 (rows rs ++ [owner])
private def parked (c : Config 2 n) : State := .calling 1 2 2 2 [owner] (SystemCounters.encode c)

def HasReceipt (m : State) := ∃ row ∈ System.allRows m, row.bank = 2 ∧ 0 ∈ row.receipts

theorem accounted_owner : (System.Row.empty 2).alloc? 1 = some owner ∧ owner.close? = some released ∧
    System.Accounted owner ∧ System.Accounted released := ⟨rfl, rfl, .refl _, .refl _⟩

theorem initial_rep (rs : Regs 2) : System.Rep [0,1,2] [.word,.word,.vacant] (rows rs ++ [System.Row.empty 2]) := by
  have rep := SystemCounters.rows_rep rs
  refine ⟨?_, ?_, by decide, ?_⟩
  · rw [System.shape, List.map_append]
    change System.shape (rows rs) ++ [.vacant] = _
    rw [rep.typed]; rfl
  · simpa [System.banks, System.Row.empty] using rep.bankPerm.append_right [2]
  · intro r mem
    rcases List.mem_append.mp mem with counter | last_
    · exact rep.accounted r counter
    · obtain rfl : r = System.Row.empty 2 := by simpa using last_
      exact System.empty_accounted _

private theorem rows_len (rs : Regs 2) : (rows rs).length = 2 := by simp [rows]

private theorem last (rs : Regs 2) (r : System.Row) : (rows rs ++ [r])[2]? = some r := by
  rw [List.getElem?_append_right (by simp [rows_len]), rows_len]; rfl

private theorem put_last (rs : Regs 2) (a b : System.Row) : (rows rs ++ [a]).set 2 b = rows rs ++ [b] := by
  rw [List.set_append_right _ _ (by simp [rows_len]), rows_len]; rfl

private theorem fetch_caller (g : Graph 2 n) (pc : Nat) :
    Language.fetch (Language.erase (program g)) 1 pc = (proc.blocks[pc]?).map Prod.snd := by
  simp [Language.fetch, Language.erase, program]

def grant : Language.Turn Bool := {env := true}

private theorem allocate (g : Graph 2 n) (rs : Regs 2) :
    Language.step System.runtime (Language.erase (program g)) grant (start rs) () = some (acquired rs, ()) := by
  simp [start, acquired, Language.step, fetch_caller, proc, Language.dispatch, System.runtime, System.exec,
    grant, Vive.Core.IR.Arg.eval, last, System.Row.alloc?, put_last, Language.pick, owner, System.Row.empty]

theorem allocation_refused (g : Graph 2 n) (rs : Regs 2) (done_ : Language.Turn Bool) :
    Language.run System.runtime (Language.erase (program g)) (start rs) () [{env := false}, done_] =
      some (.returned false (rows rs ++ [System.Row.empty 2]), ()) := by
  simp [start, Language.run, Language.step, fetch_caller, proc, Language.dispatch, System.runtime, System.exec,
    Vive.Core.IR.Arg.eval, last, Language.pick]

private theorem enter (g : Graph 2 n) (rs : Regs 2) (zero : Fin n) (entry : zero.val = 0)
    (e : Language.Turn Bool) :
    Language.step System.runtime (Language.erase (program g)) e (acquired rs) () = some (parked ⟨some zero,rs⟩, ()) := by
  have partition (xs : System.State) : System.divide xs.length (xs ++ [owner]) = some (xs, [owner]) := by
    simp [System.divide]
  have split : System.divide 2 (rows rs ++ [owner]) = some (rows rs, [owner]) := by simpa [rows_len] using partition (rows rs)
  simp [acquired, parked, SystemCounters.encode, entry, Language.step, fetch_caller, proc, Language.dispatch,
    System.runtime, split]

private theorem parked_step (g : Graph 2 n) (c : Config 2 n) (live : c.pc ≠ none) (e : Language.Turn Bool) :
    Language.step System.runtime (Language.erase (program g)) e (parked c) () = some (parked (tick g c), ()) := by
  have before := SystemCounters.tick_compiles g c e
  cases pc : c.pc with
  | none => contradiction
  | some j =>
    have same : Language.fetch (Language.erase (program g)) 0 j.val =
        Language.fetch (Language.erase (SystemCounters.compile g)) 0 j.val := rfl
    simp only [SystemCounters.encode, pc, Language.step] at before
    simp only [parked, SystemCounters.encode, pc, Language.step, Language.Machine.result?, same]
    rw [before]; rfl

private theorem noReceipt (rs : Regs 2) : ¬∃ row ∈ rows rs ++ [owner], row.bank = 2 ∧ 0 ∈ row.receipts := by
  rintro ⟨r, mem, bank, receipt⟩
  rcases List.mem_append.mp mem with counter | owned
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp counter
    change i.val = 2 at bank
    exact Nat.ne_of_lt i.isLt bank
  · obtain rfl : r = owner := by simpa using owned
    simp [owner] at receipt

private theorem parked_rows (c : Config 2 n) : System.allRows (parked c) = rows c.regs ++ [owner] := by
  cases h : c.pc <;> simp [parked,SystemCounters.encode,h,System.allRows]

private theorem hasReleased (rs : Regs 2) : ∃ row ∈ rows rs ++ [released], row.bank = 2 ∧ 0 ∈ row.receipts :=
  ⟨released, by simp, rfl, by simp [released]⟩

private theorem resumed (g : Graph 2 n) (c : Config 2 n) (stop : c.pc = none) (e : Language.Turn Bool) :
    Language.step System.runtime (Language.erase (program g)) e (parked c) () =
      some (.active 1 2 (rows c.regs ++ [owner]), ()) := by
  simp [parked,SystemCounters.encode,stop,Language.step,Language.Machine.result?,Language.pick,System.runtime]

private theorem discharged (g : Graph 2 n) (rs : Regs 2) (e : Language.Turn Bool) :
    Language.step System.runtime (Language.erase (program g)) e (.active 1 2 (rows rs ++ [owner])) () =
      some (.active 1 3 (rows rs ++ [released]), ()) := by
  simp [Language.step,fetch_caller,proc,Language.dispatch,System.runtime,System.exec,last,Language.pick,
    owner,released,System.Row.close?,System.Row.kill,System.Val.liveEpochs,put_last]

private theorem returned (code : Language.Image System.Op System.Cut) (b : Bool) (xs : System.State)
    (turns : List (Language.Turn Bool)) :
    Language.run System.runtime code (.returned b xs) () turns = some (.returned b xs, ()) := by
  induction turns with | nil => rfl | cons e es ih => simpa [Language.run,Language.step] using ih

private theorem stays_released (g : Graph 2 n) (rs : Regs 2) (es : List (Language.Turn Bool)) :
    ∃ m, Language.run System.runtime (Language.erase (program g)) (.active 1 3 (rows rs ++ [released])) () es =
      some (m, ()) ∧ HasReceipt m := by
  cases es with
  | nil => exact ⟨_,rfl,hasReleased rs⟩
  | cons e es =>
    refine ⟨.returned true _, ?_, hasReleased rs⟩
    simp [Language.run, Language.step,fetch_caller,proc,Language.dispatch,returned]

private theorem once_stopped (g : Graph 2 n) (c : Config 2 n) (stop : c.pc = none)
    (es : List (Language.Turn Bool)) (enough : 2 ≤ es.length) :
    ∃ m, Language.run System.runtime (Language.erase (program g)) (parked c) () es = some (m, ()) ∧ HasReceipt m := by
  cases es with
  | nil => simp at enough
  | cons resume es =>
    cases es with
    | nil => simp at enough
    | cons release es => simpa only [Language.run,resumed g c stop,discharged,Option.bind_some] using stays_released g c.regs es

private theorem releases_after (g : Graph 2 n) (c : Config 2 n) (k : Nat)
    (stop : (after g c k).pc = none) (es : List (Language.Turn Bool)) (enough : k+2 ≤ es.length) :
    ∃ m, Language.run System.runtime (Language.erase (program g)) (parked c) () es = some (m, ()) ∧ HasReceipt m := by
  induction k generalizing c es with
  | zero => exact once_stopped g c stop es enough
  | succ k ih =>
    by_cases done_ : c.pc = none
    · exact once_stopped g c done_ es (by omega)
    · cases es with
      | nil => simp at enough
      | cons e tail =>
        simp only [Language.run,parked_step g c done_,Option.bind_some]
        apply ih (tick g c) stop tail
        simp only [List.length_cons] at enough
        omega

private theorem parked_forever (g : Graph 2 n) (c : Config 2 n) (running : ∀ k, (after g c k).pc ≠ none)
    (es : List (Language.Turn Bool)) :
    Language.run System.runtime (Language.erase (program g)) (parked c) () es =
      some (parked (after g c es.length), ()) := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
    simp only [Language.run,parked_step g c (running 0),Option.bind_some,List.length_cons,after]
    exact ih (tick g c) (fun k => running (k+1))

/-- Once the first allocation succeeds, a halting source machine produces
    a fixed horizon by which *every* schedule records the actual release. -/
theorem release_by (p : CM2.Program) (s : CM2.State) (h : CM2.Halts p s) :
    ∃ N, ∀ es : List (Language.Turn Bool), N ≤ es.length → ∃ m,
      Language.run System.runtime (Language.erase (program (graph p s))) (start s.regs) () (grant :: es) =
        some (m, ()) ∧ HasReceipt m := by
  obtain ⟨k, h⟩ := h
  refine ⟨k+3, ?_⟩
  intro es enough
  cases es with
  | nil => simp at enough
  | cons e es =>
    simp only [Language.run, allocate, enter _ _ (0 : Fin (p.length+1)) rfl e, Option.bind_some]
    exact releases_after (graph p s) (initialConfig s p.length) k ((source_halt p s k).mp h) es
      (by simp only [List.length_cons] at enough; omega)

/-- On a nonhalting computation the allocation stays reachable in the
    suspended caller at every finite prefix, with no release receipt. -/
theorem held_forever (p : CM2.Program) (s : CM2.State) (h : ¬CM2.Halts p s) (es : List (Language.Turn Bool)) :
    ∃ m, Language.run System.runtime (Language.erase (program (graph p s))) (start s.regs) () (grant :: es) =
      some (m, ()) ∧ owner ∈ System.allRows m ∧ ¬HasReceipt m := by
  simp only [Language.run, allocate, Option.bind_some]
  cases es with
  | nil => exact ⟨_,rfl,by simp [acquired,System.allRows],noReceipt _⟩
  | cons e es =>
    have live (k : Nat) : (after (graph p s) (initialConfig s p.length) k).pc ≠ none :=
      fun halted => h ⟨k,(source_halt p s k).mpr halted⟩
    simp only [Language.run, enter _ _ (0 : Fin (p.length+1)) rfl e, Option.bind_some]
    change ∃ m, Language.run System.runtime _ (parked (initialConfig s p.length)) () es = some (m, ()) ∧ _
    rw [parked_forever _ (initialConfig s p.length) live]
    exact ⟨_,rfl,by simp [parked_rows],by simpa [HasReceipt,parked_rows] using noReceipt _⟩

def EventuallyReleases (code : SystemCounters.Program) (input : State) : Prop :=
  ∃ es m, Language.run System.runtime (Language.erase code) input () (grant :: es) = some (m, ()) ∧ HasReceipt m

theorem release_iff_halting (p : CM2.Program) (s : CM2.State) :
    EventuallyReleases (program (graph p s)) (start s.regs) ↔ CM2.Halts p s := by
  constructor
  · rintro ⟨es,m,raw,receipt⟩
    apply Classical.byContradiction
    intro nonhalting
    obtain ⟨_,held,_,never⟩ := held_forever p s nonhalting es
    cases held.symm.trans raw
    exact never receipt
  · intro halts
    obtain ⟨N,horizon⟩ := release_by p s halts
    let es := List.replicate N grant
    exact ⟨es,horizon es (by simp [es])⟩

/-- An exact executable decision for eventual release of an acquired owner
    on all accepted clients would decide two-counter halting. -/
theorem checker_decides_halting (check : SystemCounters.Program → State → Bool)
    (exact_ : ∀ prog input, Language.check System.rules prog = true →
      (check prog input = true ↔ EventuallyReleases prog input)) (p : CM2.Program) (s : CM2.State) :
    check (program (graph p s)) (start s.regs) = true ↔ CM2.Halts p s :=
  (exact_ _ _ (accepted _)).trans (release_iff_halting p s)

end Vive.ReleaseLimit
