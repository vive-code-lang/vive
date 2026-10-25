import Colang.Universality

/-!
For a stack of identical unit cells, the contents are determined by the
length. A bounded instance can use one unsigned machine word per register
and still report a failed push at the same capacity. The common interpreter
executes the word comparisons, increments and decrements directly.
-/
namespace Colang.Universality.Words

abbrev Registers (r : Nat) := Fin r → UInt64

def pack (xs : Stacks r) : Registers r := fun i => UInt64.ofNat (xs i).length

def invokeWord (cap : UInt64) : StackOp r → Registers r → Option (Bool × Registers r)
  | .push i, x => if x i < cap then some (true, put x i (x i + 1)) else some (false, x)
  | .pop i, x => if x i = 0 then some (false, x) else some (true, put x i (x i - 1))
  | .peek slot, x => do
    if h : slot < r then
      if x ⟨slot, h⟩ ≠ 0 then return (true, x) else none
    else none

private theorem length_fits {xs : Stacks r} {cap : UInt64} (ok : InBudget (some cap.toNat) xs)
    (i : Fin r) : (pack xs i).toNat = (xs i).length := by
  simp [pack, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (ok i) cap.toNat_lt)]

private theorem pack_put (xs : Stacks r) (i : Fin r) (tail : List Unit) :
    pack (put xs i tail) = put (pack xs) i (UInt64.ofNat tail.length) := by
  funext j
  by_cases e : j = i <;> simp_all [pack, put]

private theorem empty_iff {xs : Stacks r} {cap : UInt64} (fit : InBudget (some cap.toNat) xs)
    (i : Fin r) : pack xs i = 0 ↔ xs i = [] := by
  constructor
  · intro e
    apply List.length_eq_zero_iff.mp
    rw [← length_fits fit i, e]
    rfl
  · intro e
    simp [pack, e]

/-- The representation preserves both the branch and the new registers,
including a rejected push at capacity and a bad raw read. -/
theorem invoke_refines (cap : UInt64) (op : StackOp r) (xs : Stacks r)
    (fit : InBudget (some cap.toNat) xs) :
    invokeWord cap op (pack xs) =
      (invoke (some cap.toNat) op xs).map (fun (b, ys) => (b, pack ys)) := by
  cases op with
  | push i =>
    have less : pack xs i < cap ↔ (xs i).length < cap.toNat := by
      rw [UInt64.lt_iff_toNat_lt, length_fits fit i]
    by_cases room : (xs i).length < cap.toNat
    · rw [invokeWord, if_pos (less.mpr room)]
      simp [invoke, room, pack_put, pack]
    · simp [invokeWord, invoke, less, room]
  | pop i =>
    cases h : xs i with
    | nil => simp [invoke, invokeWord, (empty_iff fit i).mpr h, h]
    | cons u ys =>
      have nonzero : pack xs i ≠ 0 := by intro e; have := (empty_iff fit i).mp e; simp [h] at this
      rw [invokeWord, if_neg nonzero]
      simp [invoke, h, pack_put, pack, UInt64.add_sub_cancel]
  | peek slot =>
    by_cases h : slot < r
    · cases ht : xs ⟨slot,h⟩ <;> simp [invokeWord, invoke, h, empty_iff fit _, ht]
    · simp [invokeWord, invoke, h]

def wordRuntime (cap : UInt64) : Language.Runtime (Registers r) (StackOp r) Empty Unit Unit where
  prim op xs _ _ := (invokeWord cap op xs).map fun (out, ys) => .next out ys ()
  split := nofun
  join := nofun

def packState : State r → Language.Machine (Registers r) Empty
  | .active f pc xs => .active f pc (pack xs)
  | .returned b xs => .returned b (pack xs)
  | .calling _ _ _ k _ _ | .joining _ _ _ k _ _ => nomatch k

private theorem active_step (cap : UInt64) (image : Language.Image (StackOp r) Empty)
    (f pc : Nat) (xs : Stacks r) (fit : InBudget (some cap.toNat) xs) (turn : Language.Turn Unit) :
    Language.step (wordRuntime cap) image turn (.active f pc (pack xs)) () =
      (Language.step (runtime (some cap.toNat)) image turn (.active f pc xs) ()).map
        (fun (s, g) => (packState s, g)) := by
  cases h : Language.fetch image f pc with
  | none => simp [Language.step, h]
  | some op =>
    simp only [Language.step, h, Option.bind_some]
    cases op with
    | prim cmd yes no =>
      cases out : invoke (some cap.toNat) cmd xs with
      | none => simp [Language.dispatch, runtime, wordRuntime, invoke_refines cap cmd xs fit, out]
      | some pair =>
        obtain ⟨b, ys⟩ := pair
        simp [Language.dispatch, runtime, wordRuntime, invoke_refines cap cmd xs fit, out, packState]
    | call k | fork k => cases k
    | jump | branch | ret | tail => rfl

/-- A trace fits even if it runs arbitrarily long at a full counter, as long
    as its increments, decrements and other branches stay within capacity. -/
theorem word_trace_exact (g : Graph r n) (c : Config r n) (turns : List (Language.Turn Unit))
    (cap : UInt64) (fit : PrefixFits g c turns.length cap.toNat) :
    Language.run (wordRuntime cap) (Language.erase (compile g)) (packState (encode c)) () turns =
      some (packState (encode (after g c turns.length)), ()) := by
  induction turns generalizing c with
  | nil => rfl
  | cons e es ih =>
    have next (i : Fin r) : (tick g c).regs i ≤ cap.toNat := fit 1 (by simp) i
    have budget : InBudget (some cap.toNat) (encodeRegs c.regs) := fun i =>
      by simpa using fit 0 (Nat.zero_le _) i
    have commutes :
        Language.step (wordRuntime cap) (Language.erase (compile g)) e (packState (encode c)) () =
          (Language.step (runtime (some cap.toNat)) (Language.erase (compile g)) e (encode c) ()).map
            (fun (s, g) => (packState s, g)) := by
      cases h : c.pc <;> simp only [encode, h, packState]
      · rfl
      · exact active_step cap _ _ _ _ budget e
    rw [tick_fits g c cap.toNat e next] at commutes
    rw [Language.run, commutes]
    apply ih
    intro k hk i
    exact fit (k+1) (by simpa using hk) i

theorem bounded_word_trace (g : Graph r n) (c : Config r n) (turns : List (Language.Turn Unit))
    (cap : UInt64) (room : ∀ i, c.regs i + turns.length ≤ cap.toNat) :
    Language.run (wordRuntime cap) (Language.erase (compile g)) (packState (encode c)) () turns =
      some (packState (encode (after g c turns.length)), ()) :=
  word_trace_exact g c turns cap (fits_of_room g c turns.length cap.toNat room)

end Colang.Universality.Words
