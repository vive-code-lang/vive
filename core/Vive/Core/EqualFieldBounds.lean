import Vive.Core.Optimize.EqualFields
import Vive.Core.CopyBytes.Access
import Vive.Core.Reference.Machine

namespace Vive.Core.EqualFields
open Reference Reference.Machine
open ByteScan (stepLimit)

/-- Executing the two selected reads preserves memory and the caller stack.
    Both original destination slots hold their corresponding field at compare. -/
theorem Reads.exec_reads (r : Reads proc pc) (program : Checked) (stack : List Continuation)
    (left : readByteView s r.left = .ok l) (right : readByteView s r.right = .ok v)
    (index : readArg s (.reg r.index) = .ok i)
    (lroom : i.toNat + 1 ≤ l.length) (rroom : i.toNat + 1 ≤ v.length) :
    exec program policy (2+fuel) ⟨proc,pc,s⟩ stack m =
      exec program policy fuel ⟨proc,r.compare,
        (s.set! r.a (some (.word (l.wordAt m i.toNat .u8)))).set! r.b
          (some (.word (v.wordAt m i.toNat .u8)))⟩ stack m := by
  let first := s.set! r.a (some (.word (l.wordAt m i.toNat .u8)))
  have right' : readByteView first r.right = .ok v := by
    simpa [first,readByteView,liveAt,Array.set!_eq_setIfInBounds,r.rightStable] using right
  have index' : readArg first (.reg r.index) = .ok i := by
    simpa [first,readArg,liveAt,Array.set!_eq_setIfInBounds,r.indexStable] using index
  have step₁ := run_field (policy := policy) (dst := r.a) (m := m) (layout := .u8) left index lroom
  have step₂ := run_field (policy := policy) (dst := r.b) (m := m) (layout := .u8) right' index' rroom
  have a : advance program policy ⟨proc,pc,s⟩ stack m =
      .ok (.next ⟨proc,r.next,first⟩ stack m) := by
    simp [advance,r.first,step₁,first,bind,pure,Except.bind,Except.pure]
  have b : advance program policy ⟨proc,r.next,first⟩ stack m =
      .ok (.next ⟨proc,r.compare,first.set! r.b (some (.word (v.wordAt m i.toNat .u8)))⟩ stack m) := by
    simp [advance,r.second,step₂,bind,pure,Except.bind,Except.pure]
  rw [Nat.add_comm 2 fuel]
  simp only [exec,a,b,bind,Except.bind]
  rfl

private theorem Pair.words (pair : Pair x y a b) (left : readArg s (.reg a) = .ok w)
    (right : readArg s (.reg b) = .ok w) :
    readArg s (.reg x) = .ok w ∧ readArg s (.reg y) = .ok w := by
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨left,right⟩
  · exact ⟨right,left⟩

def Test.steps : Test p pc a b finish → Nat
  | .equal .. => 1
  | .ordered .. => 2

/-- Either source spelling reaches the increment when the two loaded words agree. -/
theorem Test.exec_equal (t : Test proc pc a b finish) (left : readArg s (.reg a) = .ok w)
    (right : readArg s (.reg b) = .ok w) :
    exec program policy (t.steps+fuel) ⟨proc,pc,s⟩ stack m =
      exec program policy fuel ⟨proc,finish,s⟩ stack m := by
  cases t with
  | equal x y other pair hit =>
    obtain ⟨rx,ry⟩ := pair.words left right
    have one : advance program policy ⟨proc,pc,s⟩ stack m =
        .ok (.next ⟨proc,finish,s⟩ stack m) := by
      simp [advance,hit,runOp,rx,ry,IR.Cmp.eval,bind,pure,Except.bind,Except.pure]
    simp only [steps,Nat.add_comm 1 fuel,exec,one,bind,Except.bind]
  | ordered x y less next greater pair first second =>
    obtain ⟨rx,ry⟩ := pair.words left right
    have one : advance program policy ⟨proc,pc,s⟩ stack m =
        .ok (.next ⟨proc,next,s⟩ stack m) := by
      simp [advance,first,runOp,rx,ry,IR.Cmp.eval,bind,pure,Except.bind,Except.pure]
    have two : advance program policy ⟨proc,next,s⟩ stack m =
        .ok (.next ⟨proc,finish,s⟩ stack m) := by
      simp [advance,second,runOp,rx,ry,IR.Cmp.eval,bind,pure,Except.bind,Except.pure]
    simp only [steps,Nat.add_comm 2 fuel,exec,one,two,bind,Except.bind]

def Latch.checkSteps (l : Latch proc pc r) : Nat := if l.gate = l.inc then 0 else 1

private theorem Latch.exec_check (l : Latch proc pc r) (cursor : readArg s (.reg r.index) = .ok i)
    (pass : l.gate ≠ l.inc → i ≤ stepLimit) :
    exec program policy (l.checkSteps+fuel) ⟨proc,l.gate,s⟩ stack m =
      exec program policy fuel ⟨proc,l.inc,s⟩ stack m := by
  by_cases direct : l.gate = l.inc
  · simp [checkSteps,direct]
  obtain ⟨_,hit⟩ := l.check.resolve_left direct
  have step : advance program policy ⟨proc,l.gate,s⟩ stack m = .ok (.next ⟨proc,l.inc,s⟩ stack m) := by
    have literal : readArg s (.lit stepLimit) = .ok stepLimit := rfl
    simp [advance,hit,runOp,cursor,literal,IR.Cmp.eval,pass direct,bind,pure,Except.bind,Except.pure]
  simp only [checkSteps,if_neg direct,Nat.add_comm 1 fuel,exec,step,bind,Except.bind]

/-- The source increment and jump take the same stack and memory to the header. -/
theorem Latch.exec_bump (l : Latch proc pc r) (cursor : readArg s (.reg r.index) = .ok i) :
    exec program policy (2+fuel) ⟨proc,l.inc,s⟩ stack m =
      exec program policy fuel ⟨proc,l.head,s.set! r.index (some (.word (i+1)))⟩ stack m := by
  let after := s.set! r.index (some (.word (i+1)))
  have literal : readArg s (.lit 1) = .ok 1 := rfl
  have bumped : runOp policy s m (.bin .add r.index (.reg r.index) (.lit 1)) =
      .ok ⟨true,after,m⟩ := by
    simp only [runOp,cursor,literal,IR.Bin.eval,bind,pure,Except.bind,Except.pure,after]
  have one : advance program policy ⟨proc,l.inc,s⟩ stack m =
      .ok (.next ⟨proc,l.back,after⟩ stack m) := by
    simp [advance,l.bump,bumped,bind,pure,Except.bind,Except.pure]
  have two : advance program policy ⟨proc,l.back,after⟩ stack m =
      .ok (.next ⟨proc,l.head,after⟩ stack m) := by
    simp [advance,l.jump,bind,pure,Except.bind,Except.pure]
  rw [Nat.add_comm 2 fuel]
  simp only [exec,one,two,bind,Except.bind]
  rfl

/-- One original body iteration on equal bytes. The continuation receives
    both source words, the incremented index, and the original stack and memory. -/
theorem Latch.exec_body (l : Latch proc pc r) (inside : r.a < s.size ∧ r.b < s.size)
    (left : readByteView s r.left = .ok a) (right : readByteView s r.right = .ok b)
    (index : readArg s (.reg r.index) = .ok i)
    (lroom : i.toNat + 1 ≤ a.length) (rroom : i.toNat + 1 ≤ b.length)
    (equal : a.wordAt m i.toNat .u8 = b.wordAt m i.toNat .u8) (pass : l.gate ≠ l.inc → i ≤ stepLimit) :
    exec program policy (2+(l.onEqual.steps+(l.checkSteps+(2+fuel)))) ⟨proc,pc,s⟩ stack m =
      exec program policy fuel ⟨proc,l.head,
        ((s.set! r.a (some (.word (a.wordAt m i.toNat .u8)))).set! r.b
          (some (.word (b.wordAt m i.toNat .u8)))).set! r.index (some (.word (i+1)))⟩ stack m := by
  let first := s.set! r.a (some (.word (a.wordAt m i.toNat .u8)))
  let both := first.set! r.b (some (.word (b.wordAt m i.toNat .u8)))
  obtain ⟨ab,bi⟩ := l.readsDisjoint
  have dest : r.b < first.size := by simpa [first,Array.set!_eq_setIfInBounds] using inside.2
  have ra : readArg both (.reg r.a) = .ok (a.wordAt m i.toNat .u8) := by
    simp [both,first,readArg,liveAt,Array.set!_eq_setIfInBounds,Ne.symm ab,
      Array.getElem?_setIfInBounds_self_of_lt inside.1,bind,pure,Except.bind,Except.pure]
  have rb : readArg both (.reg r.b) = .ok (a.wordAt m i.toNat .u8) := by
    simp [both,readArg,liveAt,Array.set!_eq_setIfInBounds,equal,
      Array.getElem?_setIfInBounds_self_of_lt dest,bind,pure,Except.bind,Except.pure]
  have ri : readArg both (.reg r.index) = .ok i := by
    simpa [both,first,readArg,liveAt,Array.set!_eq_setIfInBounds,r.indexStable,bi] using index
  rw [r.exec_reads program stack left right index lroom rroom]
  change exec program policy (l.onEqual.steps+(l.checkSteps+(2+fuel))) ⟨proc,r.compare,both⟩ stack m = _
  rw [l.onEqual.exec_equal ra rb,l.exec_check ri pass,l.exec_bump ri]

def Header.steps (h : Header p head body index bound) : Nat := if h.mid = body then 1 else 2

private theorem Guard.next (g : Guard proc pc index cap body)
    (cursor : readArg s (.reg index) = .ok i) (limit : readArg s cap = .ok top) (below : i < top) :
    advance program policy ⟨proc,pc,s⟩ stack m = .ok (.next ⟨proc,body,s⟩ stack m) := by
  cases g with
  | below other hit =>
    simp [advance,hit,runOp,cursor,limit,IR.Cmp.eval,below,bind,pure,Except.bind,Except.pure]
  | reversed other hit =>
    have above : ¬ top ≤ i := mt UInt64.le_iff_toNat_le.mp (Nat.not_le_of_gt (UInt64.lt_iff_toNat_lt.mp below))
    simp [advance,hit,runOp,cursor,limit,IR.Cmp.eval,above,bind,pure,Except.bind,Except.pure]
  | unlessEqual other hit =>
    simp [advance,hit,runOp,cursor,limit,IR.Cmp.eval,UInt64.ne_of_lt below,bind,pure,Except.bind,Except.pure]

/-- Every certified header reaches the original reads below its bounds.
    Both guards leave the original slots untouched. -/
private theorem Header.exec_enter (h : Header proc head body index bound)
    (cursor : readArg s (.reg index) = .ok i)
    (room : ∀ cap ∈ bound.limits, ∃ top, readArg s cap = .ok top ∧ i < top) :
    exec program policy (h.steps+fuel) ⟨proc,head,s⟩ stack m =
      exec program policy fuel ⟨proc,body,s⟩ stack m := by
  obtain ⟨cap,other⟩ := bound
  obtain ⟨mid,first,follow⟩ := h
  obtain ⟨u,uv,earlier⟩ := room cap (by simp [Bound.limits])
  have step₁ := first.next (program := program) (policy := policy) (stack := stack) (m := m) cursor uv earlier
  by_cases direct : mid = body
  · subst mid
    simp only [steps,↓reduceIte,Nat.add_comm 1 fuel,exec,step₁,bind,Except.bind]
  have step₂ : advance program policy ⟨proc,mid,s⟩ stack m = .ok (.next ⟨proc,body,s⟩ stack m) := by
    cases other with
    | none =>
      cases follow with
      | stay => contradiction
      | jump hit => simp [advance,hit,bind,pure,Except.bind,Except.pure]
    | some b =>
      obtain ⟨v,vv,later⟩ := room b (by simp [Bound.limits])
      obtain ⟨second⟩ := follow
      exact second.next cursor vv later
  simp only [steps,if_neg direct,Nat.add_comm 2 fuel,exec,step₁,step₂,bind,Except.bind]

/-- The loop can write only the two read destinations and the cursor. -/
private structure Keeps (written : List Nat) (before after : Slots) : Prop where
  size : after.size = before.size
  same : ∀ k ∉ written, after[k]? = before[k]?

private theorem Keeps.refl (written : List Nat) (s : Slots) : Keeps written s s :=
  ⟨rfl,fun _ _ => rfl⟩

private theorem Keeps.trans (h : Keeps written s t) (next : Keeps written t u) : Keeps written s u :=
  ⟨next.size.trans h.size,fun k outside => (next.same k outside).trans (h.same k outside)⟩

private theorem Keeps.write (h : Keeps written s t) (member : k ∈ written) (v : UInt64) :
    Keeps written s (t.set! k (some (.word v))) := by
  refine ⟨by simpa [Array.set!_eq_setIfInBounds] using h.size,?_⟩
  intro j outside
  have apart : k ≠ j := fun same => outside (same ▸ member)
  simpa [Array.set!_eq_setIfInBounds,apart] using h.same j outside

/-- Recorded descriptors and bounds stay live when a loop iteration writes its locals. -/
private structure Inputs (l : Latch proc pc r) (s : Slots) (a b : ByteView)
    (i : UInt64) (caps : Arg → UInt64) : Prop where
  left : readByteView s r.left = .ok a
  right : readByteView s r.right = .ok b
  index : readArg s (.reg r.index) = .ok i
  limits : ∀ cap ∈ l.bound.limits, readArg s cap = .ok (caps cap)
  present : ∀ k ∈ r.written, k < s.size

private theorem Inputs.keep {r : Reads proc pc} {l : Latch proc pc r} (h : Inputs l s a b i caps)
    (kept : Keeps (r.written) s t)
    (cursor : readArg t (.reg r.index) = .ok j) : Inputs l t a b j caps := by
  have left : r.left ∉ r.written := fun mem => (l.keepsViews mem).1 rfl
  have right : r.right ∉ r.written := fun mem => (l.keepsViews mem).2 rfl
  refine ⟨?_,?_,cursor,?_,fun k hk => by rw [kept.size]; exact h.present k hk⟩
  · simpa [readByteView,liveAt,kept.same _ left] using h.left
  · simpa [readByteView,liveAt,kept.same _ right] using h.right
  · intro cap member
    cases cap with
    | lit v => exact h.limits (.lit v) member
    | reg k =>
      have away : k ∉ r.written := fun w => l.keepsLimit w member rfl
      simpa [readArg,liveAt,kept.same _ away] using h.limits (.reg k) member

private def Reads.loaded (r : Reads proc pc) (s : Slots) (a b : ByteView) (i : UInt64) (m : Memory) : Slots :=
  (s.set! r.a (some (.word (a.wordAt m i.toNat .u8)))).set! r.b
    (some (.word (b.wordAt m i.toNat .u8)))

private def Reads.after (r : Reads proc pc) (s : Slots) (a b : ByteView) (i : UInt64) (m : Memory) : Slots :=
  (r.loaded s a b i m).set! r.index (some (.word (i+1)))

private theorem Reads.locals (r : Reads proc pc) :
    r.index ∈ r.written ∧ r.a ∈ r.written ∧ r.b ∈ r.written := by
  simp [Reads.written]

private theorem Reads.loaded_keeps (r : Reads proc pc) (s : Slots) (a b : ByteView)
    (i : UInt64) (m : Memory) : Keeps (r.written) s (r.loaded s a b i m) :=
  ((Keeps.refl _ s).write r.locals.2.1 (a.wordAt m i.toNat .u8)).write r.locals.2.2
    (b.wordAt m i.toNat .u8)

private theorem Inputs.after {r : Reads proc pc} {l : Latch proc pc r} (h : Inputs l s a b i caps) (m : Memory) :
    Inputs l (r.after s a b i m) a b (i+1) caps := by
  have ix := r.locals.1
  have pair := r.loaded_keeps s a b i m
  have ixSize : r.index < (r.loaded s a b i m).size := by rw [pair.size]; exact h.present _ ix
  apply h.keep (pair.write ix (i+1))
  simp [Reads.after,readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt ixSize,
    bind,pure,Except.bind,Except.pure]

/-- Number of Core machine steps in one equal-byte lap, including the backedge. -/
def Latch.steps (l : Latch proc pc r) := l.header.steps + (2 + (l.onEqual.steps + (l.checkSteps + 2)))

/-- A full source lap. Both header forms reach the checked body with the
    same view descriptors and bounds. Only the loop's declared locals change. -/
private theorem Latch.exec_lap (l : Latch proc pc r) (h : Inputs l s a b i caps)
    (below : ∀ cap ∈ l.bound.limits, i < caps cap)
    (left : i.toNat+1 ≤ a.length) (right : i.toNat+1 ≤ b.length)
    (equal : a.wordAt m i.toNat .u8 = b.wordAt m i.toNat .u8) :
    exec program policy (l.steps+fuel) ⟨proc,l.head,s⟩ stack m =
      exec program policy fuel ⟨proc,l.head,r.after s a b i m⟩ stack m := by
  obtain ⟨_,aa,bb⟩ := r.locals
  simp only [Latch.steps,Nat.add_assoc]
  rw [l.header.exec_enter h.index (fun cap mem => ⟨caps cap,h.limits cap mem,below cap mem⟩)]
  apply l.exec_body ⟨h.present _ aa,h.present _ bb⟩ h.left h.right h.index left right equal
  intro _
  have lt_ := UInt64.lt_iff_toNat_lt.mp (below l.bound.first (by simp [Bound.limits]))
  have := (caps l.bound.first).toNat_lt
  apply UInt64.le_iff_toNat_le.mpr
  change i.toNat ≤ 2^64-2
  omega

private def Latch.walk (l : Latch proc pc r) (a b : ByteView) (m : Memory)
    (s : Slots) (first n : Nat) : Slots :=
  match n with
  | 0 => s
  | n+1 => l.walk a b m (r.after s a b first.toUInt64 m) (first+1) n

/-- Every skipped equal byte executes one actual source lap. The input views
    and limits survive, the cursor advances by the full length, and every slot
    outside the certified write set stays fixed across arbitrary fuel/stack. -/
private theorem Latch.exec_walk (l : Latch proc pc r) (first n : Nat)
    (h : Inputs l s a b first.toUInt64 caps) (fits : first+n < UInt64.size)
    (room : ∀ cap ∈ l.bound.limits, first+n ≤ (caps cap).toNat)
    (left : first+n ≤ a.length) (right : first+n ≤ b.length)
    (equal : ∀ k < n, a.wordAt m (first+k) .u8 = b.wordAt m (first+k) .u8) :
    Inputs l (l.walk a b m s first n) a b (first+n).toUInt64 caps ∧
    Keeps (r.written) s (l.walk a b m s first n) ∧
    exec program policy (n*l.steps+fuel) ⟨proc,l.head,s⟩ stack m =
      exec program policy fuel ⟨proc,l.head,l.walk a b m s first n⟩ stack m := by
  induction n generalizing first s with
  | zero => simpa [walk] using And.intro h (And.intro (Keeps.refl _ s) (Eq.refl (exec program policy fuel ⟨proc,l.head,s⟩ stack m)))
  | succ n ih =>
    have representable : first < UInt64.size := by omega
    have encode : first.toUInt64.toNat = first := by
      rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt representable]
    have nextWord : first.toUInt64 + 1 = (first+1).toUInt64 := by
      simp only [UInt64.ofNat_add]; rfl
    have cutoff : first+1+n = first+(n+1) := by omega
    let next := r.after s a b first.toUInt64 m
    have nextInput : Inputs l next a b (first+1).toUInt64 caps := by
      simpa only [nextWord] using h.after m
    have rest := ih (s := next) (first+1) nextInput (by rwa [cutoff])
      (fun cap inside => by rw [cutoff]; exact room cap inside)
      (by rwa [cutoff]) (by rwa [cutoff])
      (fun k inside => by
        have atNext := equal (k+1) (by omega)
        simpa only [show first+1+k = first+(k+1) by omega] using atNext)
    have prior := (r.loaded_keeps s a b first.toUInt64 m).write r.locals.1 (first.toUInt64+1)
    have earlier : ∀ cap ∈ l.bound.limits, first.toUInt64 < caps cap := by
      intro cap inside
      apply UInt64.lt_iff_toNat_lt.mpr
      have := room cap inside
      rw [encode]; omega
    have lap := l.exec_lap (program := program) (policy := policy) (stack := stack)
      (fuel := n*l.steps+fuel) h earlier (by rw [encode]; omega) (by rw [encode]; omega)
      (by simpa only [encode,Nat.add_zero] using equal 0 (by omega))
    have count : (n+1)*l.steps+fuel = l.steps+(n*l.steps+fuel) := by rw [Nat.succ_mul]; omega
    refine ⟨by simpa only [cutoff,walk,next] using rest.1,prior.trans rest.2.1,?_⟩
    rw [count,lap]
    exact rest.2.2

private theorem Latch.exec_reads_at_head (l : Latch proc pc r) (h : Inputs l s a b i caps)
    (below : ∀ cap ∈ l.bound.limits, i < caps cap)
    (left : i.toNat+1 ≤ a.length) (right : i.toNat+1 ≤ b.length) :
    exec program policy ((l.header.steps+2)+fuel) ⟨proc,l.head,s⟩ stack m =
      exec program policy fuel ⟨proc,r.compare,r.loaded s a b i m⟩ stack m := by
  rw [Nat.add_assoc,l.header.exec_enter h.index
    (fun cap mem => ⟨caps cap,h.limits cap mem,below cap mem⟩)]
  exact r.exec_reads program stack h.left h.right h.index left right

private theorem Inputs.loaded_cell {r : Reads proc pc} {l : Latch proc pc r}
    (h : Inputs l s a b i caps) (m : Memory) (k : Nat) :
    (r.loaded s a b i m)[k]? =
      if r.b = k then some (some (.word (b.wordAt m i.toNat .u8)))
      else if r.a = k then some (some (.word (a.wordAt m i.toNat .u8)))
      else s[k]? := by
  have ha := h.present r.a r.locals.2.1
  have hb := h.present r.b r.locals.2.2
  simp only [Reads.loaded,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,
    Array.size_setIfInBounds,if_pos ha,if_pos hb]

/-- Equality of the formal slots restored to a caller or read at a public return. -/
structure SameFormals (n : Nat) (s t : Slots) : Prop where
  size : s.size = t.size
  cell : ∀ k < n, s[k]? = t[k]?

private theorem SameFormals.write (h : SameFormals n s t) (k : Nat) (v : Option Value) :
    SameFormals n (s.set! k v) (t.set! k v) := by
  refine ⟨by simpa only [Array.set!_eq_setIfInBounds,Array.size_setIfInBounds] using h.size,?_⟩
  intro j below
  simp only [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,h.size,h.cell j below]

private def LiteralExit.pc : LiteralExit p first → Nat
  | .ret (pc := pc) _ => pc
  | .jump _ rest | .set _ rest => rest.pc

private def LiteralExit.ok : LiteralExit p first → Bool
  | .ret (ok := ok) _ => ok
  | .jump _ rest | .set _ rest => rest.ok

/-- Number of literal assignments and jumps before the final return. -/
def LiteralExit.steps : LiteralExit p first → Nat
  | .ret .. => 0
  | .jump _ rest | .set _ rest => 1 + rest.steps

private def LiteralExit.slots (e : LiteralExit p first) (s : Slots) : Slots :=
  match e with
  | .ret _ => s
  | .jump _ rest => rest.slots s
  | .set (dst := dst) (word := word) _ rest => rest.slots (s.set! dst (some (.word word)))

private theorem LiteralExit.ret_at (e : LiteralExit p first) :
    p.code[e.pc]? = some (.ret e.ok) := by
  induction e with
  | ret hit => exact hit
  | jump _ _ ih | set _ _ ih => exact ih

private theorem LiteralExit.exec_to_return (e : LiteralExit proc first) (s : Slots) :
    exec program policy (e.steps + fuel) ⟨proc,first,s⟩ stack m =
      exec program policy fuel ⟨proc,e.pc,e.slots s⟩ stack m := by
  induction e generalizing s with
  | ret _ => simp [LiteralExit.steps,LiteralExit.pc,LiteralExit.slots]
  | @jump pc next hit rest ih =>
    have go : advance program policy ⟨proc,pc,s⟩ stack m = .ok (.next ⟨proc,next,s⟩ stack m) := by
      simp [advance,hit,pure,Except.pure]
    rw [LiteralExit.steps,Nat.add_assoc,Nat.add_comm 1 (rest.steps+fuel)]
    simpa only [exec,go,bind,Except.bind,LiteralExit.pc,LiteralExit.slots] using ih s
  | @set pc next dst word no hit rest ih =>
    let t := s.set! dst (some (.word word))
    have write : runOp policy s m (.set dst (.lit word)) = .ok ⟨true,t,m⟩ := rfl
    have go : advance program policy ⟨proc,pc,s⟩ stack m = .ok (.next ⟨proc,next,t⟩ stack m) := by
      simp [advance,hit,write,bind,pure,Except.bind,Except.pure]
    rw [LiteralExit.steps,Nat.add_assoc,Nat.add_comm 1 (rest.steps+fuel)]
    simpa only [exec,go,bind,Except.bind,LiteralExit.pc,LiteralExit.slots,t] using ih t

private theorem LiteralExit.same_formals (e : LiteralExit proc first) (h : SameFormals n s t) :
    SameFormals n (e.slots s) (e.slots t) := by
  induction e generalizing s t with
  | ret _ => exact h
  | jump _ _ ih => exact ih h
  | @set _ _ dst word _ _ _ ih => exact ih (h.write dst (some (.word word)))

/-- A literal mismatch exit returns the same status, formal words and memory
    from any two frames that agree on their formal slots. Scratch locals can
    still differ in the interpreter's diagnostic frame. -/
theorem LiteralExit.host_return (e : LiteralExit proc first) (h : SameFormals proc.decl.args.length s t) :
    ∃ ok afterS afterT,
      exec program policy (e.steps+1) ⟨proc,first,s⟩ [] m = .ok (.returned ok afterS,m) ∧
      exec program policy (e.steps+1) ⟨proc,first,t⟩ [] m = .ok (.returned ok afterT,m) ∧
      SameFormals proc.decl.args.length afterS afterT := by
  refine ⟨e.ok,e.slots s,e.slots t,?_,?_,e.same_formals h⟩
  · rw [e.exec_to_return]; simp [exec,advance,e.ret_at,bind,pure,Except.bind,Except.pure]
  · rw [e.exec_to_return]; simp [exec,advance,e.ret_at,bind,pure,Except.bind,Except.pure]

private theorem SameFormals.parents (h : SameFormals n s t) (parents : List (Nat × ByteView)) :
    SameFormals n (restoreParents parents s) (restoreParents parents t) := by
  induction parents generalizing s t with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨i,v⟩ := x
    exact ih (h.write i (some (.byteView v)))

private theorem SameFormals.read (h : SameFormals n s t) (below : i < n) : s[i]! = t[i]! := by
  by_cases live : i < s.size
  · have other : i < t.size := by rwa [← h.size]
    rw [getElem!_pos s i live,getElem!_pos t i other]
    simpa only [getElem?_pos s i live,getElem?_pos t i other,Option.some.injEq] using h.cell i below
  · have other : ¬ i < t.size := by rwa [← h.size]
    rw [getElem!_neg s i live,getElem!_neg t i other]

private theorem SameFormals.restore (h : SameFormals n s t) (saved : Slots) (args : List Nat)
    (arity : args.length ≤ n) : restoreArgs saved args s = restoreArgs saved args t := by
  have fold (pairs : List (Nat × Nat)) (within : ∀ a ∈ pairs, a.2 < n) (before : Slots) :
      pairs.foldl (fun (u : Slots) a => u.set! a.1 s[a.2]!) before =
        pairs.foldl (fun (u : Slots) a => u.set! a.1 t[a.2]!) before := by
    induction pairs generalizing before with
    | nil => rfl
    | cons a xs ih =>
      rw [List.foldl_cons,List.foldl_cons,h.read (within a (by simp))]
      exact ih (fun x hx => within x (by simp [hx])) _
  exact fold args.zipIdx (fun x hx => Nat.lt_of_lt_of_le (List.snd_lt_add_of_mem_zipIdx hx)
    (by simpa using arity)) saved

/-- Returning through a real nested call restores the same entire caller
    frame, including any parent views. The caller may take either successor. -/
theorem LiteralExit.call_return (e : LiteralExit proc first) (h : SameFormals proc.decl.args.length s t)
    (k : Continuation) (arity : k.args.length ≤ proc.decl.args.length) :
    exec program policy ((e.steps+1)+fuel) ⟨proc,first,s⟩ (k::stack) m =
      exec program policy ((e.steps+1)+fuel) ⟨proc,first,t⟩ (k::stack) m := by
  rw [Nat.add_assoc,e.exec_to_return s,e.exec_to_return t,Nat.add_comm 1 fuel]
  have restored := ((e.same_formals h).parents k.parents).restore k.caller.slots k.args arity
  simp [exec,advance,Continuation.resume,e.ret_at,restored,bind,pure,Except.bind,Except.pure]

private theorem compare_step
    (hit : proc.code[pc]? = some (.step (.cmp op (.reg x) (.reg y)) yes no))
    (left : readArg s (.reg x) = .ok u) (right : readArg s (.reg y) = .ok v) :
    advance program policy ⟨proc,pc,s⟩ stack m =
      .ok (.next ⟨proc,if op.eval u v then yes else no,s⟩ stack m) := by
  simp [advance,hit,runOp,left,right,bind,pure,Except.bind,Except.pure]

private theorem single_comparison
    (go : advance program policy ⟨proc,pc,s⟩ stack m = .ok (.next ⟨proc,dst,s⟩ stack m)) :
    exec program policy (1+fuel) ⟨proc,pc,s⟩ stack m = exec program policy fuel ⟨proc,dst,s⟩ stack m := by
  rw [Nat.add_comm 1 fuel]
  simp only [exec,go,bind,Except.bind]

private theorem reverse_lt (diff : u ≠ v) (less : ¬ u < v) : v < (u : UInt64) := by
  have notBelow : ¬ u.toNat < v.toNat := fun below => less (UInt64.lt_iff_toNat_lt.mpr below)
  have apart : u.toNat ≠ v.toNat := fun same => diff (UInt64.toNat_inj.mp same)
  apply UInt64.lt_iff_toNat_lt.mpr
  omega

private theorem ordered_steps
    (first : proc.code[pc]? = some (.step (.cmp .lt (.reg x) (.reg y)) yes next))
    (second : proc.code[next]? = some (.step (.cmp .lt (.reg y) (.reg x)) greater finish))
    (lhs : readArg s (.reg x) = .ok u) (rhs : readArg s (.reg y) = .ok v) (diff : u ≠ v) :
    ∃ steps, 0 < steps ∧ steps ≤ 2 ∧ exec program policy (steps+fuel) ⟨proc,pc,s⟩ stack m =
      exec program policy fuel ⟨proc,if u < v then yes else greater,s⟩ stack m := by
  have one := compare_step (program := program) (policy := policy) (stack := stack) (m := m) first lhs rhs
  by_cases less : u < v
  · refine ⟨1,by decide,by decide,?_⟩
    simp only [if_pos less]
    exact single_comparison (by simpa [IR.Cmp.eval,less] using one)
  · have opposite := reverse_lt diff less
    have two := compare_step (program := program) (policy := policy) (stack := stack) (m := m) second rhs lhs
    have step₁ := single_comparison (fuel := 1+fuel) (by simpa [IR.Cmp.eval,less] using one)
    have step₂ := single_comparison (fuel := fuel) (by simpa [IR.Cmp.eval,opposite] using two)
    refine ⟨2,by decide,by decide,?_⟩
    simpa only [show 1+(1+fuel) = 2+fuel by omega,if_neg less] using step₁.trans step₂

/-- Either spelling of the original comparison reaches the named literal exit
    selected by the sign of its first unequal pair of unsigned words. -/
theorem Test.exec_order (t : Test proc pc a b finish) (left : readArg s (.reg a) = .ok u)
    (right : readArg s (.reg b) = .ok v) (diff : u ≠ v) :
    ∃ steps, 0 < steps ∧ steps ≤ 2 ∧ exec program policy (steps+fuel) ⟨proc,pc,s⟩ stack m =
      exec program policy fuel ⟨proc,if u < v then t.exits.less else t.exits.greater,s⟩ stack m := by
  have apart : a ≠ b := by
    intro same
    subst b
    rw [left] at right
    exact diff (Except.ok.inj right)
  cases t with
  | equal x y other pair hit =>
    refine ⟨1,by decide,by decide,?_⟩
    simp only [Test.exits,ite_self]
    apply single_comparison
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa [IR.Cmp.eval,diff] using compare_step (program := program) (policy := policy) (stack := stack) (m := m) hit left right
    · simpa [IR.Cmp.eval,Ne.symm diff] using compare_step (program := program) (policy := policy) (stack := stack) (m := m) hit right left
  | ordered x y yes next greater pair first second =>
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa [Test.exits] using ordered_steps (program := program) (policy := policy) (stack := stack) (m := m)
        (fuel := fuel) first second left right diff
    · have steps := ordered_steps (program := program) (policy := policy) (stack := stack) (m := m)
        (fuel := fuel) first second right left (Ne.symm diff)
      by_cases less : u < v
      · simpa [Test.exits,Ne.symm apart,less,show ¬ v < u from fun rev => Nat.lt_asymm (UInt64.lt_iff_toNat_lt.mp less) (UInt64.lt_iff_toNat_lt.mp rev)] using steps
      · simpa [Test.exits,Ne.symm apart,less,reverse_lt diff less] using steps

private theorem Inputs.loaded_words {r : Reads proc pc} {l : Latch proc pc r} (h : Inputs l s a b i caps) :
    readArg (r.loaded s a b i m) (.reg r.a) = .ok (a.wordAt m i.toNat .u8) ∧
    readArg (r.loaded s a b i m) (.reg r.b) = .ok (b.wordAt m i.toNat .u8) := by
  constructor <;> simp [readArg,liveAt,h.loaded_cell,Ne.symm l.readsDisjoint.1,bind,pure,Except.bind,Except.pure]

/-- The first unequal byte reaches the same mismatch exit for either order.
    Its formal slots and memory agree with the accelerated path. -/
theorem Plan.unequal_span (plan : Plan proc head) (first n : Nat) (caps : Arg → UInt64)
    (leftView : readByteView s plan.loop.reads.left = .ok a) (rightView : readByteView s plan.loop.reads.right = .ok b)
    (cursor : readArg s (.reg plan.loop.reads.index) = .ok first.toUInt64)
    (limits : ∀ cap ∈ plan.loop.latch.bound.limits, readArg s cap = .ok (caps cap))
    (present : ∀ k ∈ plan.loop.reads.written, k < s.size)
    (fits : first+n < UInt64.size) (below : ∀ cap ∈ plan.loop.latch.bound.limits, first+n < (caps cap).toNat)
    (left : first+n+1 ≤ a.length) (right : first+n+1 ≤ b.length)
    (equal : ∀ k < n, a.wordAt m (first+k) .u8 = b.wordAt m (first+k) .u8)
    (different : a.wordAt m (first+n) .u8 ≠ b.wordAt m (first+n) .u8) :
    ∃ t, SameFormals proc.decl.args.length t s ∧ ∀ fuel (stack : List Continuation), ∃ comparisons,
      0 < comparisons ∧ comparisons ≤ 2 ∧
      exec program policy (n*plan.loop.latch.steps+((plan.loop.latch.header.steps+2)+(comparisons+fuel)))
        ⟨proc,head,s⟩ stack m =
        exec program policy fuel ⟨proc,plan.loop.latch.onEqual.exits.less,t⟩ stack m := by
  let l := plan.loop.latch
  let last := (first+n).toUInt64
  let walked := l.walk a b m s first n
  let t := plan.loop.reads.loaded walked a b last m
  have h : Inputs l s a b first.toUInt64 caps := ⟨leftView,rightView,cursor,limits,present⟩
  have walk (budget : Nat) (stack : List Continuation) := l.exec_walk (program := program) (policy := policy)
    (stack := stack) (fuel := budget) first n h fits (fun cap mem => Nat.le_of_lt (below cap mem)) (by omega) (by omega) equal
  have input : Inputs l walked a b last caps := (walk 0 []).1
  have kept := (walk 0 []).2.1.trans (plan.loop.reads.loaded_keeps walked a b last m)
  have formals : SameFormals proc.decl.args.length t s := ⟨kept.size,fun k arg =>
    kept.same k (fun written => Nat.not_le_of_lt arg (plan.locals k written))⟩
  have encode : last.toNat = first+n := by
    rw [show last.toNat = (first+n).toUInt64.toNat from rfl,UInt64.toNat_ofNat',Nat.mod_eq_of_lt fits]
  have bounds : ∀ cap ∈ l.bound.limits, last < caps cap := fun cap mem =>
    UInt64.lt_iff_toNat_lt.mpr (by rw [encode]; exact below cap mem)
  have words := input.loaded_words (m := m)
  refine ⟨t,formals,?_⟩
  intro fuel stack
  obtain ⟨steps,positive,bounded,taken⟩ := l.onEqual.exec_order (program := program) (policy := policy)
    (stack := stack) (m := m) (fuel := fuel) words.1 words.2 (by simpa only [encode] using different)
  have reads := l.exec_reads_at_head (program := program) (policy := policy) (stack := stack) (m := m)
    (fuel := steps+fuel) input bounds (by rwa [encode]) (by rwa [encode])
  have single : l.onEqual.exits.greater = l.onEqual.exits.less := plan.sameExit.symm
  refine ⟨steps,positive,bounded,?_⟩
  have initial : (⟨proc,l.head,s⟩ : Frame) = ⟨proc,head,s⟩ :=
    congrArg (fun pc => (⟨proc,pc,s⟩ : Frame)) plan.header
  simpa only [initial,single,ite_self] using ((walk ((l.header.steps+2)+(steps+fuel)) stack).2.2.trans (reads.trans taken))

private theorem Guard.at_limit (g : Guard proc pc index cap body)
    (cursor : readArg s (.reg index) = .ok i) (limit : readArg s cap = .ok i) :
    advance program policy ⟨proc,pc,s⟩ stack m = .ok (.next ⟨proc,g.stop,s⟩ stack m) := by
  cases g with
  | below other hit | reversed other hit | unlessEqual other hit =>
    simp [Guard.stop,advance,hit,runOp,cursor,limit,IR.Cmp.eval,bind,pure,Except.bind,Except.pure]

/-- Matching the entire nonempty span up to the first guard's limit reaches
    its literal return with the same observable formals and memory. -/
theorem LimitExit.equal_span (stop : LimitExit proc loop.latch.head loop.reads.index loop.latch.bound)
    (locals : ∀ k ∈ (loop : Loop proc pc).reads.written, proc.decl.args.length ≤ k)
    (first n : Nat) (caps : Arg → UInt64)
    (leftView : readByteView s loop.reads.left = .ok a) (rightView : readByteView s loop.reads.right = .ok b)
    (cursor : readArg s (.reg loop.reads.index) = .ok first.toUInt64)
    (limits : ∀ cap ∈ loop.latch.bound.limits, readArg s cap = .ok (caps cap))
    (present : ∀ k ∈ loop.reads.written, k < s.size)
    (fits : first+n < UInt64.size) (room : ∀ cap ∈ loop.latch.bound.limits, first+n ≤ (caps cap).toNat)
    (left : first+n ≤ a.length) (right : first+n ≤ b.length) (finish : caps stop.limit = (first+n).toUInt64)
    (equal : ∀ k < n, a.wordAt m (first+k) .u8 = b.wordAt m (first+k) .u8) :
    ∃ t, SameFormals proc.decl.args.length t s ∧ ∀ fuel (stack : List Continuation),
      exec program policy (n*loop.latch.steps+(1+fuel)) ⟨proc,loop.latch.head,s⟩ stack m =
        exec program policy fuel ⟨proc,stop.test.stop,t⟩ stack m := by
  let l := loop.latch
  have h : Inputs l s a b first.toUInt64 caps := ⟨leftView,rightView,cursor,limits,present⟩
  let t := l.walk a b m s first n
  have walk := l.exec_walk (program := program) (policy := policy) (m := m)
    (fuel := 0) (stack := []) first n h fits room left right equal
  have formals : SameFormals proc.decl.args.length t s := ⟨walk.2.1.size,fun k arg =>
    walk.2.1.same k (fun written => Nat.not_le_of_lt arg (locals k written))⟩
  refine ⟨t,formals,?_⟩
  intro fuel stack
  have execution := l.exec_walk (program := program) (policy := policy) (m := m)
    (fuel := 1+fuel) (stack := stack) first n h fits room left right equal
  have step : advance program policy ⟨proc,l.head,l.walk a b m s first n⟩ stack m =
      .ok (.next ⟨proc,stop.test.stop,l.walk a b m s first n⟩ stack m) :=
    stop.test.at_limit execution.1.index (finish ▸ execution.1.limits stop.limit stop.member)
  rw [execution.2.2,Nat.add_comm 1 fuel]
  simp only [exec,step,bind,Except.bind,t]

/-- Equality over two possibly overlapping ranges covers every byte exactly
    when there is no gap between the ranges. -/
theorem agree_two_ranges (a b : Nat → UInt8) {n first second : Nat}
    (fits : first ≤ n) (cover : second ≤ first) :
    (∀ i < n, a i = b i) ↔
      (∀ i < first, a i = b i) ∧ (∀ k < n-second, a (second+k) = b (second+k)) := by
  constructor
  · intro same
    exact ⟨fun i h => same i (by omega),fun k h => same (second+k) (by omega)⟩
  · rintro ⟨head,tail⟩ i inside
    by_cases early : i < first
    · exact head i early
    · have atByte := tail (i-second) (by omega)
      rwa [show second+(i-second) = i by omega] at atByte

end Vive.Core.EqualFields
