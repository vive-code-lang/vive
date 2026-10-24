import Std

/-!
Finite, asynchronous binary sessions. Endpoint programs and FIFO queues are raw data.
The runtime delivers any wire packet at a receive, including malformed ones. The type
checker checks each endpoint independently against its side of a shared protocol.
-/

namespace Colang.Protocol

inductive Kind where
  | word | bit
  deriving DecidableEq, Repr

inductive Value where
  | word (n : UInt64)
  | bit (b : Bool)
  deriving DecidableEq, Repr

def Value.kind : Value → Kind
  | .word _ => .word
  | .bit _ => .bit

def Value.bits : Value → UInt64
  | .word n => n
  | .bit false => 0
  | .bit true => 1

inductive Packet where
  | data (v : Value)
  | left | right
  deriving DecidableEq, Repr

inductive Session where
  | done
  | send (k : Kind) (rest : Session)
  | recv (k : Kind) (rest : Session)
  | select (left right : Session)
  | offer (left right : Session)
  deriving Repr

def dual : Session → Session
  | .done => .done
  | .send k s => .recv k (dual s)
  | .recv k s => .send k (dual s)
  | .select a b => .offer (dual a) (dual b)
  | .offer a b => .select (dual a) (dual b)

@[simp] theorem dual_dual (s : Session) : dual (dual s) = s := by
  induction s <;> simp_all [dual]

/-- Source communication skeleton. A process may have either local outcome at a `branch`.
A receive may discard its payload or inspect whether it is zero. -/
inductive Proc where
  | stop
  | send (v : Value) (rest : Proc)
  | recv (k : Kind) (rest : Proc)
  | inspect (k : Kind) (zero nonzero : Proc)
  | left (rest : Proc)
  | right (rest : Proc)
  | offer (left right : Proc)
  | branch (left right : Proc)
  | fault
  deriving DecidableEq, Repr

inductive Has : Proc → Session → Prop where
  | stop : Has .stop .done
  | send : Has p s → Has (.send v p) (.send v.kind s)
  | recv : Has p s → Has (.recv k p) (.recv k s)
  | inspect : Has p s → Has q s → Has (.inspect k p q) (.recv k s)
  | left : Has p s → Has (.left p) (.select s t)
  | right : Has p t → Has (.right p) (.select s t)
  | offer : Has p s → Has q t → Has (.offer p q) (.offer s t)
  | branch : Has p s → Has q s → Has (.branch p q) s

def check : Proc → Session → Bool
  | .stop, .done => true
  | .send v p, .send k s => v.kind == k && check p s
  | .recv k p, .recv j s => k == j && check p s
  | .inspect k p q, .recv j s => k == j && check p s && check q s
  | .left p, .select s _ => check p s
  | .right p, .select _ t => check p t
  | .offer p q, .offer s t => check p s && check q t
  | .branch p q, s => check p s && check q s
  | _, _ => false

theorem check_sound {p s} (h : check p s = true) : Has p s := by
  induction p generalizing s with
  | stop => cases s <;> simp_all [check, Has.stop]
  | send v p ih =>
    cases s <;> simp_all [check]
    obtain ⟨rfl, h⟩ := h
    exact .send (ih h)
  | recv k p ih =>
    cases s <;> simp_all [check]
    obtain ⟨rfl, h⟩ := h
    exact .recv (ih h)
  | inspect k p q ihp ihq =>
    cases s <;> simp_all [check]
    obtain ⟨⟨rfl, a⟩, b⟩ := h
    exact .inspect (ihp a) (ihq b)
  | left p ih => cases s <;> simp_all [check]; exact .left (ih h)
  | right p ih => cases s <;> simp_all [check]; exact .right (ih h)
  | offer p q ihp ihq => cases s <;> simp_all [check]; exact .offer (ihp h.1) (ihq h.2)
  | branch p q ihp ihq =>
    simp only [check, Bool.and_eq_true] at h
    exact .branch (ihp h.1) (ihq h.2)
  | fault => cases s <;> simp [check] at h

theorem check_complete (h : Has p s) : check p s = true := by
  induction h <;> simp_all [check]

private def readData (k : Kind) (p : Proc) : Packet → Proc
  | .data v => if v.kind = k then p else .fault
  | _ => .fault

private def readTest (k : Kind) (p q : Proc) : Packet → Proc
  | .data v => if v.kind = k then if v.bits = 0 then p else q else .fault
  | _ => .fault

private def readChoice (p q : Proc) : Packet → Proc
  | .left => p
  | .right => q
  | .data _ => .fault

inductive Act where
  | local
  | out (m : Packet)
  | inp (m : Packet)

inductive Local : Proc → Act → Proc → Prop where
  | branchL : Local (.branch p q) .local p
  | branchR : Local (.branch p q) .local q
  | send : Local (.send v p) (.out (.data v)) p
  | left : Local (.left p) (.out .left) p
  | right : Local (.right p) (.out .right) p
  | recv : Local (.recv k p) (.inp m) (readData k p m)
  | inspect : Local (.inspect k p q) (.inp m) (readTest k p q m)
  | offer : Local (.offer p q) (.inp m) (readChoice p q m)

/-- Emitting one packet advances an endpoint's *static* session. -/
inductive Emit : Session → Packet → Session → Prop where
  | send : Emit (.send v.kind s) (.data v) s
  | left : Emit (.select s t) .left s
  | right : Emit (.select s t) .right t

private theorem local_has (h : Has p s) (step : Local p .local p') : Has p' s := by
  cases step <;> cases h <;> assumption

private theorem out_has (h : Has p s) (step : Local p (.out m) p') :
    ∃ t, Emit s m t ∧ Has p' t := by
  cases step <;> cases h
  · exact ⟨_, .send, by assumption⟩
  · exact ⟨_, .left, by assumption⟩
  · exact ⟨_, .right, by assumption⟩

private theorem inp_has (h : Has p s) (step : Local p (.inp m) p')
    (e : Emit (dual s) m t) : Has p' (dual t) := by
  cases step <;> cases h <;> cases e <;> simp_all [dual, readData, readTest, readChoice]
  split <;> assumption

private theorem opposite {s} (e : Emit s m t) (f : Emit (dual s) n u) : False := by
  cases e <;> cases f

/-- The packets enqueued by the faster endpoint form a prefix of its output actions. -/
inductive Sent : Session → List Packet → Session → Prop where
  | nil : Sent s [] s
  | cons : Emit s m t → Sent t ms u → Sent s (m :: ms) u

private theorem Sent.snoc (h : Sent s ms t) (e : Emit t m u) : Sent s (ms ++ [m]) u := by
  induction h with
  | nil => exact .cons e .nil
  | cons hd _ ih => exact .cons hd (ih e)

structure Endpoint (C M : Type) where
  code : C
  inbox : List M
  deriving DecidableEq

structure Duplex (C M : Type) where
  l : Endpoint C M
  r : Endpoint C M
  deriving DecidableEq

def Duplex.swap (n : Duplex C M) : Duplex C M := ⟨n.r, n.l⟩

abbrev Peer := Endpoint Proc Packet
abbrev Net := Duplex Proc Packet

inductive One : Net → Net → Prop where
  | internal : Local p .local p' → One ⟨⟨p, xs⟩, r⟩ ⟨⟨p', xs⟩, r⟩
  | out : Local p (.out m) p' → One ⟨⟨p, xs⟩, ⟨q, ys⟩⟩ ⟨⟨p', xs⟩, ⟨q, ys ++ [m]⟩⟩
  | inp : Local p (.inp m) p' → One ⟨⟨p, m :: xs⟩, r⟩ ⟨⟨p', xs⟩, r⟩

inductive Step : Net → Net → Prop where
  | left : One n n' → Step n n'
  | right : One n.swap n'.swap → Step n n'

/-- One side can run ahead on sends. Changing direction requires the other side to
catch up through all preceding packets, including branch labels. -/
def Aligned (l r : Session) (xs ys : List Packet) : Prop :=
  (xs = [] ∧ Sent (dual r) ys l) ∨ (ys = [] ∧ Sent (dual l) xs r)

def Safe (n : Net) : Prop :=
  ∃ l r, Has n.l.code l ∧ Has n.r.code r ∧ Aligned l r n.l.inbox n.r.inbox

theorem initial (lp : check p s = true) (rp : check q (dual s) = true) :
    Safe ⟨⟨p, []⟩, ⟨q, []⟩⟩ :=
  ⟨s, dual s, check_sound lp, check_sound rp, Or.inr ⟨rfl, .nil⟩⟩

private theorem Safe.swap (h : Safe n) : Safe n.swap := by
  obtain ⟨l, r, hl, hr, h⟩ := h
  exact ⟨r, l, hr, hl, h.symm⟩

private theorem one_preserves (h : Safe n) (step : One n n') : Safe n' := by
  cases step with
  | internal st =>
    obtain ⟨l, r, hl, hr, a⟩ := h
    exact ⟨l, r, local_has hl st, hr, a⟩
  | out st =>
    obtain ⟨l, r, hl, hr, a⟩ := h
    obtain ⟨t, e, ht⟩ := out_has hl st
    refine ⟨t, r, ht, hr, ?_⟩
    rcases a with ⟨hx, sent⟩ | ⟨hy, sent⟩
    · exact Or.inl ⟨hx, sent.snoc e⟩
    · cases sent with
      | nil =>
        apply Or.inl
        refine ⟨rfl, ?_⟩
        simp only [dual_dual]
        dsimp only at hy
        rw [hy]
        exact .cons e .nil
      | cons hd _ => exact False.elim (opposite e hd)
  | inp st =>
    obtain ⟨l, r, hl, hr, a⟩ := h
    rcases a with ⟨hx, _⟩ | ⟨hy, sent⟩
    · contradiction
    · cases sent with
      | cons e tail =>
        refine ⟨_, r, inp_has hl st e, hr, Or.inr ⟨hy, ?_⟩⟩
        simpa only [dual_dual] using tail

theorem preservation (h : Safe n) (step : Step n n') : Safe n' := by
  cases step with
  | left st => exact one_preserves h st
  | right st => exact (one_preserves h.swap st).swap

inductive Reach (start : Net) : Net → Prop where
  | here : Reach start start
  | next : Reach start n → Step n n' → Reach start n'

theorem reachable_safe (h : Safe start) (run : Reach start n) : Safe n := by
  induction run with
  | here => exact h
  | next _ st ih => exact preservation ih st

theorem no_wire_fault (h : Safe n) : n.l.code ≠ .fault ∧ n.r.code ≠ .fault := by
  obtain ⟨_, _, hl, hr, _⟩ := h
  constructor
  · intro e; rw [e] at hl; cases hl
  · intro e; rw [e] at hr; cases hr

def Finished (n : Net) : Prop :=
  n.l.code = .stop ∧ n.r.code = .stop ∧ n.l.inbox = [] ∧ n.r.inbox = []

def Moves (n : Net) : Prop := ∃ n', Step n n'

private theorem Moves.swap (move : Moves n.swap) : Moves n := by
  obtain ⟨m, st⟩ := move
  refine ⟨m.swap, ?_⟩
  cases st with
  | left h => exact .right h
  | right h => exact .left h

private def output : Session → Bool
  | .send _ _ | .select _ _ => true
  | _ => false

private theorem output_moves (h : Has p s) (dir : output s = true) (xs q ys) :
    Moves ⟨⟨p, xs⟩, ⟨q, ys⟩⟩ := by
  cases h with
  | send => exact ⟨_, .left (.out .send)⟩
  | left => exact ⟨_, .left (.out .left)⟩
  | right => exact ⟨_, .left (.out .right)⟩
  | branch => exact ⟨_, .left (.internal .branchL)⟩
  | _ => contradiction

private theorem input_moves (h : Has p s) (e : Emit (dual s) m t) (xs r) :
    Moves ⟨⟨p, m :: xs⟩, r⟩ := by
  cases h with
  | recv => exact ⟨_, .left (.inp .recv)⟩
  | inspect => exact ⟨_, .left (.inp .inspect)⟩
  | offer => exact ⟨_, .left (.inp .offer)⟩
  | branch => exact ⟨_, .left (.internal .branchL)⟩
  | _ => cases e

private theorem at_end (h : Has p .done) :
    p = .stop ∨ ∃ p', Local p .local p' := by
  cases h with
  | stop => exact Or.inl rfl
  | branch => exact Or.inr ⟨_, .branchL⟩

private theorem empty_progress (hp : Has p s) (hq : Has q (dual s)) :
    Finished ⟨⟨p, []⟩, ⟨q, []⟩⟩ ∨ Moves ⟨⟨p, []⟩, ⟨q, []⟩⟩ := by
  cases s with
  | send | select => exact Or.inr (output_moves hp rfl [] q [])
  | recv | offer => exact Or.inr (Moves.swap (output_moves hq rfl [] p []))
  | done =>
    rcases at_end hp with rfl | ⟨_, st⟩
    · rcases at_end hq with rfl | ⟨q', st⟩
      · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inr ⟨⟨⟨.stop, []⟩, ⟨q', []⟩⟩, .right (.internal st)⟩
    · exact Or.inr ⟨_, .left (.internal st)⟩

/-- Progress for one closed pair with reliable unbounded mailboxes. There are no
other endpoints, external waits or failure actions in this machine. -/
theorem progress (h : Safe n) : Finished n ∨ Moves n := by
  obtain ⟨⟨p, xs⟩, ⟨q, ys⟩⟩ := n
  obtain ⟨l, r, hp, hq, a⟩ := h
  rcases a with ⟨hx, forward⟩ | ⟨hy, backward⟩
  · dsimp only at hx; subst xs
    cases forward with
    | nil => exact empty_progress hp (by simpa only [dual_dual] using hq)
    | cons hd _ => exact Or.inr (Moves.swap (input_moves hq hd _ _))
  · dsimp only at hy; subst ys
    cases backward with
    | nil => exact empty_progress hp hq
    | cons hd _ => exact Or.inr (input_moves hp hd _ _)

/-- Every schedule consumes a node of at least one finite program on every step. -/
def remaining : Proc → Nat
  | .stop | .fault => 0
  | .send _ p | .recv _ p | .left p | .right p => remaining p + 1
  | .inspect _ p q | .offer p q | .branch p q => remaining p + remaining q + 1

private theorem local_decreases (st : Local p a p') : remaining p' < remaining p := by
  cases st with
  | recv =>
    rename_i k p m
    cases m <;> simp [readData, remaining]
    split <;> simp [remaining]
  | inspect =>
    rename_i k p q m
    cases m <;> simp [readTest, remaining] <;> split <;> first | split <;> omega | simp [remaining] <;> omega
  | offer =>
    rename_i p q m
    cases m <;> simp [readChoice, remaining] <;> omega
  | _ => simp [remaining] <;> omega

def remainingPair (n : Net) : Nat := remaining n.l.code + remaining n.r.code

private theorem one_decreases (st : One n n') : remainingPair n' < remainingPair n := by
  cases st <;> rename_i h <;> have d := local_decreases h <;> simp only [remainingPair] <;> omega

theorem step_decreases (st : Step n n') : remainingPair n' < remainingPair n := by
  cases st with
  | left h => exact one_decreases h
  | right h =>
    have d := one_decreases h
    simpa only [remainingPair, Duplex.swap, Nat.add_comm] using d

theorem checked_run (lp : check p s = true) (rp : check q (dual s) = true)
    (run : Reach ⟨⟨p, []⟩, ⟨q, []⟩⟩ n) :
    n.l.code ≠ .fault ∧ n.r.code ≠ .fault ∧ (Finished n ∨ Moves n) := by
  have h := reachable_safe (initial lp rp) run
  exact ⟨(no_wire_fault h).1, (no_wire_fault h).2, progress h⟩

/-! ## Erasing protocol and payload tags from a closed transport

Both machines run the same FIFO scheduler. The destination program has no `Kind` or
`Packet`, and its only conditional on an incoming word is an ordinary zero test. -/

inductive WireCode where
  | stop | trap
  | send (word : UInt64) (rest : WireCode)
  | discard (rest : WireCode)
  | test (zero nonzero : WireCode)
  | branch (left right : WireCode)
  deriving Repr

def Packet.bits : Packet → UInt64
  | .data v => v.bits
  | .left => 0
  | .right => 1

def lower : Proc → WireCode
  | .stop => .stop
  | .fault => .trap
  | .send v p => .send v.bits (lower p)
  | .recv _ p => .discard (lower p)
  | .inspect _ p q | .offer p q => .test (lower p) (lower q)
  | .left p => .send 0 (lower p)
  | .right p => .send 1 (lower p)
  | .branch p q => .branch (lower p) (lower q)

def lowerPeer (p : Peer) : Endpoint WireCode UInt64 := ⟨lower p.code, p.inbox.map Packet.bits⟩
def lowerNet (n : Net) : Duplex WireCode UInt64 := ⟨lowerPeer n.l, lowerPeer n.r⟩

private inductive Inst (C M : Type) where
  | idle
  | internal (next : C)
  | out (message : M) (next : C)
  | inp (deliver : M → C)

private def sourceHead : Proc → Bool → Inst Proc Packet
  | .stop, _ | .fault, _ => .idle
  | .branch p q, b => .internal (if b then q else p)
  | .send v p, _ => .out (.data v) p
  | .left p, _ => .out .left p
  | .right p, _ => .out .right p
  | .recv k p, _ => .inp (readData k p)
  | .inspect k p q, _ => .inp (readTest k p q)
  | .offer p q, _ => .inp (readChoice p q)

private def wireHead : WireCode → Bool → Inst WireCode UInt64
  | .stop, _ | .trap, _ => .idle
  | .branch p q, b => .internal (if b then q else p)
  | .send w p, _ => .out w p
  | .discard p, _ => .inp (fun _ => p)
  | .test p q, _ => .inp (fun w => if w = 0 then p else q)

private def tickLeft (head : C → Bool → Inst C M) (n : Duplex C M) (choice : Bool) : Duplex C M :=
  match head n.l.code choice with
  | .idle => n
  | .internal p => { n with l.code := p }
  | .out m p => ⟨⟨p, n.l.inbox⟩, ⟨n.r.code, n.r.inbox ++ [m]⟩⟩
  | .inp deliver =>
    match n.l.inbox with
    | [] => n
    | m :: ms => { n with l := ⟨deliver m, ms⟩ }

structure Turn where
  scheduleRight : Bool
  chooseRight : Bool
  deriving Repr

private def tick (head : C → Bool → Inst C M) (n : Duplex C M) (t : Turn) : Duplex C M :=
  if t.scheduleRight then (tickLeft head n.swap t.chooseRight).swap else tickLeft head n t.chooseRight

def sourceTick := tick sourceHead
def wireTick := tick wireHead

private theorem tickLeft_step (n : Net) (b : Bool) :
    tickLeft sourceHead n b = n ∨ One n (tickLeft sourceHead n b) := by
  obtain ⟨⟨p, xs⟩, r⟩ := n
  cases p with
  | stop | fault => exact Or.inl rfl
  | send => exact Or.inr (.out .send)
  | left => exact Or.inr (.out .left)
  | right => exact Or.inr (.out .right)
  | branch =>
    cases b
    · exact Or.inr (.internal .branchL)
    · exact Or.inr (.internal .branchR)
  | recv => cases xs <;> first | exact Or.inl rfl | exact Or.inr (.inp .recv)
  | inspect => cases xs <;> first | exact Or.inl rfl | exact Or.inr (.inp .inspect)
  | offer => cases xs <;> first | exact Or.inl rfl | exact Or.inr (.inp .offer)

private theorem tick_step (n : Net) (t : Turn) : sourceTick n t = n ∨ Step n (sourceTick n t) := by
  obtain ⟨side, b⟩ := t
  cases side
  · rcases tickLeft_step n b with h | st
    · exact Or.inl h
    · exact Or.inr (.left st)
  · rcases tickLeft_step n.swap b with h | st
    · exact Or.inl (congrArg Duplex.swap h)
    · exact Or.inr (.right st)

private theorem one_follows_tick (st : One n n') :
    ∃ b, tickLeft sourceHead n b = n' := by
  cases st with
  | internal a =>
    cases a with
    | branchL => exact ⟨false, rfl⟩
    | branchR => exact ⟨true, rfl⟩
  | out a => cases a <;> exact ⟨false, rfl⟩
  | inp a => cases a <;> exact ⟨false, rfl⟩

theorem step_has_turn (st : Step n n') : ∃ t, sourceTick n t = n' := by
  cases st with
  | left h =>
    obtain ⟨b, e⟩ := one_follows_tick h
    exact ⟨⟨false, b⟩, e⟩
  | right h =>
    obtain ⟨b, e⟩ := one_follows_tick h
    exact ⟨⟨true, b⟩, congrArg Duplex.swap e⟩

/-- Given *both* finite programs, we can check the entire behavior tree instead of
requiring their local protocols to be strict duals. This accepts independent sends in
both directions. Every nondeterministic branch and every enabled actor must pass. -/
inductive Conforms : Net → Prop where
  | finish : Finished n → Conforms n
  | move : n.l.code ≠ .fault → n.r.code ≠ .fault → Moves n →
      (∀ m, Step n m → Conforms m) → Conforms n

private instance (n : Net) : Decidable (Finished n) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private theorem finished_no_step (h : Finished n) (st : Step n m) : False := by
  have lt := step_decreases st
  simp [remainingPair, h.1, h.2.1, remaining] at lt

theorem Conforms.next (h : Conforms n) (st : Step n m) : Conforms m := by
  cases h with
  | finish done => exact False.elim (finished_no_step done st)
  | move _ _ _ cont => exact cont m st

theorem Conforms.sound (h : Conforms n) (run : Reach n m) :
    m.l.code ≠ .fault ∧ m.r.code ≠ .fault ∧ (Finished m ∨ Moves m) := by
  have hm : Conforms m := by
    induction run with
    | here => exact h
    | next _ st ih => exact ih.next st
  cases hm with
  | finish done => exact ⟨by simp [done.1], by simp [done.2.1], Or.inl done⟩
  | move l r enabled _ => exact ⟨l, r, Or.inr enabled⟩

private def alternatives (a b : Net) : List Net := if a = b then [a] else [a, b]

private theorem mem_alternatives : m ∈ alternatives a b ↔ m = a ∨ m = b := by
  unfold alternatives
  split <;> simp_all

/-- At most two local outcomes per actor. A scheduler polling a blocked or finished
peer produces an unchanged state and contributes no edge to the search. -/
def successors (n : Net) : List Net :=
  let side := fun right => alternatives (sourceTick n ⟨right, false⟩) (sourceTick n ⟨right, true⟩)
  (side false ++ side true).filter (fun m => remainingPair m < remainingPair n)

theorem mem_successors : m ∈ successors n ↔ Step n m := by
  simp only [successors, List.mem_filter, List.mem_append, mem_alternatives, decide_eq_true_eq]
  constructor
  · rintro ⟨alts, decreased⟩
    have enabled (t : Turn) (eq : m = sourceTick n t) : Step n m := by
      rcases tick_step n t with idle | st
      · simp [eq, idle] at decreased
      · exact eq ▸ st
    rcases alts with (a | b) | (c | d)
    · exact enabled _ a
    · exact enabled _ b
    · exact enabled _ c
    · exact enabled _ d
  · intro st
    refine ⟨?_, step_decreases st⟩
    obtain ⟨⟨side, b⟩, eq⟩ := step_has_turn st
    cases side <;> cases b <;> simp [eq]

private def explore : Nat → Net → Bool
  | 0, n => decide (Finished n)
  | fuel + 1, n =>
    if Finished n then true else
      let next := successors n
      decide (n.l.code ≠ .fault ∧ n.r.code ≠ .fault) &&
        decide (next ≠ []) && next.all (explore fuel)

def checkPair (n : Net) : Bool := explore (remainingPair n) n

private theorem explore_sound (h : explore fuel n = true) : Conforms n := by
  induction fuel generalizing n with
  | zero => exact .finish (by simpa [explore] using h)
  | succ fuel ih =>
    by_cases done : Finished n
    · exact .finish done
    · simp only [explore, if_neg done, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨left, right⟩, nonempty⟩, valid⟩ := h
      obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact .move left right ⟨m, mem_successors.mp hm⟩ (fun m st => ih (valid m (mem_successors.mpr st)))

private theorem explore_complete (h : Conforms n) (height : remainingPair n ≤ fuel) :
    explore fuel n = true := by
  induction fuel generalizing n with
  | zero =>
    cases h with
    | finish done => simp [explore, done]
    | move _ _ moves _ =>
      obtain ⟨_, st⟩ := moves
      have lt := step_decreases st
      omega
  | succ fuel ih =>
    by_cases done : Finished n
    · simp [explore, done]
    · cases h with
      | finish f => contradiction
      | move left right moves kids =>
        obtain ⟨m, st⟩ := moves
        have any := List.ne_nil_of_mem (mem_successors.mpr st)
        simp only [explore, if_neg done, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨⟨⟨left, right⟩, any⟩, ?_⟩
        intro child mem
        have edge := mem_successors.mp mem
        have lt := step_decreases edge
        exact ih (kids child edge) (by omega)

theorem checkPair_iff : checkPair n = true ↔ Conforms n :=
  ⟨explore_sound, fun h => explore_complete h (Nat.le_refl _)⟩

private theorem Reach.prepend (st : Step n m) (run : Reach m z) : Reach n z := by
  induction run with
  | here => exact .next .here st
  | next _ last ih => exact .next ih last

def HealthyRuns (n : Net) : Prop :=
  ∀ m, Reach n m → m.l.code ≠ .fault ∧ m.r.code ≠ .fault ∧ (Finished m ∨ Moves m)

private theorem conforms_of_healthy (h : HealthyRuns n) : Conforms n := by
  obtain ⟨left, right, done | enabled⟩ := h n .here
  · exact .finish done
  · exact .move left right enabled (fun m st =>
      conforms_of_healthy (n := m) (fun z run => h z (run.prepend st)))
termination_by remainingPair n
decreasing_by exact step_decreases st

/-- Exact for the independently defined FIFO machine and finite endpoint programs. -/
theorem checkPair_correct : checkPair n = true ↔ HealthyRuns n :=
  ⟨fun h _ run => (checkPair_iff.mp h).sound run, fun h => checkPair_iff.mpr (conforms_of_healthy h)⟩

/-- Independent dual endpoint checks imply the property tested by the exhaustive
pair checker. Clients need only run the former when a compositional interface fits. -/
theorem Safe.conforms (h : Safe n) : Conforms n := by
  rcases progress h with done | enabled
  · exact .finish done
  · obtain ⟨left, right⟩ := no_wire_fault h
    exact .move left right enabled (fun m st => (preservation h st).conforms)
termination_by remainingPair n
decreasing_by exact step_decreases st

private theorem Conforms.tick (h : Conforms n) (t : Turn) : Conforms (sourceTick n t) := by
  rcases tick_step n t with idle | st
  · rwa [idle]
  · exact h.next st

private theorem eraseLeft (n : Net) (b : Bool) (good : (tickLeft sourceHead n b).l.code ≠ .fault) :
    lowerNet (tickLeft sourceHead n b) = tickLeft wireHead (lowerNet n) b := by
  obtain ⟨⟨p, xs⟩, ⟨q, ys⟩⟩ := n
  cases p with
  | stop | fault => rfl
  | send | left | right =>
    simp [tickLeft, sourceHead, wireHead, lower, lowerNet, lowerPeer, Packet.bits, List.map_append]
  | branch => cases b <;> rfl
  | recv | inspect | offer =>
    cases xs with
    | nil => rfl
    | cons m ms =>
      cases m <;> simp [tickLeft, sourceHead, wireHead, lower, lowerNet, lowerPeer,
        readData, readTest, readChoice, Packet.bits] at good ⊢
      all_goals simp_all [lower] <;> split <;> rfl

private theorem erase_tick (h : Conforms n) (t : Turn) :
    lowerNet (sourceTick n t) = wireTick (lowerNet n) t := by
  obtain ⟨side, b⟩ := t
  cases side
  · exact eraseLeft n b ((h.tick ⟨false, b⟩).sound .here).1
  · exact congrArg Duplex.swap (eraseLeft n.swap b ((h.tick ⟨true, b⟩).sound .here).2.1)

/-- Replaying any scheduler and local branch choices on untagged words yields the
lowered source state, including pending payload bits and payload-dependent branches. -/
theorem Conforms.erase_schedule (h : Conforms n) (turns : List Turn) :
    lowerNet (turns.foldl sourceTick n) = turns.foldl wireTick (lowerNet n) := by
  induction turns generalizing n with
  | nil => rfl
  | cons turn rest ih =>
    simp only [List.foldl_cons, ← erase_tick h turn]
    exact ih (h.tick turn)

theorem erase_schedule (h : Safe n) (turns : List Turn) :
    lowerNet (turns.foldl sourceTick n) = turns.foldl wireTick (lowerNet n) :=
  h.conforms.erase_schedule turns

theorem erase_checked_pair (h : checkPair n = true) (turns : List Turn) :
    lowerNet (turns.foldl sourceTick n) = turns.foldl wireTick (lowerNet n) :=
  (checkPair_iff.mp h).erase_schedule turns

section Examples

-- The client picks a branch at runtime. The right branch pipelines two words
-- before waiting for a bit reply. The server must accept both branches.
private def exchange : Session :=
  .select .done (.send .word (.send .word (.recv .bit .done)))

private def client : Proc :=
  .branch (.left .stop)
    (.right (.send (.word 17) (.send (.word 23) (.recv .bit .stop))))

private def server : Proc :=
  .offer .stop (.recv .word (.inspect .word (.send (.bit false) .stop) (.send (.bit true) .stop)))

example : check client exchange = true := by decide
example : check server (dual exchange) = true := by decide

-- Every operation below occurs in the protocol's alphabet, but the reply is early.
example : check (.offer .stop (.recv .word (.send (.bit true) (.recv .word .stop))))
    (dual exchange) = false := by decide

-- Knowing the labels alone does not suffice to give each label its continuation.
example : check (.offer (.recv .word (.recv .word (.send (.bit true) .stop))) .stop)
    (dual exchange) = false := by decide

-- Both sides lower to an untagged queue. The reply depends on the received word.
private def replyBits (n : UInt64) : List UInt64 :=
  let p : Proc := .send (.word n) (.recv .bit .stop)
  let q : Proc := .inspect .word (.send (.bit false) .stop) (.send (.bit true) .stop)
  let turns : List Turn := [⟨false, false⟩, ⟨true, false⟩, ⟨true, false⟩]
  (turns.foldl wireTick (lowerNet ⟨⟨p, []⟩, ⟨q, []⟩⟩)).l.inbox

example : replyBits 0 = [0] ∧ replyBits 17 = [1] := by decide

-- The untyped machine really can fault on a malformed delivery.
example : Step ⟨⟨.recv .word .stop, [.data (.bit true)]⟩, ⟨.stop, []⟩⟩
    ⟨⟨.fault, []⟩, ⟨.stop, []⟩⟩ := .left (.inp .recv)

-- Both sends may complete before either receive. A strict dual session always
-- has exactly one sending side at the start; checking the closed pair permits this.
private def firstWord : Proc := .send (.word 42) (.recv .bit .stop)
private def firstBit : Proc := .send (.bit true) (.recv .word .stop)
private def crossed : Net := ⟨⟨firstWord, []⟩, ⟨firstBit, []⟩⟩

example : ¬ ∃ s, check firstWord s = true ∧ check firstBit (dual s) = true := by
  rintro ⟨s, l, r⟩
  cases s <;> simp_all [firstWord, firstBit, check, dual]

example : checkPair crossed = true := by decide

example :
    let n := [⟨false, false⟩, ⟨true, false⟩].foldl sourceTick crossed
    n.l.inbox = [.data (.bit true)] ∧ n.r.inbox = [.data (.word 42)] := by decide

-- A reply of the wrong kind and a branch with one good run and one deadlocking
-- run are both rejected by the exhaustive checker.
example : checkPair ⟨⟨firstWord, []⟩, ⟨.send (.word 23) (.recv .word .stop), []⟩⟩ = false := by decide

private def maybeWait : Net :=
  ⟨⟨.branch firstWord (.recv .bit (.send (.word 42) .stop)), []⟩,
   ⟨.recv .word (.send (.bit true) .stop), []⟩⟩

example : checkPair maybeWait = false := by decide

example : Finished ([⟨false, false⟩, ⟨false, false⟩, ⟨true, false⟩,
    ⟨true, false⟩, ⟨false, false⟩].foldl sourceTick maybeWait) := by decide

end Examples
end Colang.Protocol
