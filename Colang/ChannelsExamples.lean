import Colang.Channels

/-! Two producers borrow one sender while a third task receives. Slot indices
and pool size come from input. A receiver waiting on one FIFO can leave a word
queued in another. -/
namespace Colang.Channels.Examples

open Language
open Channel (Rights)

private abbrev Proc := Language.Proc Ty Op Cut
private abbrev empty := Ty.owned {}
private abbrev both := Ty.owned .both
private abbrev sendEnd := Ty.owned .sender
private abbrev recvEnd := Ty.owned .receiver

private def main : Proc where
  entry := both
  exits := (empty, empty)
  blocks := [(both, .fork (.ends .both) 1 2 1 2), (empty, .ret true), (empty, .ret false)]

private def manager : Proc where
  entry := both
  exits := (empty, empty)
  blocks := [(both, .prim .grow 1 1), (both, .fork (.ends .sender) 3 4 2 3),
    (empty, .ret true), (empty, .ret false)]

private def idle : Proc where
  entry := empty
  exits := (empty, empty)
  blocks := [(empty, .ret true)]

/-- The owning sender joins both producers before it can close the pool. -/
private def sender : Proc where
  entry := sendEnd
  exits := (empty, empty)
  blocks := [(sendEnd, .fork .shareTx 5 5 1 3),
    (sendEnd, .prim (.close .tx) 2 2), (empty, .ret true),
    (sendEnd, .prim (.close .tx) 4 4), (empty, .ret false)]

private def producer : Proc where
  entry := .borrowedTx
  exits := (.borrowedTx, .borrowedTx)
  blocks := [(.borrowedTx, .prim (.select none) 1 1), (.borrowedTx, .prim .inputWord 2 2),
    (.borrowedTx, .prim (.send true) 3 4), (.borrowedTx, .ret true), (.borrowedTx, .ret false)]

private def receiver : Proc where
  entry := recvEnd
  exits := (empty, empty)
  blocks := [
    (recvEnd, .prim (.select none) 1 1), (recvEnd, .prim (.recv true) 2 6),
    (recvEnd, .prim (.select none) 3 3), (recvEnd, .prim (.recv true) 4 6),
    (recvEnd, .prim (.close .rx) 5 5), (empty, .ret true),
    (recvEnd, .prim (.close .rx) 7 7), (empty, .ret false)]

def relay : Program Ty Op Cut := [main, manager, idle, sender, receiver, producer]

theorem relay_checked : Language.check rules relay = true := by decide

private def replaceSend (op : Op) : Program Ty Op Cut :=
  relay.set 5 {producer with blocks := producer.blocks.set 2 (.borrowedTx, .prim op 3 4)}

theorem rejects_borrowed_close : Language.check rules (replaceSend (.close .tx)) = false := by decide
theorem rejects_borrowed_grow : Language.check rules (replaceSend .grow) = false := by decide

private def turn (path : List Bool) (ev : Event := {}) : Turn Event := {path, env := ev}
private def senderTurn := turn [true, true] {}
private def first (ev : Event := {}) := turn [true, true, true] ev
private def second (ev : Event := {}) := turn [true, true, false] ev
private def rx (ev : Event := {}) := turn [true, false] ev
private def root := turn []
private def manage (ev : Event := {}) := turn [true] ev

private def openPool (n : Nat) := [root, manage {count := n}, manage {}, turn [false], senderTurn]
private def selectSecond := rx {index := 2}
private def waitForSecond := openPool 3 ++ [selectSecond, rx {}]

/-- The sender commits to slots 0, 2. The receiver asks for slot 2 first.
    With capacity one, both writes can commit before either read. -/
private def sent (a b : UInt64) :=
  waitForSecond ++ [first {index := 0}, second {index := 2}, first {word := a},
    second {word := b}, first {}, second {}]

private def finishSend := [first {}, second {}, senderTurn, senderTurn, senderTurn]
private def finish := finishSend ++ [rx {}, rx {}, manage {}, manage {}, root, root]

private def runRelay (turns : List (Turn Event)) :=
  run (runtime 1) (erase relay) (.active 0 0 start) (Pool.blank 17) turns

set_option maxRecDepth 10000
set_option maxHeartbeats 600000

/-- The pool grows while the outer sibling is still suspended with an empty
    territory. The program does not contain the bound. -/
theorem grows_in_worker (n : Nat) :
    (runRelay [root, manage {count := n}]).map (fun (_, p) => p.queues.size) = some n := by
  change some (((Pool.blank 17).grow n).queues.size) = some n
  simp [Pool.blank, Pool.grow]

theorem receiver_waits : runRelay waitForSecond = runRelay (openPool 3 ++ [selectSecond]) := rfl

private def lastReceived (out : Option (Machine Local Cut × Pool)) : Option Protocol.Value := do
  let (m, _) ← out
  let .joining _ _ _ _ (.joining _ _ _ _ _ (.active _ _ reader)) _ := m | none
  reader.channel.last

private def readBoth := [rx {}, rx {index := 0}, rx {}]

/-- Slot 2 returns its word although the earlier word is still in slot 0.
    Reading slot 0 next returns the first word. -/
theorem reads_in_reverse (a b : UInt64) :
    lastReceived (runRelay (sent a b ++ [rx {}])) = some (.word b) ∧
    lastReceived (runRelay (sent a b ++ readBoth)) = some (.word a) := ⟨rfl, rfl⟩

private structure Report where
  ok : Bool
  ends : Rights
  delivered : List (List Protocol.Value)
  discarded : List (List Protocol.Value)

private def report (out : Option (Machine Local Cut × Pool)) : Option Report := do
  let (m, p) ← out
  let (ok, _) ← m.result?
  return ⟨ok, p.ends, p.queues.toList.map (·.received), p.queues.toList.map (·.discarded)⟩

theorem two_slots (a b : UInt64) :
    report (runRelay (sent a b ++ readBoth ++ finish)) =
      some ⟨true, {}, [[.word a], [], [.word b]], [[], [], []]⟩ := rfl

/-- When both producers choose slot 2 its one cell is shared. Scheduling the
    second producer again before a receive leaves the entire machine unchanged. -/
private def sameSlot (a b : UInt64) := waitForSecond ++
  [first {index := 2}, second {index := 2}, first {word := a}, second {word := b}, first {}]

private def runImage := run (runtime 1) (erase relay)

private theorem run_append (m : Machine Local Cut) (p : Pool) (xs ys : List (Turn Event)) :
    runImage m p (xs ++ ys) = (runImage m p xs).bind fun (t, q) => runImage t q ys := by
  induction xs generalizing m p with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.cons_append, runImage, run]
    cases h : step (runtime 1) (erase relay) e m p with
    | none => rfl
    | some pair => obtain ⟨t,q⟩ := pair; exact ih t q

private def atTwo (owned : Rights) (word : UInt64) : Local :=
  {channel := {owned}, key := some ⟨17, 0, 2⟩, word}

private def filling (a b : UInt64) : Machine Local Cut :=
  .joining 0 1 2 (.ends .both)
    (.joining 1 2 3 (.ends .sender)
      (.joining 3 1 3 .shareTx (.active 5 3 (atTwo .sender a)) (.active 5 2 (atTwo .sender b)))
      (.active 4 1 (atTwo .receiver 0)))
    (.returned true {channel := {owned := {}}})

private def oneQueued (a : UInt64) : Pool :=
  {(Pool.blank 17) with queues := #[{}, {}, ({} : Channel.Queue).push (.word a)]}

private theorem filled (a b : UInt64) :
    runRelay (sameSlot a b) = some (filling a b, oneQueued a) := rfl

theorem second_send_waits (a b : UInt64) :
    runRelay (sameSlot a b ++ [second {}]) = runRelay (sameSlot a b) := by
  change runImage _ _ (_ ++ _) = runRelay _
  rw [run_append]
  change (runRelay (sameSlot a b)).bind _ = runRelay _
  rw [filled]
  rfl

/-- Even a different environment word on retry cannot change the payload read
    before the second producer blocked. -/
theorem shared_slot_fifo (a b retry : UInt64) :
    report (runRelay (sameSlot a b ++ [second {}, rx {}, second {word := retry},
      rx {index := 2}, rx {}] ++ finish)) =
      some ⟨true, {}, [[], [], [.word a, .word b]], [[], [], []]⟩ := by
  rw [List.append_assoc]
  change report (runImage _ _ (_ ++ _)) = _
  rw [run_append]
  change report ((runRelay (sameSlot a b)).bind _) = _
  rw [filled]
  rfl

/-- The second producer selects an absent slot. Once the senders join and
    close, the waiting receiver returns an error and closes the pool, discarding
    the already committed word in slot 0. -/
theorem missing_slot (a b : UInt64) :
    report (runRelay (waitForSecond ++ [first {index := 0}, second {index := 3},
      first {word := a}, second {word := b}, first {}, second {}] ++ finishSend ++
      [rx {}, rx {}, rx {}, manage {}, manage {}, root, root])) =
      some ⟨false, {}, [[], [], []], [[.word a], [], []]⟩ := rfl

/-- Failed I/O on the receiver consumes neither committed word. Its error exit
    closes the pool and accounts for both pending packets. -/
theorem failed_receive (a b : UInt64) :
    report (runRelay (sent a b ++ [rx {ioOK := false}] ++ finish)) =
      some ⟨false, {}, [[], [], []], [[.word a], [], [.word b]]⟩ := rfl

/-- The retained key once addressed a real FIFO. After renewal its send must
    take the failure arm. A fresh selection of the same numeric slot can send
    and receive in the new generation. -/
private def recycleMain : Proc where
  entry := both
  exits := (empty, empty)
  blocks := [
    (both, .prim .grow 1 1), (both, .prim (.select (some 0)) 2 2),
    (both, .prim .inputWord 3 3), (both, .prim (.send true) 4 14), (both, .prim .renew 5 5),
    (both, .prim .inputWord 6 6), (both, .prim (.send true) 14 7),
    (both, .prim (.select (some 0)) 8 8), (both, .prim .inputWord 9 9),
    (both, .prim (.send true) 10 14), (both, .prim (.recv true) 11 14),
    (both, .prim (.close .tx) 12 12), (recvEnd, .prim (.close .rx) 13 13), (empty, .ret true),
    (both, .prim (.close .tx) 15 15), (recvEnd, .prim (.close .rx) 16 16), (empty, .ret false)]

def recycle : Program Ty Op Cut := [recycleMain]
theorem recycle_checked : Language.check rules recycle = true := by decide

private def recycled (a v b : UInt64) :=
  run (runtime 1) (erase recycle) (.active 0 0 start) (Pool.blank 17)
    [turn [] {count := 1}, root, turn [] {word := a}, root, turn [] {count := 1},
      turn [] {word := v}, root, root, turn [] {word := b}, root, root, root, root, root]

theorem revoke_and_reuse (a v b : UInt64) :
    report (recycled a v b) = some ⟨true, {}, [[.word b]], [[]]⟩ ∧
    (recycled a v b).map (fun (_, p) => p.retired.map fun (key, q) => (key, q.discarded)) =
      some [(⟨17, 0, 0⟩, [.word a])] := ⟨rfl, rfl⟩

private def sendUsing (p : Pool) (k : Key) (v : UInt64) : Option (Bool × Pool) := do
  let .next ok _ out ← (runtime 1).prim (.send true) {start with key := some k, word := v} p {}
    | none
  return (ok, out)

/-- Pool 29's first handle has the same epoch and slot as pool 17's first
    handle. Only the handle minted for this pool can commit a word. -/
theorem foreign_key (v : UInt64) :
    let p := (Pool.blank 17).grow 1
    sendUsing p ((Pool.blank 29).key 0) v = some (false, p) ∧
    sendUsing p (p.key 0) v = some (true, p.install 0 (({} : Channel.Queue).push (.word v))) :=
  ⟨rfl, rfl⟩

namespace Tree

/-- Inside the sender's original loan, each producer may reborrow its end
    for two children or tail-call the leaf that sends its input word. -/
private def node : Proc where
  entry := .borrowedTx
  exits := (.borrowedTx, .borrowedTx)
  blocks := [(.borrowedTx, .branch 1 2), (.borrowedTx, .fork .reborrowTx 5 5 3 4),
    (.borrowedTx, .tail 6), (.borrowedTx, .ret true), (.borrowedTx, .ret false)]

def tree : Program Ty Op Cut := relay.set 5 node ++ [producer]

theorem tree_checked : Language.check rules tree = true := by decide

/-- A nested join restores just the borrowed end. Attempting to close it on
    the success arm is rejected before the program runs. -/
theorem cannot_close_after_join :
    rules.join .reborrowTx .borrowedTx .borrowedTx = some .borrowedTx ∧
      Language.check rules (tree.set 5
        {node with blocks := node.blocks.set 3 (.borrowedTx, .prim (.close .tx) 3 4)}) = false :=
  ⟨rfl, by decide⟩

private abbrev image := erase tree
private abbrev TxMachine := Machine Local Cut
private def txLocal : Local := {channel := {owned := .sender}}
private def leaf : TxMachine := .active 5 0 txLocal
private def forkNode (left : TxMachine) : TxMachine := .joining 5 3 4 .reborrowTx left leaf

/-- Choose the leftmost pending producer to fork again. Its sibling stays
    live at the branch, free to send or fork when scheduled. -/
private def spine : Nat → TxMachine → TxMachine
  | 0, tip => tip
  | n+1, tip => spine n (forkNode tip)

private def frame (tip : TxMachine) : TxMachine :=
  .joining 0 1 2 (.ends .both)
    (.joining 1 2 3 (.ends .sender) (.joining 3 1 3 .shareTx tip leaf)
      (.active 4 0 {channel := {owned := .receiver}}))
    (.returned true {channel := {owned := {}}})

private theorem active_sibling (m : TxMachine) (f pc : Nat) (x : Local) :
    m.results (.active f pc x) = none := by
  unfold Machine.results
  cases m.result? <;> rfl

private abbrev moves (l next : TxMachine) (p : Pool) :=
  step (runtime 1) image root l p = some (next, p)

private theorem lift_left {l r next} {p : Pool} (unfinished : l.results r = none)
    (h : moves l next p) (f yes no : Nat) (cut : Cut) :
    moves (.joining f yes no cut l r) (.joining f yes no cut next r) p := by
  unfold moves at *
  rw [step, unfinished]
  change ((step (runtime 1) image root l p).bind fun (s,q) =>
    some (Machine.joining f yes no cut s r, q)) = _
  rw [h]
  rfl

private theorem lift_spine (n : Nat) (h : moves l next p) :
    moves (spine n l) (spine n next) p := by
  induction n generalizing l next with
  | zero => exact h
  | succ n ih => exact ih (lift_left (active_sibling _ _ _ _) h 5 3 4 .reborrowTx)

private theorem lift_frame (h : moves l next p) : moves (frame l) (frame next) p :=
  lift_left rfl (lift_left (active_sibling _ _ _ _)
    (lift_left (active_sibling _ _ _ _) h 3 1 3 .shareTx) 1 2 3 (.ends .sender))
    0 1 2 (.ends .both)

private def turns : Nat → List (Turn Event)
  | 0 => []
  | n+1 => root :: root :: turns n

private theorem expand (n depth : Nat) (p : Pool) :
    run (runtime 1) image (frame (spine depth leaf)) p (turns n) =
      some (frame (spine (depth+n) leaf), p) := by
  induction n generalizing depth with
  | zero => rfl
  | succ n ih =>
    have branch : moves leaf (.active 5 1 txLocal) p := rfl
    have fork : moves (.active 5 1 txLocal) (forkNode leaf) p := rfl
    rw [turns, run, lift_frame (lift_spine depth branch)]
    change run _ _ _ p (root :: turns n) = _
    rw [run, lift_frame (lift_spine depth fork)]
    rw [show depth + (n + 1) = (depth + 1) + n by omega]
    exact ih (depth + 1)

private def ready : TxMachine → Nat
  | .active 5 0 _ => 1
  | .joining _ _ _ _ l r => ready l + ready r
  | _ => 0

private theorem ready_spine (n : Nat) (tip : TxMachine) : ready (spine n tip) = ready tip + n := by
  induction n generalizing tip with
  | zero => rfl
  | succ n ih => rw [spine, ih]; change ready tip + 1 + n = _; omega

/-- The actual source can put any requested number of additional producers at
    their branch simultaneously with a fixed pool of three slots. -/
theorem arbitrary_width (n : Nat) :
    ∃ m p, run (runtime 1) (erase tree) (.active 0 0 start) (Pool.blank 17)
      (openPool 3 ++ turns n) = some (m, p) ∧ ready m = n + 2 := by
  refine ⟨frame (spine n leaf), (Pool.blank 17).grow 3, ?_, ?_⟩
  · change run (runtime 1) image (frame (spine 0 leaf)) _ (turns n) = _
    simpa using expand n 0 ((Pool.blank 17).grow 3)
  · change ready (spine n leaf) + 1 + 0 + 0 = _
    rw [ready_spine]
    change 1 + n + 1 + 0 + 0 = _
    omega

end Tree

end Colang.Channels.Examples
