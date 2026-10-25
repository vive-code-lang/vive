import Colang.Mobile

namespace Colang.Mobile.Examples

open Channel (Rights)
open System (Word)

private def start : Ctx := ⟨.both, .sender⟩
private def holdingTx : Ctx := ⟨.sender, .sender⟩
private def emptyTx : Ctx := ⟨.sender, {}⟩
private def emptyRx : Ctx := ⟨.receiver, {}⟩
private def holdingRx : Ctx := ⟨.receiver, .receiver⟩
private def released : Ctx := ⟨{}, {}⟩

private def parent : Language.Proc Ctx Op Rights where
  entry := start
  exits := (released, released)
  blocks := [(start, .fork .sender 1 2 1 2), (released, .ret true), (released, .ret false)]

private def sender : Language.Proc Ctx Op Rights where
  entry := holdingTx
  exits := (released, released)
  blocks := [
    (holdingTx, .prim (.read .tx 0) 1 1),
    (holdingTx, .prim (.write .tx 0 1) 2 2),
    (holdingTx, .prim .send 3 5),
    (emptyTx, .prim (.close .tx) 4 4), (released, .ret true),
    (holdingTx, .prim (.close .tx) 6 6), (released, .ret false)]

private def receiver : Language.Proc Ctx Op Rights where
  entry := emptyRx
  exits := (released, released)
  blocks := [
    (emptyRx, .prim .recv 1 6),
    (holdingRx, .prim (.read .rx 0) 2 2),
    (holdingRx, .prim (.write .rx 0 31) 3 3),
    (holdingRx, .prim (.read .rx 0) 4 4),
    (holdingRx, .prim (.close .rx) 5 5), (released, .ret true),
    (emptyRx, .prim (.close .rx) 7 7), (released, .ret false)]

private def relay := [parent, sender, receiver]
example : Language.check (rules 2) relay = true := rfl

private def root : Language.Turn Bool := {env := true}
private def tx : Language.Turn Bool := {path := [true], env := true}
private def rx : Language.Turn Bool := {path := [false], env := true}
private def failedRx := {rx with env := false}
private def beforeSend := [root, rx, tx, tx]
private def sent := beforeSend ++ [tx]
private def acquired := sent ++ [rx]
private def updated := acquired ++ [rx, rx]
private def run (turns : List (Language.Turn Bool))
    (p : Language.Program Ctx Op Rights := relay) :=
  Language.run runtime (Language.erase p) (.active 0 0 (0 : Word))
    (initial 17 #[10, 31337]) turns

private def storeAt (turns : List (Language.Turn Bool)) := (run turns).map Prod.snd
private def payload (first : Word) (place : Place) : Store :=
  ⟨.both, place, ⟨17, 1, .owner 0 #[first, 31337], [], []⟩⟩

-- Scheduling the waiting receiver has no effect. Send and receive each move
-- the same complete row, including its untouched second word and epoch.
example : run [root, rx] = run [root] := rfl
example : storeAt beforeSend = some (payload 11 (.held .tx)) := rfl
example : storeAt sent = some (payload 11 .queued) := rfl
example : storeAt acquired = some (payload 11 (.held .rx)) := rfl
example : storeAt updated = some (payload 42 (.held .rx)) := rfl

private def finish (out : Language.Machine Word Rights × Store) :=
  (out.1.result?, out.2.ends, out.2.place, out.2.row.val, out.2.row.terminalIds)

-- The receiver rereads its store and returns the result to the parent.
example : (run (updated ++ [tx, tx, rx, rx, rx, root, root])).map finish =
    some (some (true, 42), {}, .retired, .vacant, [(17, 0)]) := rfl

-- A receive failure leaves the queued row pending until the receiver closes.
example : storeAt (sent ++ [failedRx]) = storeAt sent := rfl
example : (storeAt (sent ++ [failedRx, rx])).map (fun g => (g.place, g.row.terminalIds)) =
    some (.retired, [(17, 0)]) := rfl
example : (run (sent ++ [failedRx, rx, rx, tx, tx, root, root])).map finish =
    some (some (false, 0), {}, .retired, .vacant, [(17, 0)]) := rfl

-- Closing the peer first leaves the live buffer with the sender on failed
-- send. Its failure continuation closes its own end and disposes that row.
private def peerClosed := [root, failedRx, rx, tx, tx, tx]
example : (storeAt peerClosed).map (fun g => (g.ends, g.place, g.row.val, g.row.receipts)) =
    some (.sender, .held .tx, .owner 0 #[11, 31337], []) := rfl
example : (run (peerClosed ++ [tx, tx, rx, root, root])).map finish =
    some (some (false, 0), {}, .retired, .vacant, [(17, 0)]) := rfl

-- After transferring the row, this sender illegally rereads and increments
-- the receiver's cell. Bypassing the checker changes the value the receiver
-- subsequently reads by one, even though the receiver owns the bank.
private def staleSender : Language.Proc Ctx Op Rights :=
  {sender with blocks := sender.blocks.set 3 (emptyTx, .prim (.read .tx 0) 7 7) ++
    [(emptyTx, .prim (.write .tx 0 1) 8 8), (emptyTx, .prim (.close .tx) 4 4)]}
private def stale := [parent, staleSender, receiver]
example : Language.check (rules 2) stale = false := rfl
example : (run (updated ++ [tx, tx]) stale).map Prod.snd = some (payload 43 (.held .rx)) := rfl
example : (run (updated ++ [tx, tx, tx, tx, rx, rx, rx, root, root]) stale).map finish =
    some (some (true, 43), {}, .retired, .vacant, [(17, 0)]) := rfl

end Colang.Mobile.Examples
