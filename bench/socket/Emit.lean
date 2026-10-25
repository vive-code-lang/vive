import Colang.Socket
import Lean.Data.Json

/-! Export the actual erased source and the socket model's observations for
    three operating-system runs. The adapter supports the instructions used by
    these procedures. Unsupported instructions fail export. -/
open Lean (Json toJson)
open Colang

private def array (xs : List Json) : Json := Json.arr xs.toArray
private def side : Channel.Side → Nat | .tx => 0 | .rx => 1
private def bytes (xs : List UInt8) : Json := toJson (xs.map UInt8.toNat)

private def operand : Socket.Op → String × Json
  | .prepare xs => ("prepare", bytes xs)
  | .reply => ("reply", .null)
  | .more => ("more", .null)
  | .equalsInput xs => ("equalsInput", bytes xs)
  | .wasEOF => ("wasEOF", .null)
  | .send s => ("send", toJson (side s))
  | .recv s n => ("recv", array [toJson (side s), toJson n])
  | .shutdownWrite s => ("shutdownWrite", toJson (side s))
  | .close s => ("close", toJson (side s))

private def instruction : Language.Instr Socket.Op Channel.Rights → IO Json
  | .prim op yes no =>
    let (name, arg) := operand op
    pure <| array [.str name, arg, toJson yes, toJson no]
  | .fork k l r yes no => pure <| array [.str "fork", array [toJson k.tx, toJson k.rx, toJson l, toJson r],
      toJson yes, toJson no]
  | .ret ok => pure <| array [.str "ret", toJson ok, toJson 0, toJson 0]
  | _ => throw (IO.userError "unsupported instruction in socket probe")

private def turn (t : Language.Turn Socket.Event) : IO Json := do
  let path : Int := match t.path with | [] => -1 | [true] => 0 | [false] => 1 | _ => -2
  match t.env with
  | .ready n => pure <| array [toJson path, toJson n, .str "ready"]
  | .cancel => pure <| array [toJson path, toJson 0, .str "cancel"]
  | _ => throw (IO.userError "unsupported native probe event")

private def root : Language.Turn Socket.Event := {env := .ready 8}
private def tx := {root with path := [true]}
private def rx := {root with path := [false]}
private def pump := (List.replicate 24 [tx,rx]).flatten

private def machineView : Language.Machine Socket.Local Channel.Rights → Json
  | .active f pc _ => array [.str "active",toJson f,toJson pc]
  | .returned ok _ => array [.str "returned",toJson ok]
  | .joining _ _ _ _ l r => array [.str "fork",machineView l,machineView r]
  | .calling .. => .str "unsupported call"

private def snapshot (m : Language.Machine Socket.Local Channel.Rights) (g : Socket.Pair) : Json :=
  Json.mkObj [("control",machineView m),("sent",array [bytes g.forward.sent,bytes g.reverse.sent]),
    ("received",array [bytes g.forward.received,bytes g.reverse.received]),
    ("closed",toJson [g.closes.count .tx,g.closes.count .rx]),("fin",toJson [g.forward.fin,g.reverse.fin])]

private def prefixes (img : Language.Image Socket.Op Channel.Rights)
    (m : Language.Machine Socket.Local Channel.Rights) (g : Socket.Pair) :
    List (Language.Turn Socket.Event) → IO (List Json)
  | [] => pure []
  | e :: tail => do
    let some (m',g') := Language.step Socket.runtime img e m g | throw (IO.userError "raw prefix fault")
    return snapshot m' g' :: (← prefixes img m' g' tail)

private def emitCase (name : String) (payload : List UInt8) (ts : List (Language.Turn Socket.Event)) : IO Json := do
  let p := Socket.Examples.echo payload
  unless Language.check Socket.rules p do throw (IO.userError "unchecked socket source")
  let img := Language.erase p
  let tables ← img.mapM (fun body => return array (← body.mapM instruction))
  let some (m,g) := Language.run Socket.runtime img (.active 0 0 {}) {} ts |
    throw (IO.userError "raw socket fault")
  let some (out,_) := m.result? | throw (IO.userError "schedule did not finish")
  let expected := Json.mkObj [
    ("result",toJson out), ("sent",array [bytes g.forward.sent, bytes g.reverse.sent]),
    ("received",array [bytes g.forward.received, bytes g.reverse.received]),
    ("closed",toJson [g.closes.count .tx,g.closes.count .rx])]
  return Json.mkObj [("name",.str name), ("image",array tables), ("turns",array (← ts.mapM turn)),
    ("expected",expected), ("checkpoints",array (← prefixes img (.active 0 0 {}) {} ts))]

def main : IO Unit := do
  let startup := [root,rx,tx,tx,{tx with env := .ready 1},rx]
  let cases ← [emitCase "echo" [11,29] (startup ++ pump), emitCase "early-eof" [11] ([root] ++ pump),
    emitCase "cancel" [11,29] ([root,{rx with env := .cancel},rx,rx] ++ pump)].mapM id
  IO.println (Json.mkObj [("cases",array cases)]).compress
