import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Frontend
import Vive.Core.Run

open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine

private def checkpoint (name : String) : Bool :=
  ["fixture_ready","submit","cancel","acknowledge","target_first","late_ack",
    "target_alone","target_after_ack","duplicate_ack","stop_observing","recycle"].contains name

private def sourceCall? (d : CheckedProc) (pc : Nat) : Option String := do
  let line ← d.decl.body[pc]?
  let "call" :: name :: _ := line.words | none
  return name

private def live? (f : Frame) (name : String) : Option Value := do
  let i ← f.proc.decl.slots.findIdx? (·.name == name)
  (← f.slots[i]?)

private def payload (v : Value) : Option UInt64 := do
  let .buffer 1 elements := v | none
  let some (Value.word w) := elements[0]? | none
  if elements.size == 1 then some w else none

private def state (v : Value) : Option (UInt64 × Option UInt64) := do
  match v with
  | .record [.record [.word gen], v] => return (gen, some (← payload v))
  | .record [.record [.word gen]] => return (gen, none)
  | _ => none

private def snapshot (f : Frame) (event : String) (ok : Bool) : Result String := do
  let live := ["ready","op","both","after","late","done"].filterMap fun name =>
    (live? f name).map (name,·)
  let states ← live.mapM fun (name,value) => do
    let some item := state value | throw s!"invalid representation for live {name}"
    return (name,item)
  let caller ← match live? f "data" with
    | none => pure none
    | some v => match payload v with
      | some n => pure (some n)
      | none => throw "invalid live caller buffer"
  let (phase,g,inside) ← match states with
    | [] => pure ("retired","-",none)
    | [(name,gen,word)] => pure (name,toString gen,word)
    | _ => throw "more than one live phase"
  let (owner,w) ← match caller,inside with
    | some n,none => pure ("caller",n)
    | none,some n => pure ("operation",n)
    | _,_ => throw "expected exactly one backing owner"
  return String.intercalate "\t" [event,toString ok,phase,owner,g,toString w]

private def run (p : Checked) (root : CheckedProc) (fuel : Nat) (f : Frame) (stack : List Continuation)
    (m : Memory) (rows : Array String) : Result (Array String) := do
  match fuel with
  | 0 => throw "unexpected trace fuel exhaustion"
  | remaining+1 =>
    let here := f.proc.decl.name
    let instr := f.proc.code[f.pc]?
    match ← advance p {} f stack m with
    | .stop (.fault reason) _ => throw reason
    | .stop (.returned ok _) _ =>
      unless ok do throw "unexpected probe refusal"
      return rows
    | .next next rest mem =>
      let event := match instr with
        | some (.ret ok) =>
          match stack with
          | [k] => if next.proc.decl.name == "probe" then
                ((sourceCall? root k.caller.pc).filter checkpoint).map (·,ok)
              else none
          | _ => none
        | some (.step (.exchange ..) yes _) =>
          if stack.isEmpty && here == "probe" then some ("caller_exchange",next.pc == yes)
          else none
        | _ => none
      let rows ← match event with
        | none => pure rows
        | some (name,ok) => pure (rows.push (← snapshot next name ok))
      run p root remaining next rest mem rows

def main : List String → IO Unit
  | [source, "layout"] => do
    let parsed ← Vive.Compiler.load source
    let root ← IO.ofExcept (findProc parsed "probe")
    let p ← IO.ofExcept (lowerKeys parsed "probe")
    let d ← IO.ofExcept (findProc p "probe")
    for (slot,i) in d.decl.slots.zipIdx do IO.println s!"slot\t{i}\t{slot.name}"
    for (ins,pc) in d.code.toList.zipIdx do
      match ins with
      | .step (.call ..) _ _ =>
        if let some name := sourceCall? root pc then IO.println s!"call\t{pc}\t{name}"
      | .step (.exchange ..) _ _ => IO.println s!"exchange\t{pc}\tcaller_exchange"
      | _ => pure ()
  | [source] => do
    let parsed ← Vive.Compiler.load source
    let root ← IO.ofExcept (findProc parsed "probe")
    let p ← IO.ofExcept (lowerKeys parsed "probe")
    let d ← IO.ofExcept (findProc p "probe")
    for mode in [0:8] do
      for gen in ([0,1,4294967296,18446744073709551614,18446744073709551615] : List UInt64) do
        let args : Slots := #[some (.word mode.toUInt64), some (.word gen), none, none, none, none]
        let rows ← IO.ofExcept (run p root 1000 (frame d args) [] {} #[])
        for row in rows do IO.println s!"{mode}\t{gen}\t{row}"
  | _ => throw (IO.userError "expected a checked probe source")
