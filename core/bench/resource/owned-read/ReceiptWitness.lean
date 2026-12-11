import Vive.Compiler.Load
import ReceiptCallers
import Lean.Elab.Deriving.FromToJson

open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine Vive.Core.OwnedRead

private def edit (source procedure old new : String) : Result String := do
  let [before, rest] := source.splitOn procedure | throw s!"expected one procedure {procedure}"
  let body :: after := rest.splitOn "\nend" | throw "missing procedure"
  let [left,right] := body.splitOn old | throw s!"expected one edit in {procedure}"
  return before ++ procedure ++ "\nend".intercalate ((left ++ new ++ right) :: after)

private inductive Observed where
  | absent
  | word (n : UInt64)
  | single (n : UInt64)
  | duty (gen : UInt64)
  | pending (gen : UInt64) (capacity : Nat) (words : List UInt64)
  | backing (capacity : Nat) (words : List UInt64)
  | view (words : List UInt64) (start stop : Nat)
  deriving BEq, Repr, Lean.ToJson

private def words (cells : Array Value) : Result (List UInt64) :=
  cells.toList.mapM fun | .word w => pure w | _ => throw "expected word backing"

private def observe : Option Value → Result Observed
  | none => pure .absent
  | some (.word n) => pure (.word n)
  | some (.record [.word n]) => pure (.single n)
  | some (.record [.record [.word g]]) => pure (.duty g)
  | some (.record [.record [.word g], .buffer cap xs]) => return .pending g cap (← words xs)
  | some (.buffer cap xs) => return .backing cap (← words xs)
  | some (.slice xs start stop) => return .view (← words xs) start stop
  | _ => throw "unexpected value in receipt fixture"

private def memory : Memory :=
  { attempts := 9, owners := 3, released := #[7,11], held := 1,
    regions := #[⟨#[1,5]⟩], hostReleased := #[("earlier",6)] }

private def memoryState (m : Memory) :=
  (m.attempts, m.owners, m.released, m.held, m.regions.map (·.data), m.hostReleased,
    m.vacantRegions.isEmpty, m.nextArena, m.arenas.isEmpty)

private inductive Entry where
  | ack | worker | publicTarget
  deriving BEq

private def runOne (p : Checked) (d : CheckedProc) (entry : Entry) (checkedGeneration zeroWrite : Bool)
    (gen received : UInt64) : Result String := do
  let view := Value.slice #[.word 88,.word 99] 1 2
  let permit := Value.record [.word gen]
  let duty := Value.record [permit]
  let backing := Value.buffer 4 #[.word 13,.word 21]
  let pending := Value.record [permit,backing]
  let receipt := Value.record [.word received]
  let inputs : Slots := if entry == .ack then #[some view,some duty,some receipt,none] else
    #[some view,some pending,some receipt,some (.word 47),none,none]
  let (stop,m) ← exec p {denyAttempt := some 10} 32 (frame d inputs) [] memory
  let .returned ok slots := stop | throw "unexpected receipt fault"
  let succeeds := !checkedGeneration || gen == received
  let result : List Observed := match entry,succeeds with
    | .ack,true => [.view [88,99] 1 2,.absent,.absent,.duty gen,.absent,.word received]
    | .ack,false => [.view [88,99] 1 2,.duty gen,.absent,.absent,.absent,.word received]
    | .worker,true => [.view [88,99] 1 2,.absent,.absent,.word 47,.single gen,
        .backing 4 [if zeroWrite then 0 else 47,21],.word received,.word 13]
    | .worker,false => [.view [88,99] 1 2,.pending gen 4 [13,21],.absent,.word 47,
        .absent,.absent,.word received,.absent]
    | .publicTarget,true => [.view [88,99] 1 2,.absent,.absent,.word 47,
        .backing 4 [if zeroWrite then 0 else 47,21],.duty gen,.absent]
    | .publicTarget,false => [.view [88,99] 1 2,.pending gen 4 [13,21],.absent,.word 47,
        .absent,.absent,.absent]
  let observed ← slots.toList.mapM observe
  unless ok == succeeds && observed == result && memoryState m == memoryState memory do
    throw s!"unexpected {d.decl.name} {gen}/{received}: {ok} {reprStr observed}"
  return s!"{d.decl.name}\t{gen}\t{received}\t{ok}\t{(Lean.toJson observed).compress}"

def main : IO Unit := do
  let source := include_str "protocol.vive"
  let guardLine := "  call matches p n else wrong\n"
  let target := "private proc take_target<P>"
  let badAck ← IO.ofExcept (edit source "proc late_ack in" guardLine "")
  let badTarget ← IO.ofExcept (edit source target guardLine "")
  let otherWrite ← IO.ofExcept (edit source target "  set written value\n" "  set written 0\n")
  for (name,src,ackGuard,targetGuard,zeroWrite) in [
      ("original",source,true,true,false), ("no-ack-guard",badAck,false,true,false),
      ("no-target-guard",badTarget,true,false,false), ("other-success-write",otherWrite,true,true,true)] do
    let p ← IO.ofExcept (Vive.Compiler.fromFiles {texts := [("protocol.vive",src)]})
    let some _ := receiptMatcher? p | throw (IO.userError "missing checked comparison")
    let ack ← IO.ofExcept (findProc p "late_ack")
    let take ← IO.ofExcept (findProc p "take_target")
    let targetFirst ← IO.ofExcept (findProc p "target_first")
    let a := (refusalRoute? ack 5 [4]).isSome
    let t := (refusalRoute? take 6 [4,5]).isSome
    let publicGuard := (targetCall? p targetFirst).isSome
    unless a == ackGuard && t == targetGuard && publicGuard == targetGuard do
      throw (IO.userError s!"wrong caller witnesses for {name}: {a}/{t}/{publicGuard}")
    IO.println s!"provider\t{name}\tchecked\tack={a}\ttarget={t}\tpublicTarget={publicGuard}"
    for (g,n) in ([(0,0),(18446744073709551615,18446744073709551615),(0,1),(1,0),
        (18446744073709551615,0),(0,18446744073709551615)] : List (UInt64 × UInt64)) do
      for (d,entry,checkedGeneration) in [(ack,Entry.ack,ackGuard),(take,.worker,targetGuard),
          (targetFirst,.publicTarget,targetGuard)] do
        IO.println s!"{name}\t{← IO.ofExcept (runOne p d entry checkedGeneration zeroWrite g n)}"
