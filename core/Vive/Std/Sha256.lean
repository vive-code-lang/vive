import Vive.Values.Optimize.WordCircuit.Execute
import Vive.Values.Optimize.BoundedCopy

/-! Recognize the SHA-256 round circuit over a mutable view. The lookup table
    is a parameter of the circuit. Its values, worker names and local slot
    numbers need not agree with a particular library. -/
namespace Vive.Std.Sha256

open Vive.Values Vive.Values.WordCircuit

private def rotate (x : Word) (n : Nat) : Build Word := do
  let a ← binary .shr x (← literal n.toUInt64)
  let b ← binary .shl x (← literal (32-n).toUInt64)
  truncate (← binary .bor a b)

private def mix (x : Word) (i j k : Nat) (shift : Bool) : Build Word := do
  let first ← binary .xor (← rotate x i) (← rotate x j)
  let last ← if shift then binary .shr x (← literal k.toUInt64) else rotate x k
  binary .xor last first

private def schedule (ring : Array Word) (j : Nat) : Build Word := do
  let x ← binary .add ring[j]! (← mix ring[(j+1)%16]! 7 18 3 true)
  let y ← binary .add x ring[(j+9)%16]!
  truncate (← binary .add y (← mix ring[(j+14)%16]! 17 19 10 true))

private def choose (e f g : Word) : Build Word := do
  let delta ← binary .xor f g
  let selected ← binary .band delta e
  binary .xor selected g

private def majority (a b c : Word) : Build Word := do
  let delta ← binary .xor a b
  let one ← binary .band delta c
  let both ← binary .band a b
  binary .xor one both

private def firstSum (e f g h msg k : Word) : Build Word := do
  let sigma ← mix e 6 11 25 false
  let choice ← choose e f g
  let a ← binary .add sigma choice
  let b ← binary .add a h
  let c ← binary .add b msg
  binary .add c k

private def round (s : Array Word) (msg k : Word) : Build (Array Word) := do
  let t ← firstSum s[4]! s[5]! s[6]! s[7]! msg k
  let sigma ← mix s[0]! 2 13 22 false
  let maj ← majority s[0]! s[1]! s[2]!
  let u ← binary .add sigma maj
  let a ← truncate (← binary .add t u)
  let e ← truncate (← binary .add s[3]! t)
  return #[a,s[0]!,s[1]!,s[2]!,e,s[4]!,s[5]!,s[6]!]

private def compression (initial : Array Word) : Build (Array Word) := do
  let mut s := initial.extract 0 8
  let mut ring := initial.extract 10 26
  for i in [:64] do
    let j := i%16
    if i ≥ 16 then ring := ring.set! j (← schedule ring j)
    s ← round s ring[j]! (← input (initial.size+i))
  let mut memory := initial
  for i in [:8] do
    memory := memory.set! i (← truncate (← binary .add s[i]! initial[i]!))
  for i in [:16] do memory := memory.set! (10+i) ring[i]!
  return memory

private def candidate (p : CheckedProc) : Bool := Id.run do
  let [arg] := p.decl.args | return false
  unless arg.ty == .mutbytes && arg.live && p.decl.foreignSymbol.isNone do return false
  let first := p.code.findIdx fun ins => match ins with
    | .step (.set _ (.lit _)) .. => false
    | _ => true
  for i in [:8] do
    let some (.step (.byteLoad _ 0 (.lit pos) .u32be) ..) := p.code[first+i]? | return false
    unless pos.toNat == 4*i do return false
  return true

/-- On failure or a short view the checked body remains available. The
    accepted trace accounts for all 26 words, including the unchanged count
    and the sixteen final words left in the caller's schedule. -/
def find? (program : Checked) (proc : CheckedProc) : Option (Array UInt64) := do
  guard (candidate proc)
  matchTableKernel? program proc 26 64 32768 compression

/-- A complete 64-byte message fills the schedule before calling the checked
    compression worker. The caller resumes at the start of that schedule. -/
def streamCallee? {p : CheckedProc} (site : BoundedCopy.Site p) : Option String := do
  let call ← BoundedCopy.blockCall? site
  guard (call.start == 40 && call.stop == 104)
  return call.callee

end Vive.Std.Sha256

