-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Storage

namespace Vive.C.Objects
open Scalar (Place)
abbrev Memory := Array ByteArray

def Script.fits (width : α → Nat) (room : Nat) (script : Script α) :=
  (script.run []).all fun (off,x) => off+width x ≤ room

/-- Partial evaluation records undefined storage accesses as none.
    A defined jump to the refusal label is an ordinary exit. -/
def Copies.exec (xs : Copies) (src dst : ByteArray) (from_ to_ width : Nat) : Option ByteArray := do
  guard (from_+width ≤ src.size && to_+width ≤ dst.size && xs.fits id width)
  return xs.apply src dst from_ to_

def Checks.exec (xs : Checks) (src : ByteArray) (base width : Nat) : Option Bool := do
  guard (base+width ≤ src.size && xs.fits Check.width width)
  return xs.apply src base

def fill (env : Inputs α) (mem : Memory) (dst src : Place) (n : Nat) (yes : String) : Option (Exit α) := do
  let xs ← (List.range n).mapM (fun _ => env.element src)
  return assign mem yes dst (.array xs)

def window (mem : Memory) (dst : Place) (v : View) (base off count : UInt64)
    (width alignment : Nat) (mode : Core.ObjectShape.OpenMode) (yes no : String) : Option (Exit α) := do
  guard (0 < width && width < 2^64 && 0 < alignment && alignment < 2^64)
  return match v.opening base off count width alignment mode with
    | some child => assign mem yes dst (.descriptor child)
    | none => refuse mem no

def project (mem : Memory) (dst : Place) (v : View) (index : UInt64) (width : Nat)
    (tests : Checks) (offset count : Nat) (yes no : String) : Option (Exit α) := do
  if index ≥ v.length then return refuse mem no
  let data ← mem[v.region]?
  let pos := (v.position index width).toNat
  unless ← tests.exec data pos width do return refuse mem no
  return assign mem yes dst (.descriptor (v.project index width offset count))

def read (mem : Memory) (dst : Place) (v : View) (index : UInt64) (width : Nat)
    (moves : Copies) (tests : Checks) (yes no : String) (local_ : Nat → UInt8) : Option (Exit α) := do
  if index ≥ v.length then return refuse mem no
  let pos := (v.position index width).toNat
  let v ← moves.exec (← mem[v.region]?) (buffer width local_) pos 0 width
  unless ← tests.exec v 0 width do return refuse mem no
  return assign mem yes dst (.inline v)

def write (mem : Memory) (v : View) (index : UInt64) (width : Nat) (moves : Copies)
    (src : Unit → Option ByteArray) (yes no : String) : Option (Exit α) := do
  if index ≥ v.length then return refuse mem no
  let pos := (v.position index width).toNat
  let bytes ← moves.exec (← src ()) (← mem[v.region]?) 0 pos width
  return save mem yes v.region bytes

def Command.exec (env : Inputs α) (mem : Memory) : Command → Option (Exit α)
  | .reborrow dst src yes => do return assign mem yes dst (.descriptor (← env.descriptor src))
  | .fill dst src n yes => Objects.fill env mem dst src n yes
  | .window dst src off count width alignment mode yes no => do
    let v ← env.descriptor src
    Objects.window mem dst v (env.address v.region) (← env.word off) (← env.word count) width alignment mode yes no
  | .project dst g width checks offset count yes => do
    Objects.project mem dst (← env.descriptor g.view) (← env.word g.index) width checks offset count yes g.failure
  | .read dst g width moves checks yes => do
    Objects.read mem dst (← env.descriptor g.view) (← env.word g.index) width moves checks yes g.failure env.uninitialized
  | .write src g width stage moves yes => do
    Objects.write mem (← env.descriptor g.view) (← env.word g.index) width moves (fun _ => env.bytes src stage) yes g.failure

def execText (ctx : Context) (text : String) (env : Inputs α) (mem : Memory) : Option (Exit α) :=
  (recover ctx text).bind (Command.exec env mem)

end Vive.C.Objects
