-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.Blocks
import Vive.C.Service.Body.Parser.Selection

namespace Vive.C.Objects.Machine
open Scalar (Tokens)

/-- Each optional entry belongs to the corresponding declared local. -/
structure Initialized where
  code : Code
  values : List (Option (Array UInt8))

private def initializers : Nat → Tokens → Option (List (Variable × Option (Array UInt8)) × Tokens)
  | n+1,.name "vv_bytes" :: .name name :: ts => do
    guard (Scalar.Lexer.identifier name)
    let (data,tail) ← Service.Body.Parser.byteInitializer ts
    let (vars,tail) := Parser.declarations.locals tail
    let (more,rest) ← initializers n tail
    return ((⟨"vv_bytes",name,false,false⟩,some data) :: vars.map (·,none) ++ more,rest)
  | _,ts => some ([],ts)

def Initialized.parseWith (defs : Support) (text : String) : Option Initialized := do
  let ts ← (Scalar.Lexer.functionSource text).bind Service.Body.Parser.tokens
  guard (ts[2]? == some (.name "bool"))
  let (w,ls) ← Scalar.Parser.parseWorkerParts Parser.declarations
    (fun _ ts => initializers ts.length ts) (fun ts => Parser.packet ts) text (fun _ => some ts)
  let values := List.replicate w.locals.length none ++ ls.map Prod.snd
  let w := {w with locals := w.locals ++ ls.map Prod.fst}
  guard (decide ((w.vars.map Variable.name).Nodup ∧ (w.blocks.map Prod.fst).Nodup))
  return ⟨build defs false w,values⟩

def Initialized.find (u : TranslationUnit) (name : String) :=
  let ctx := support u.declarations
  u.definitions.findSome? fun text => (parseWith ctx text).filter (·.code.worker.name == name)

structure Literal where
  region : Nat
  data : Array UInt8

def Literal.view (e : Literal) : View := ⟨e.region,0,e.data.size.toUInt64⟩
def Literal.datum (e : Literal) : Datum := .descriptor e.view

/-- The caller proposes region numbers. Only the parsed C initializer
    supplies the bytes and length of a local descriptor. -/
def Initialized.locals (w : Initialized) (regions : List Nat) : Array (Option Literal) :=
  (regions.zipWith (fun i data => data.map (fun bytes => Literal.mk i bytes)) w.values).toArray

def literals (locals : Array (Option Literal)) : Slots := locals.map (·.map Literal.datum)

def Initialized.frame (w : Initialized) (regions : List Nat) (pool : Array (Array UInt8)) (extra : Memory) (args : Slots) : Frame :=
  ⟨w.code.worker.entry,args ++ literals (w.locals regions),pool.map ByteArray.mk ++ extra⟩

/-- Only a typed window opened on bytes can test an absolute address. -/
def Block.relative : Block → Bool
  | .object (.window _ _ _ _ _ _ .fromBytes ..) => false
  | _ => true

private theorem relative_block {b : Block} (h : b.relative) :
    b.eval vs s m x = b.eval vs s m y := by
  cases b <;> try rfl
  case object c =>
    cases c <;> try rfl
    case window d p off n size align mode yes no =>
      cases mode <;> first | contradiction | rfl

def Code.relative (w : Code) := w.blocks.all (fun (_,b) => b.all Block.relative)

theorem relative_run {w : Code} {frame : Frame} (ok : w.relative) (x y : Bases) :
    execute w x n frame = execute w y n frame := by
  have move (t : Frame) : step w x t = step w y t := by
    unfold step
    cases hit : w.fetch t.label with
    | none => rfl
    | some b =>
      have yes : w.blocks.lookup t.label = some (some b) := by
        unfold Code.fetch at hit
        cases e : w.blocks.lookup t.label <;> simp_all
      obtain ⟨as,bs,loc,_⟩ := List.lookup_eq_some_iff.mp yes
      have inside := (List.all_eq_true.mp ok) (t.label,some b) (by rw [loc]; simp)
      change b.relative = true at inside
      simp only [Option.some_bind,relative_block (x := x) (y := y) inside]
  induction n generalizing frame with
  | zero => rfl
  | succ n ih =>
    rw [execute,execute,move]
    cases step w y frame <;> first | rfl | exact ih

end Vive.C.Objects.Machine
