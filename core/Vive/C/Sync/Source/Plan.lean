-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Graph

/-! Certify the authority-free source client’s prefix, both launch choices, all worker interaction endpoints, and final caller release and return. Each call sequence records the exact number of ordinary typed instructions needed between requests. -/
namespace Vive.C.Sync.Source

open Core.Reference
open Interleaving
open Native (Recipe)
open Joined (Config)
variable {p : Core.Checked}

abbrev Ref := Segments.ProcRef
abbrev Path (start : Cursor p) (rs : List Recipe) := Segments.Path env start (demands rs)
private def parameters : Frame := #[.vacant]
def root (proc : Ref p) : Cursor p := .first proc parameters
def value : Option UInt64 → Field | none => .vacant | some n => .word (.lit n)
def published (v : Option UInt64) : Head p → Bool
  | .active _ => false
  | .returned tag slots => decide (tag = v.isSome ∧ slots[0]? = some (value v))

structure Answer (c : Cursor p) (rs : List Recipe) (out : Option UInt64) where
  route : Path c rs
  ends : published out route.last

def path (c : Cursor p) (rs : List Recipe) : Core.Result (Path c rs) :=
  (Segments.path? (reader p) c (demands rs)).elim (.error "missing a scheduled provider operation") .ok

def answer (c : Cursor p) (rs : List Recipe) (out : Option UInt64) : Core.Result (Answer c rs out) := do
  let route ← path c rs
  if ends : published out route.last then return ⟨route,ends⟩
  throw "expected a matching scheduled status and output"

abbrev Fork (c : Cursor p) := Segments.Fork c
abbrev pathLeft {c : Cursor p} (f : Fork c) := Segments.walk (reader p) f.first
abbrev pathRight {c : Cursor p} (f : Fork c) := Segments.walk (reader p) f.second
def pair {c : Cursor p} (f : Fork c) : Team p := ⟨(pathLeft f).head,(pathRight f).head⟩

structure Plan (proc : Ref p) (cfg : Config) (seed : UInt64) where
  ungranted : proc.body.decl.capabilities.entry.used = false
  vacant : VacantLocals proc.body proc.body.decl.locals.length
  denied : Answer (root proc) Recipe.denial none
  undone : Answer (root proc) (Recipe.undo seed) none
  opened : Path (root proc) (Recipe.opening seed)
  suspended : Cursor p
  gate : opened.last = .active suspended
  fork : Fork suspended
  refused : Answer fork.refused Recipe.closing (some 0)
  end_ : Last
  closure : Closure cfg seed (pair fork) end_
  joined : Answer (fork.returns true false end_.left end_.right) (Recipe.after_ cfg) (some cfg.final_)

def certify (proc : Ref p) (cfg : Config) (seed : UInt64) : Core.Result (Plan proc cfg seed) := do
  unless proc.body.decl.args.length == parameters.size do throw "expected a single result slot"
  if ok : proc.body.decl.capabilities.entry.used = false ∧ VacantLocals proc.body proc.body.decl.locals.length then
    let cur := root proc
    let denied ← answer cur Recipe.denial none
    let undone ← answer cur (Recipe.undo seed) none
    let opened ← path cur (Recipe.opening seed)
    match gate : opened.last with
    | .returned .. => throw "expected a conditional launch after both handle pairs were acquired"
    | .active a =>
      let some f := Segments.fork? a | throw "expected a conditional fork with independent captures"
      let refused ← answer f.refused Recipe.closing (some 0)
      let t := pair f
      let some end_ := ending cfg seed t | throw "expected one success and one cancellation after the handshake"
      let some closed := Joined.Network.certify (finished end_) (edge cfg seed) ⟨.entry,t⟩ (Segments.size p)
        | throw "actor paths are outside the handshake"
      let joined ← answer (f.returns true false end_.left end_.right) (Recipe.after_ cfg) (some cfg.final_)
      return ⟨ok.1,ok.2,denied,undone,opened,a,gate,f,refused,end_,closed,joined⟩
  else throw "expected a caller with vacant locals and no protocol grants"

end Vive.C.Sync.Source
