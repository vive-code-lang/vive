-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Prefix.Tile
import Vive.C.Views.Lanes.Shape
import Vive.Core.Native.ScalarC.Words

/-! Identify the physical update of the current byte. An optional
    zero-cursor branch uses the loaded byte without an update. -/
namespace Vive.C.Views.Prefix
open Lanes (word number)
open Scalar (Place Expr)
open Core.Native.ScalarC.Workers (small wordBinary)

structure Fields where
  view : Nat
  cursor : Nat
  state : Nat
  sample : Nat
  work : Nat

abbrev Fields.bound (f : Fields) (w : Worker) (p : Plan) (src tmp : Place) :=
  view? w.vars p.window.source true = some f.view ∧
  word? w.vars p.window.cursor = some f.cursor ∧ word? w.vars p.state = some f.state ∧
  number? w.vars src = some f.sample ∧ number? w.vars tmp = some f.work ∧
  w.params.length ≤ f.sample ∧ w.params.length ≤ f.work ∧
  [f.cursor,f.state,f.sample,f.work,f.view].Nodup ∧
  [f.cursor,f.state,f.sample,f.work].all (fun i => p.window.limit.away w.vars i)

abbrev Plan.below (p : Plan) := Expr.binary .lt (word p.window.cursor) p.window.limit.expr
abbrev Plan.zero (p : Plan) := Expr.binary .eq (word p.window.cursor) (number 0)
abbrev Plan.zeroLeft (p : Plan) := Expr.binary .eq (number 0) (word p.window.cursor)
abbrev Plan.inc (p : Plan) := Expr.binary .add (word p.window.cursor) (number 1)
abbrev Plan.within (p : Plan) := Expr.binary .lt (word p.window.cursor) (word (.field p.window.source "len"))
def Relation.expr (c : Relation) (z x : Expr) :=
  Expr.wordSelect (c.test Core.Native.ScalarC.Workers.compare z x) (number c.yes) (number c.no)

def Plan.value (p : Plan) (x : Place) :=
  match p.relation with
  | some c => c.expr (word p.state) (.cast .u64 (word x))
  | none => wordBinary p.update (small (word p.state)) (small (word x))

def Plan.masked (p : Plan) (tmp : Place) :=
  match p.relation with
  | some _ => Expr.cast .u64 (word tmp)
  | none => Expr.binary .band (small (word tmp)) (small (number 255))

abbrev access (p : Plan) (t : Transfer) :=
  t.view = p.window.source ∧ t.index = word p.window.cursor

structure Branch where
  special : String
  after_ : String
  regular : String
  join_ : String

abbrev Branch.fork (b : Branch) (w : Worker) (p : Plan) (sample : Place) (at_ finish : String) :=
  if p.start = .carry then at_ = b.regular ∧ b.join_ = finish
  else
    (w.fetch at_ = some (.branch p.zero b.special b.regular) ∨
      w.fetch at_ = some (.branch p.zeroLeft b.special b.regular)) ∧
    w.fetch b.special = some (.assign p.state (.cast .u64 (word sample)) b.after_) ∧
    (if b.join_ = finish then w.fetch b.after_ = some (.jump finish)
     else b.after_ = finish ∧ w.fetch b.join_ = some (.jump finish))

structure Path where
  fields : Fields
  src : Place
  tmp : Place
  go : String
  read : String
  stop : String
  fail : String
  branch : Branch
  finish : String
  take : Transfer
  put : Transfer
  check : Option Expr
  maskAt : String
  back : String
  result : Place
  done : String

structure Seen (w : Worker) (p : Plan) (k : Path) : Prop where
  net : p.valid
  pos : k.fields.bound w p k.src k.tmp
  head : w.fetch p.fallback = some (.branch p.below k.go k.stop)
  enter : w.fetch k.go = some (.jump k.read)
  load : w.fetch k.read = some (.byte k.check k.take)
  takes : access p k.take ∧ k.take.action = .load k.src
  guarded : k.check = none ∨
    k.check = some p.within ∧ k.take.failure = some k.fail ∧ w.fetch k.fail = some (.ret false)
  fork : k.branch.fork w p k.src k.take.success k.finish
  reduce : w.fetch k.branch.regular = some (.assign k.tmp (p.value k.src) k.maskAt)
  mask : w.fetch k.maskAt = some (.assign p.state (p.masked k.tmp) k.branch.join_)
  store : w.fetch k.finish = some (.byte none k.put)
  puts : access p k.put ∧ (k.put.action = .store (word p.state) ∨
    p.start = .carry ∧ k.put.action = .store (p.masked k.tmp))
  inc : w.fetch k.put.success = some (.assign p.window.cursor p.inc k.back)
  next : w.fetch k.back = some (.jump p.fallback)
  leave_ : w.fetch k.stop = some (.assign k.result (word p.state) k.done)
  ret : w.fetch k.done = some (.ret true)

instance : Decidable (Seen w p k) := decidable_of_iff _ <| Iff.symm ⟨
  fun r =>
    And.intro r.net <| And.intro r.pos <| And.intro r.head <| And.intro r.enter <|
    And.intro r.load <| And.intro r.takes <| And.intro r.guarded <| And.intro r.fork <|
    And.intro r.reduce <| And.intro r.mask <| And.intro r.store <| And.intro r.puts <|
    And.intro r.inc <| And.intro r.next <| And.intro r.leave_ r.ret,
  by rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩; constructor <;> assumption⟩

end Vive.C.Views.Prefix
