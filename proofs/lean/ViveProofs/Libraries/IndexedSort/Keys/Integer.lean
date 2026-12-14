-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Traversal
import ViveProofs.Libraries.IndexedSort.Keys.Order

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library
open ViveProofs.Objects.Window (Loaded)
open Vive.Compiler.Correspondence

namespace Keys.Integer

def convert (r : IntRep) : IntOp := ⟨.bits,r,.word⟩
def bits (r : IntRep) (x : Value) := intWord (r.decode (value x))

theorem eval (r : IntRep) (x : Value) : (convert r).eval (value x) 0 = some (bits r x) :=
  congrArg some (IntRep.encode_decode64 false (bits r x))

inductive Plain : Value → Prop
  | word (n) : Plain (.word n)
  | octet (n) : Plain (.octet n)

theorem loaded (h : Loaded (.scalar (.integer d)) x) : Plain x := by
  obtain ⟨bs,off,h⟩ := h
  obtain ⟨_,typed,_⟩ := ObjectCodec.read_carrier h
  cases typed with
  | int kind _ _ _ =>
    cases Option.some.inj kind
    unfold integerValue
    split <;> constructor

theorem Plain.read (h : Plain v) (slot : liveAt s i = .ok v) : readInteger s (.reg i) = .ok (value v) := by
  cases h <;> simp [readInteger,slot,bind,pure,Except.bind,Except.pure,value,ObjectCodec.raw?]

theorem decoded (r : IntRep) (x : Value) : r.decode (bits r x) = r.decode (value x) := by
  apply Arithmetic.decode_exact
  rw [Arithmetic.decode_eq]
  exact Arithmetic.represent_range _ _

private def linear (ops : List Op) : List Instr :=
  ops.zipIdx.map (fun (op,i) => .step op (i+1) (i+1))

def code (r : IntRep) (borrowed := true) : List Instr :=
  linear (Traversal.integerRelation r borrowed true) ++ [.ret true]

def equalCode (r : IntRep) (borrowed := true) : List Instr :=
  linear (Traversal.integerRelation r borrowed false) ++
    if borrowed then [.ret true] else [.step (.cmp .eq (.reg 2) (.lit 1)) 3 4,.ret true,.ret false]

def operands (borrowed : Bool) (x y : Value) (initial : UInt64) : Slots :=
  if borrowed then pair x y initial else #[some x,some y,word initial]

variable {s : Bank}

private theorem project (site : q.code[pc]? = some (.step op yes no)) (i : Nat) (x : Value)
    (read : runOp pol (packed n s) m op = .ok ⟨true,packed n (s.set i (some x)),m⟩)
    (next : At p pol q n yes m (s.set i (some x)) P) : At p pol q n pc m s P := At.advance site read next

private theorem compute (site : q.code[pc]? = some (.step (.scalar i (.integer op a b)) yes no))
    (left : readInteger (packed n s) a = .ok x) (right : readInteger (packed n s) b = .ok y)
    (result : op.eval x y = some v) (dst : op.dst = .word)
    (update : (packed n s).set! i (word v) = packed n (s.put i v))
    (next : At p pol q n yes m (s.put i v) P) : At p pol q n pc m s P := by
  refine At.write site i v ?_ next
  simp [runOp,scalarResult,left,right,result,dst,show integerValue .word v = .word v from rfl,
    bind,pure,Except.bind,Except.pure,update,-Array.set!_eq_setIfInBounds]

theorem readBits (site : q.code[pc]? = some (.step (.scalar i (.integer (convert r) (.reg src) (.lit 0))) yes no))
    (x : Value) (ok : Plain x) (live : liveAt (packed n s) src = .ok x)
    (update : (packed n s).set! i (word (bits r x)) = packed n (s.put i (bits r x)))
    (next : At p pol q n yes m (s.put i (bits r x)) P) : At p pol q n pc m s P :=
  compute site (ok.read live) rfl (eval r x) rfl update next

theorem compare (body : Body q (code r borrowed) (if borrowed then 4 else 2)) (left : Plain x) (right : Plain y) :
    ∃ fuel tag, Returns p pol fuel (Machine.frame q (operands borrowed x y 1)) m true
      (operands borrowed x y tag) m ∧ Rank (integerOrder r) x y tag := by
  let a := r.decode (value x)
  let b := r.decode (value y)
  let inclusive : UInt64 := if b ≤ a then 1 else 0
  let strict : UInt64 := if b < a then 1 else 0
  let tag := strict + inclusive
  have le : (IntOp.mk .le r .word).eval (value y) (value x) = some inclusive := by
    dsimp [IntOp.eval,inclusive,a,b]; split <;> rfl
  have lt : (IntOp.mk .lt r .word).eval (value y) (value x) = some strict := by
    dsimp [IntOp.eval,strict,a,b]; split <;> rfl
  have rank : Rank (integerOrder r) x y tag := by
    refine ⟨?_,show tag ≠ 2 ↔ a ≤ b from ?_,show tag ≠ 0 ↔ b ≤ a from ?_⟩
    all_goals unfold tag strict inclusive; split <;> split <;> simp <;> omega
  let result := operands borrowed x y tag
  suffices run : Produces p pol (Machine.frame q (operands borrowed x y 1)) m (Post.exact true result m) by
    obtain ⟨fuel,ran⟩ := run.returns
    exact ⟨fuel,tag,ran,rank⟩
  let bank := if borrowed then Words.bank x y 1 else ((Bank.empty.set 0 (some x)).set 1 (some y)).put 2 1
  refine Produces.start body (n := if borrowed then 7 else 5) (s := bank) ?_ (by cases borrowed <;> rfl)
  cases borrowed
  case' true =>
    refine project (body.site _) 5 x rfl ?_
    refine project (body.site _) 6 y rfl ?_
  all_goals
    refine compute (body.site _) (right.read rfl) (left.read rfl) le rfl rfl ?_
    refine At.write (body.site _) 2 inclusive rfl ?_
    refine compute (body.site _) (right.read rfl) (left.read rfl) lt rfl rfl ?_
    refine At.write (body.site _) 4 strict rfl ?_
    refine At.write (body.site _) 2 tag rfl ?_
    exact At.finish (body.site _) result rfl ⟨rfl,rfl,rfl⟩

/-- A borrowed test writes a bit. An owning test reports its answer as the return status. -/
def inputs (borrowed : Bool) (x y : Value) (answer : Bool) : Slots :=
  if borrowed then pair x y (if answer then 1 else 0) else #[some x,some y]

theorem equal (body : Body q (equalCode r borrowed) (if borrowed then 3 else 2)) (left : Plain x) (right : Plain y) :
    let same := r.decode (value x) == r.decode (value y)
    ∃ fuel, Returns p pol fuel (Machine.frame q (inputs borrowed x y true)) m
      (borrowed || same) (inputs borrowed x y same) m := by
  let same := r.decode (value x) == r.decode (value y)
  let out : UInt64 := if same then 1 else 0
  have cmp : (IntOp.mk .eq r .word).eval (value y) (value x) = some out := by
    dsimp [IntOp.eval,same,out]
    rw [Bool.beq_comm (a := r.decode (value y))]
    split <;> rfl
  let result := inputs borrowed x y same
  let bank := if borrowed then Words.bank x y 1 else (Bank.empty.set 0 (some x)).set 1 (some y)
  apply Produces.returns
  refine Produces.start body (n := if borrowed then 6 else 4) (s := bank) ?_ (by cases borrowed <;> rfl)
  cases borrowed
  case' true =>
    refine project (body.site _) 4 x rfl ?_
    refine project (body.site _) 5 y rfl ?_
  all_goals
    refine compute (body.site _) (right.read rfl) (left.read rfl) cmp rfl rfl ?_
    refine At.write (body.site _) 2 out rfl ?_
  case true => exact At.finish (body.site _) result rfl ⟨rfl,rfl,rfl⟩
  case false =>
    refine At.eq (body.site 2) out rfl ?_ ?_
    · intro hit
      exact At.finish (body.site 3) result rfl ⟨by simpa [out,same] using hit,rfl,rfl⟩
    · intro miss
      exact At.finish (body.site 4) result rfl ⟨by simpa [out,same] using miss,rfl,rfl⟩

theorem means {d : IntType} (body : Body q (code d.storage.rep) 4) : Means p q (.scalar (.integer d)) (integerOrder d.storage.rep) :=
  fun _ _ _ _ left right => compare (borrowed:=true) body (loaded left) (loaded right)

end Keys.Integer

end ViveProofs.Libraries.IndexedSort
