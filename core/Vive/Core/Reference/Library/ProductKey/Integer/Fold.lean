-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Keys.Hash
import Vive.Core.Reference.Library.Body
import Vive.Core.Reference.Library.Digest

/-! Match a borrowed scalar's entire hash or its contribution to a
    record fold. Both computations preserve the key and memory. -/
namespace Vive.Core.Reference.Library.Digest
open Machine

def code (kind : Keys.Kind) (r : IntRep) (plainWord : Bool) : List Instr :=
  let ops := Keys.integerHash kind r plainWord
  ops.zipIdx.map (fun (op,i) => .step op (i+1) (i+1)) ++ [.ret true]

def kind (folding : Bool) : Keys.Kind := if folding then .foldRef else .hashRef

def locals (plainWord : Bool) := if plainWord then 1 else 2

def fuel (plainWord folding : Bool) := locals plainWord + (if folding then 3 else 11)

def lane (v : Value) (state : UInt64) : Slots := #[some (.reference v),word state]

def result (folding : Bool) (bits state : UInt64) :=
  if folding then update state bits else Vive.Collections.mixKey (update seed bits)

inductive Ready (r : IntRep) : Bool → Value → UInt64 → Prop where
  | word : Ready r true (.word w) w
  | integer (read : ∀ {s i}, liveAt s i = .ok x → readInteger s (.reg i) = .ok v) :
      Ready r false x (intWord (r.decode v))

private theorem next (site : q.code[pc]? = some (.step op dest dest))
    (step_ : runOp pol s m op = .ok ⟨true,t,m⟩)
    (more : Returns p pol n ⟨q,dest,t⟩ m true out m) :
    Returns p pol (n+1) ⟨q,pc,s⟩ m true out m := by
  obtain ⟨slots,ran,pfx⟩ := more
  exact ⟨slots,(step site step_).trans ran,pfx⟩

private def row (key : Value) (plainWord : Bool) (state tmp : UInt64) : Slots :=
  if plainWord then #[some (.reference key),word state,word tmp]
  else #[some (.reference key),word state,some key,word tmp]

private theorem binary (site : q.code[pc]? = some (.step (.bin op d l r) dest dest))
    (x y : UInt64) (a : readArg (row key plainWord s t) l = .ok x) (b : readArg (row key plainWord s t) r = .ok y)
    (put : (row key plainWord s t).set! d (word (op.eval x y)) = row key plainWord u v)
    (more : Returns p pol n ⟨q,dest,row key plainWord u v⟩ m true out m) :
    Returns p pol (n+1) ⟨q,pc,row key plainWord s t⟩ m true out m := by
  refine next site ?_ more
  simp [runOp,a,b,put,bind,pure,Except.pure,Except.bind,-Array.set!_eq_setIfInBounds]

private theorem stop (site : q.code[pc]? = some (.ret true)) (prefix_ : Prefix out s) :
    Returns p pol 1 ⟨q,pc,s⟩ m true out m :=
  ⟨s,ret site,prefix_⟩

private theorem convert (read : readInteger s (.reg i) = .ok v) :
    runOp pol s m (.scalar dst (.integer ⟨.bits,r,.word⟩ (.reg i) (.lit 0))) =
      .ok ⟨true,s.set! dst (word (intWord (r.decode v))),m⟩ := by
  have zero : readInteger s (.lit 0) = .ok 0 := rfl
  have eval : (IntOp.mk .bits r .word).eval v 0 = some (intWord (r.decode v)) :=
    congrArg some (IntRep.encode_decode64 false _)
  rw [runOp,scalarResult,read,zero]
  simp only [bind,Except.bind,pure,Except.pure,eval,Option.map]
  rfl

theorem computed (body : Body q (code (kind folding) r plainWord) (locals plainWord))
    (ready : Ready r plainWord x bits) (state : UInt64) :
    Returns p pol (fuel plainWord folding) (frame q (lane x state)) m true
      (lane x (result folding bits state)) m := by
  rw [frame,entry_vacant_locals body.vacant]
  cases folding <;> cases ready
  case' false.word | true.word =>
    refine next (t:=row (.word bits) true state bits) (body.site 0) rfl ?_
  case' false.integer read | true.integer read =>
    let s := lane x state ++ #[some x,none]
    refine next (t:=s) (body.site 0) rfl ?_
    refine next (t:=row x false state _) (body.site 1) (convert (read rfl)) ?_
  all_goals iterate 2 refine binary (body.site _) _ _ rfl rfl rfl ?_
  case' false.word | false.integer =>
    iterate 8 refine binary (body.site _) _ _ rfl rfl rfl ?_
  all_goals exact stop (body.site _) rfl

end Vive.Core.Reference.Library.Digest

