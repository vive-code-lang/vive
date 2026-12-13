-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Keys

/-! Both indices are independent. Even refusal of the second loan
    preserves every resident, the original vector and both indices. -/
namespace ViveProofs.Libraries.Authored.VectorSearch.Compare
open Vive.Core Reference Library IndexedSort

structure Input (k : StructuralKeys.Plan) where
  values : Array Value
  cap : Nat
  a : UInt64
  b : UInt64
  ready : ∀ (i : Nat) x, values[i]? = some x → k.Ready x
  mem : Memory
  policy : RunPolicy

def args (r : Input k) (order : Option Value) : Slots :=
  #[ref (.buffer r.cap r.values),word r.a,word r.b,order]
def post (r : Input k) (ok : Bool) (slots : Slots) (mem : Memory) : Prop :=
  mem = r.mem ∧
  match r.values[r.a.toNat]?,r.values[r.b.toNat]? with
  | some x,some y => ∃ n, ok = true ∧ slots = args r (word n) ∧ Rank k.order x y n
  | _,_ => ok = false ∧ slots = args r none

def code (compare : String) : List Instr :=
  [.step (.borrowCell 4 0 (.reg 1)) 1 5, .step (.borrowCell 5 0 (.reg 2)) 2 6,
   .step (.set 3 (.lit 1)) 3 3, .step (.call compare [] [4,5,3] []) 7 7,
   .ret true, .ret false, .step (.endLoans [4]) 5 5, .step (.endLoans [4,5]) 4 4]
abbrev Worker := Slices.Keyed .order code 2
def inspect := Slices.Keyed.inspect .order code 2 3

private theorem fetch (r : Input k) (i : UInt64)
    (site : q.code[pc]? = some (.step (.borrowCell dst 0 idx) y z))
    (source : liveAt (packed n s) 0 = .ok (.reference (.buffer r.cap r.values)))
    (number : readArg (packed n s) idx = .ok i)
    (hit : ∀ x, r.values[i.toNat]? = some x → At p pol q n y m (Bank.set s dst (ref x)) P)
    (miss : r.values[i.toNat]? = none → At p pol q n z m s P) : At p pol q n pc m s P := by
  cases h : r.values[i.toNat]? with
  | some x =>
    refine At.advance site (ok:=true) ?_ (hit x h)
    simp [runOp,number,source,h,bind,pure,Except.bind,Except.pure,ref,packed_set,-Array.set!_eq_setIfInBounds]
  | none =>
    refine At.advance site (ok:=false) ?_ (miss h)
    simp [runOp,number,source,h,bind,pure,Except.bind,Except.pure]

theorem run (g : Worker rs p q ty) (r : Input g.key) :
    Produces p r.policy (Machine.frame q (args r none)) r.mem (post r) := by
  let b := g.body
  let s := ((Bank.empty.set 0 (ref (.buffer r.cap r.values))).put 1 r.a).put 2 r.b
  refine Produces.start b (s:=s) (n:=6) ?_ rfl
  refine fetch r r.a (b.site 0) rfl rfl ?_ ?_
  · intro x hx
    refine fetch r r.b (b.site 1) rfl rfl ?_ ?_
    · intro y hy
      refine At.set (b.site 2) 1 rfl ?_
      refine g.invoke (b.site 3) (r.ready _ x hx) (r.ready _ y hy) rfl (fun _ => rfl) ?_
      intro n rank
      refine At.endLoans (b.site 7) rfl ?_
      refine At.finish (b.site 4) (args r (word n)) rfl ?_
      rw [post,hx,hy]
      exact ⟨rfl,n,rfl,rfl,rank⟩
    · intro hy
      refine At.clear (b.site 6) 4 rfl ?_
      exact At.finish (b.site 5) (args r none) rfl (by simp [post,hx,hy])
  · intro hx
    exact At.finish (b.site 5) (args r none) rfl (by simp [post,hx])
end ViveProofs.Libraries.Authored.VectorSearch.Compare
