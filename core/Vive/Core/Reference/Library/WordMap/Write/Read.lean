-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Write.Storage
import Vive.Core.Reference.Library.WordMap.Write.Workers
import Vive.Core.Reference.Library.Adapter.Cases

/-! Read the public write adapters through their selected callees,
    including the merge policy, snapshot copies and tagged exits. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Write

open Adapter
variable {s : Case}

structure Certificate (p : Checked) (proc : CheckedProc) (q : Operation) where
  shape : Shape proc false 2 2
  cost : Cost
  writes : ∀ r : Request, Returns p r.policy (cost.bound r.units) (Machine.frame proc r.args) r.mem
    true (r.output q) r.allocation.mem

private theorem full (x : Sample s) (absent : s ≠ .hit) :
    IR.Cmp.le.eval x.r.table.capacity.toUInt64 x.r.table.len.toUInt64 = !(s == .free) := by
  have size := x.r.valid.layout.fits
  have cap : x.r.table.capacity < 2^64 := by unfold Table.capacity room; omega
  rw [cmp_le cap (Nat.lt_trans (Nat.lt_succ_self _) x.r.need_fit),←x.space absent]
  simp only [Request.spare,←decide_not,Nat.not_lt]

private def calculate (s : Case) (f : IR.Bin) (a b : Number Mark) :
    Option (Calculation (env (s := s)) f a b) := match f,a,b with
  | .add,.ref .mask,.lit v =>
    if h : v = 1 then some ⟨.ref .width,fun _ => by subst v; exact UInt64.sub_add_cancel ..⟩ else none
  | .shr,.ref .width,.lit v =>
    if h : v = 2 then some ⟨.ref .quarter,fun _ => by subst v; rfl⟩ else none
  | .sub,.ref .width,.ref .quarter => some ⟨.ref .capacity,fun x => room_op x.r.valid.layout.fits⟩
  | .add,.ref .count,.lit v =>
    if h : v = 1 then some ⟨.ref .needed,fun x => by
      subst v
      exact (UInt64.ofNat_add x.r.table.len 1).symm⟩ else none
  | _,_,_ => none

private def reader [DecidableEq Instr] (p : Checked) (s : Case) : Reader (env (s := s)) p where
  worker := worker? p s
  compare f a b := match f,a,b with
    | .le,.ref .capacity,.ref .count =>
      if h : s ≠ .hit then some ⟨!(s == .free),fun x => full x h⟩ else none
    | _,_,_ => none
  calculate := calculate s
  primitive := primitive s

private def owner (state : State) (meta : Mark) : Slot := (Payload.tuple [.atom state,.word (.ref meta)]).symbol
private def content (s : Case) (q : Operation) := if s.writes q then State.written else ready s
private def payload (s : Case) (q : Operation) : UInt64 := if s.ok && s != .hit && q == .insert then 1 else 0

private def input : Frame := #[owner .original .mask,reg .key,reg .value,.vacant,.vacant]
private def out (s : Case) (q : Operation) : Frame :=
  #[owner (content s q) (mark s),reg .key,reg .value,.word (.lit (if s.ok then 0 else 1)),.word (.lit (payload s q))]

private theorem physical (x : Sample s) (q : Operation) :
    (env x).value (owner (content s q) (mark s)) = some (x.r.final q).owner := by
  have st : (env x).object (.atom (content s q)) = (x.r.final q).storage := by
    rw [content,Request.final,x.writes]
    split
    · rfl
    · exact current x
  have meta : (env x).scalar (mark s) = mask (x.r.final q).width := by
    rw [x.r.final_width]
    change _ = mask x.r.next.width
    unfold mark
    cases h : s.moves
    · rw [(x.stayed h).1]; rfl
    · rfl
  change some (Value.record [(env x).object (.atom (content s q)),.word ((env x).scalar (mark s))]) = _
  rw [st,meta]
  rfl

private theorem output (x : Sample s) (q : Operation) : (env x).slots (out s q) = x.r.output q := by
  have val : x.r.payload q = payload s q := by rw [Request.payload,Request.inserted,x.ok,x.found]; rfl
  rw [Request.output,x.ok,val,←physical x]
  rfl

private theorem memory (x : Sample s) : (env x).memory (mem s) = x.r.allocation.mem := by
  unfold mem
  cases h : s.moves
  · rw [(x.stayed h).2]; rfl
  · rfl

def spec (q : Operation) (r : Request) : Call := ⟨r.args,r.mem,r.policy,r.units,true,r.output q,r.allocation.mem⟩

def paths [DecidableEq Instr] (p : Checked) (q : Operation) : Family (spec q) Case Mark Part p where
  all := Case.all
  covers := Case.all_cases
  input := Sample
  request _ x := x.r
  complete := Sample.covers
  world _ := env
  pattern s := ⟨input,true,out s q,mem s⟩
  meaning _ x := by simp only [Pattern.eval,output,memory]; rfl
  reader := reader p

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) := do
  if shape : Shape proc false 2 2 then
    let c ← (paths p q).certify? proc
    return ⟨shape,c.cost,c.executes⟩
  none

end Write

end Vive.Core.Reference.Library.WordMap
