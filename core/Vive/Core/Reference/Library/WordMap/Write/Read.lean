-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Write.Storage
import Vive.Core.Reference.Library.WordMap.Write.Workers
import Vive.Core.Reference.Library.Adapter.Cases

/-! Read the public write adapters through their selected callees,
    including the merge policy, snapshot copies and tagged exits. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Write

open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K] {s : Case}

namespace Growth
variable (pack : Pack K)

private theorem full (x : Sample s K) (absent : s ≠ .hit) :
    IR.Cmp.le.eval x.r.table.capacity.toUInt64 x.r.table.len.toUInt64 = !(s == .free) := by
  have size := x.r.valid.layout.fits
  have cap : x.r.table.capacity < 2^64 := by unfold Table.capacity room; omega
  rw [cmp_le cap (Nat.lt_trans (Nat.lt_succ_self _) x.r.need_fit),←x.space absent]
  simp only [Request.spare,←decide_not,Nat.not_lt]

private def calculate (s : Case) (f : IR.Bin) (a b : Number Mark) :
    Option (Calculation (env (K:=K) pack (s := s)) f a b) := match f,a,b with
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

def reader [Home.Select K] [DecidableEq Instr] (p : Checked) (s : Case) : Reader (env (K:=K) pack (s := s)) p where
  worker := worker? pack p s
  compare f a b := match f,a,b with
    | .le,.ref .capacity,.ref .count =>
      if h : s ≠ .hit then some ⟨!(s == .free),fun x => full x h⟩ else none
    | _,_,_ => none
  calculate := calculate pack s
  primitive := primitive pack s
end Growth

private def reader [Home.Select K] [QueryKey.Reader K] [DecidableEq Instr] (p : Checked) (s : Case) : Reader (env (K:=K) (s := s)) p :=
  {Growth.reader binding p s with worker:=worker? p s,primitive:=primitive s}

private def owner (state : State) (meta : Mark) : Slot := (Payload.tuple [.atom state,.word (.ref meta)]).symbol
private def content (s : Case) (q : Operation) := if s.writes q then State.written else ready s
private def payload (s : Case) : Operation → Slot
  | .insert | .tryInsert => .word (.lit (if s.ok && s != .hit then 1 else 0))
  | .upsert => .word (.lit 0)
  | .copyOrInsert => if s.ok && !(s == .hit) then store .proposal else store .resident

private def input : Frame := #[owner .original .mask,store .query,store .proposal,.vacant,.vacant]
private def out (s : Case) (q : Operation) : Frame :=
  #[owner (content s q) (mark s),store .query,store .proposal,.word (.lit (if s.ok then 0 else 1)),payload s q]

private theorem physical (x : Sample s K) (q : Operation) :
    (env x).value (owner (content s q) (mark s)) = some ((x.r.final q).owner x.r.read) := by
  have st : (env x).object (.atom (content s q)) = (x.r.final q).storage x.r.read := by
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

private theorem output (x : Sample s K) (q : Operation) : (env x).slots (out s q) = x.r.output q := by
  have val : (env x).value (payload s q) = some (x.r.payload q) := by
    cases q <;> simp only [payload,Request.payload,Request.inserted,x.ok,x.found]
    · rfl
    · rfl
    · split <;> rfl
    · rfl
  rw [Request.output,x.ok,←val,←physical x]
  cases q <;> rfl

private theorem memory (x : Sample s K) : (env x).memory (mem s) = x.r.allocation.mem := by
  unfold mem
  cases h : s.moves
  · rw [(x.stayed h).2]; rfl
  · rfl

private theorem settled (x : Sample s K) (q : Operation) : (env x).memory (after s q) = x.r.after q := by
  unfold after Request.after
  rw [x.found]
  by_cases h : s=.hit
  · subst s;cases q <;> rfl
  · simp only [beq_iff_eq,if_neg h];exact memory x

def spec (q : Operation) (r : Request K) : Call := ⟨r.args,r.mem,r.policy,r.units,true,r.output q,r.after q⟩

def paths [Home.Select K] [QueryKey.Reader K] [DecidableEq Instr] (p : Checked) (q : Operation) : Family (spec (K:=K) q) Case Mark Part p where
  all := Case.all
  covers := Case.all_cases
  input := fun s => Sample s K
  request _ x := x.r
  complete := Sample.covers
  world _ := env
  pattern s := ⟨input,true,out s q,after s q⟩
  meaning _ x := by simp only [Pattern.eval,output,settled];cases q <;> rfl
  reader := reader p

/-- Select the return tag and the owners consumed by a successful write. -/
def layout (q : Operation) (moves := [1,2]) : Adapter.Layout :=
  let result := q == .insert || q == .copyOrInsert
  let l := Raw.scalar 3 result (if q == .copyOrInsert then [1] else moves)
  if q == .tryInsert then {l with status := .tag (.output 4) 1} else l

def snapshotsFor [Home.Select K] [QueryKey.Reader K] [DecidableEq Instr] (ty : Option IntDomain) (p : Checked)
    (admit : Request K → Prop) (encoded : ∀ r, admit r → Snapshot.Encoding ty r.read) :=
  let c := (paths (K:=K) p .copyOrInsert).restrict admit
  let values (s) : Snapshot.Resident ty (c.world s) :=
    ⟨(fun v => v==.proposal || v==.resident), fun x v live => by
      rcases Bool.or_eq_true_iff.mp live with h | h
      · cases eq_of_beq h;exact encoded _ x.property _
      · cases eq_of_beq h;exact encoded _ x.property _⟩
  Snapshot.family c values

def snapshots [Home.Select K] [QueryKey.Reader K] [DecidableEq Instr] (ty : Option IntDomain) (p : Checked) :=
  snapshotsFor (K:=K) ty p (fun r => Snapshot.Encoding ty r.read) (fun _ h => h)

end Write

end Vive.Core.Reference.Library.WordMap
