-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Write.Reader

/-! Replacing an equal word transfers the resident through a sparse
    take and put. These preserve the directory and restore the row. -/
namespace Vive.Core.Reference.Library.WordSet.Write.Replace
open Adapter
open WordDeque (Image)

private theorem restored (s : Image) (count : 0 < s.count) (at_ : s.cell i = some key) :
    (s.take i).put i key = s := by
  have size : s.count-1+1 = s.count := by omega
  have cell : (fun j => if i = j then some key else if i = j then none else s.cell j) = s.cell := by
    funext j
    by_cases h : i = j
    · subst j; simp [at_]
    · simp [h]
  unfold Image.put Image.take Image.write
  dsimp only
  rw [size,cell]

private theorem resident (x : Group .same) : x.val.index = some (idx x.val) :=
  Read.found_ ⟨x.val,follows x⟩
private theorem count (x : Group .same) : 0 < x.val.t.row.count :=
  List.length_pos_of_mem (of_decide_eq_true (show decide (x.val.key ∈ x.val.t.items) from follows x))
private theorem cell (x : Group .same) : x.val.t.row.cell (idx x.val) = some x.val.key := by
  change x.val.t.slots[idx x.val]?.join = _
  rw [hit x.val.valid (resident x)]; rfl
private theorem inside (x : Group .same) : idx x.val < x.val.t.cap :=
  occupied x.val.valid (resident x)

variable {f : Frame}
private theorem address (x : Group .same) (at_ : f.number? a = some (.ref .found)) :
    Image.Address ((env .same x).slots f) a (idx x.val) :=
  .ofWord ((env .same x).arg at_) (Nat.lt_trans (inside x) (cap_fit x.val.valid.fits))

private theorem take (x : Group .same) (row : f.object? i = some (.atom (.row false)))
    (at_ : f.number? a = some (.ref .found)) :
    let e := env .same x
    runOp policy (e.slots f) m (.stake i a j) =
      .ok ⟨true,e.slots ((f.set! i (atom .taken)).set! j (reg .key)),m⟩ := by
  have owner : Image.Holds ((env .same x).slots f) i x.val.t.row := .inl ((env .same x).held row)
  dsimp only
  rw [owner.take (address x at_) (inside x) (cell x),Env.put,Env.put]; rfl

private theorem put (x : Group .same) (row : f.object? i = some (.atom .taken))
    (at_ : f.number? a = some (.ref .found)) (key : f[j]? = some (reg .key)) :
    let e := env .same x
    runOp policy (e.slots f) m (.sput i a j) =
      .ok ⟨true,e.slots ((f.set! j .vacant).set! i (atom (.row false))),m⟩ := by
  let e := env .same x
  let s := x.val.t.row.take (idx x.val)
  have owner : Image.Holds (e.slots f) i s := .inl (e.held row)
  have missing : s.cell (idx x.val) = none := by simp [s,Image.take]
  have value : liveAt (e.slots f) j = .ok (.word x.val.key) := e.live key rfl
  have same : s.put (idx x.val) x.val.key = x.val.t.row := restored _ (count x) (cell x)
  dsimp only
  rw [owner.put (address x at_) (inside x) missing value,same,Env.put,Env.put]; rfl

private def edit? (k : Path true) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env k) op f m) :=
  match k,op with
  | .same,.stake i a j =>
    if h : f.object? i = some (.atom (.row false)) ∧ f.number? a = some (.ref .found) then
      some ⟨true,(f.set! i (atom .taken)).set! j (reg .key),m,fun x => take x h.1 h.2⟩
    else none
  | .same,.sput i a j =>
    if h : f.object? i = some (.atom .taken) ∧ f.number? a = some (.ref .found) ∧ f[j]? = some (reg .key) then
      some ⟨true,(f.set! j .vacant).set! i (atom (.row false)),m,fun x => put x h.1 h.2.1 h.2.2⟩
    else none
  | _,_ => none

def spec (r : Request) : Call :=
  let k := path true r
  let old := Value.record (if r.has then [.word 1,.word r.key] else [.word 0])
  let after := result k r
  ⟨#[some r.t.owner,word r.key,none],r.mem,r.policy,r.t.top,k.ok,
    #[some after.t.owner,if k.ok then none else word r.key,if k.ok then some old else none],after.mem⟩

private def pattern (k : Path true) : Pattern Mark Part :=
  let old : Part := .tuple (if k.dup then [.word (.lit 1),num .key] else [.word (.lit 0)])
  ⟨#[(owner false).symbol,reg .key,.vacant],k.ok,
    #[(next k).symbol,if k.ok then .vacant else reg .key,if k.ok then old.symbol else .vacant],mem k⟩

private theorem meaning (k : Path true) (x : Group k) : (pattern k).eval (env k x) = spec x.val := by
  simp only [spec,x.property,←newOwner x,←memory x,contains (follows x)]
  have node : (env k x).value (next k).symbol = some ((next k).value (model k x)) := Payload.render ..
  simp only [Pattern.eval,pattern,Env.slots,List.map_toArray,List.map_cons,List.map_nil,node]
  cases k.ok <;> cases k.dup <;> rfl

def certify? (p : Checked) (q : CheckedProc) : Option (Implementation spec p q) :=
  let writes := paths p true
  Cases.certify? (spec := spec) {writes with
    pattern := pattern
    meaning := meaning
    reader := fun k =>
      let r : Reader (env k) p := writes.reader k
      {r with primitive := fun op f m => edit? k op f m <|> r.primitive op f m}} q

end Vive.Core.Reference.Library.WordSet.Write.Replace
