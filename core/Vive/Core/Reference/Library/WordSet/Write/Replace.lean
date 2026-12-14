-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Write.Reader
import Vive.Core.Reference.Library.WordSet.Write.Exchange

/-! On a hit, take the stored key and put the offered key back
    in the same slot. On a miss, use the ordinary insertion path. -/
namespace Vive.Core.Reference.Library.WordSet.Write.Replace
open Adapter
open WordDeque (Image)

variable {K : Type} [Key K] [QueryKey K] [DecidableEq K]

private theorem resident (x : Group K .same) : x.val.index = some (idx x.val) :=
  Read.found_ ⟨x.val.toRequest,follows x⟩
private theorem cell (x : Group K .same) : x.val.t.row.cell (idx x.val) = some x.val.key := by
  change x.val.t.slots[idx x.val]?.join = _
  rw [hit x.val.valid (resident x)]; rfl
private theorem inside (x : Group K .same) : idx x.val < x.val.t.cap :=
  occupied x.val.valid (resident x)

variable {f : Frame}
private theorem address (x : Group K .same) (at_ : f.number? a = some (.ref .found)) :
    Image.Address ((env K .same x).slots f) a (idx x.val) :=
  .ofWord ((env K .same x).arg at_) (Nat.lt_trans (inside x) (cap_fit x.val.valid.fits))

private theorem take (x : Group K .same) (row : f.object? i = some (.atom (.row false)))
    (at_ : f.number? a = some (.ref .found)) :
    let e := env K .same x
    runOp policy (e.slots f) m (.stake i a j) =
      .ok ⟨true,e.slots ((f.set! i (atom .taken)).set! j (atom .stored)),m⟩ := by
  have owner : Image.Holds ((env K .same x).slots f) i x.val.t.row := .inl ((env K .same x).held row)
  dsimp only
  rw [owner.take (address x at_) (inside x) (cell x),Env.put,Env.put]; rfl

private theorem put (x : Group K .same) (row : f.object? i = some (.atom .taken))
    (at_ : f.number? a = some (.ref .found)) (key : f[j]? = some (atom .offer)) :
    let e := env K .same x
    runOp policy (e.slots f) m (.sput i a j) =
      .ok ⟨true,e.slots ((f.set! j .vacant).set! i (atom .swapped)),m⟩ := by
  let e := env K .same x
  let s := x.val.t.row.take (idx x.val)
  have owner : Image.Holds (e.slots f) i s := .inl (e.held row)
  have missing : s.cell (idx x.val) = none := by simp [s,Image.take]
  have value : liveAt (e.slots f) j = .ok (WordDeque.Resident.value x.val.query) := e.live key rfl
  dsimp only
  rw [owner.put (address x at_) (inside x) missing value,Env.put,Env.put]; rfl

private def edit? (k : Path true) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env K k) op f m) :=
  match k,op with
  | .same,.stake i a j =>
    if h : f.object? i = some (.atom (.row false)) ∧ f.number? a = some (.ref .found) then
      some ⟨true,(f.set! i (atom .taken)).set! j (atom .stored),m,fun x => take x h.1 h.2⟩
    else none
  | .same,.sput i a j =>
    if h : f.object? i = some (.atom .taken) ∧ f.number? a = some (.ref .found) ∧ f[j]? = some (atom .offer) then
      some ⟨true,(f.set! j .vacant).set! i (atom .swapped),m,fun x => put x h.1 h.2.1 h.2.2⟩
    else none
  | _,_ => none

def table (r : Request K) :=
  if r.has then Exchange.table r.t r.key r.query (idx r) else (outcome true r).t
def spec (r : Request K) : Call :=
  let k := path true r
  let old := Value.record (if r.has then [.word 1,WordDeque.Resident.value r.key] else [.word 0])
  let offer := some (WordDeque.Resident.value r.query)
  ⟨#[some r.t.owner,offer,none],r.mem,r.policy,units true r,k.ok,
    #[some (table r).owner,if k.ok then none else offer,if k.ok then some old else none],(result k r).mem⟩

private def state (k : Path true) :=
  if k.dup then fields .swapped (.dir false) (.mask false) (.top false) (.free false) else next k
private def pattern (k : Path true) : Pattern Mark Part :=
  let old : Part := .tuple (if k.dup then [.word (.lit 1),.atom .stored] else [.word (.lit 0)])
  ⟨#[(owner false).symbol,atom .offer,.vacant],k.ok,
    #[(state k).symbol,if k.ok then .vacant else atom .offer,if k.ok then old.symbol else .vacant],mem k⟩

private theorem swapped (x : Group K .same) :
    (state .same).value (model .same x)=(table x.val).owner := by
  have yes : x.val.has := follows x
  rw [table,if_pos yes,Table.owner,Exchange.top x.val.valid (resident x),Exchange.row x.val.valid (resident x)]
  rfl

private theorem render (k : Path true) (x : Group K k) :
    (state k).value (model k x)=(table x.val).owner := by
  by_cases h : k.dup=true
  · have e : k=.same := by cases k <;> first | rfl | contradiction
    subst k;exact swapped x
  · rw [state,if_neg h,table,contains (follows x),if_neg h,outcome,x.property]
    exact newOwner x

private theorem meaning (k : Path true) (x : Group K k) : (pattern k).eval (env K k x) = spec x.val := by
  simp only [spec,x.property,←render k x,←memory x,contains (follows x)]
  have node : (env K k x).value (state k).symbol = some ((state k).value (model k x)) := Payload.render ..
  simp only [Pattern.eval,pattern,Env.slots,List.map_toArray,List.map_cons,List.map_nil,node]
  cases k.ok <;> cases k.dup <;> rfl

def certify? [Hash.Select K] [Find.Compare K] (p : Checked) (q : CheckedProc) : Option (Implementation (spec (K:=K)) p q) :=
  let writes := paths (K:=K) p true false
  Cases.certify? (spec := spec) {writes with
    pattern := pattern
    meaning := meaning
    reader := fun k =>
      let r : Reader (env K k) p := writes.reader k
      {r with primitive := fun op f m => edit? k op f m <|> r.primitive op f m}} q

end Vive.Core.Reference.Library.WordSet.Write.Replace
