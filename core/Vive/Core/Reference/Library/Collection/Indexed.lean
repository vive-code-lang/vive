-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Specialize
import Vive.Core.Reference.Library.Collection.Reader
import Vive.Core.Reference.Library.Collection.Replacement
import Vive.Core.Reference.Library.Collection.Dense.Edit.Reply

/-! A checked dense access and its caller's scalar guard test the same
    index when the sequence length fits in a word. -/
namespace Vive.Core.Reference.Library.Collection.Indexed
open Sequence (pos)
open Adapter (Number)
variable {c : Contract} {s : Source} {words : Bool}

def valid (s : Source) (spec : Input → Adapter.Call) :=
  ∀ r, (spec r).ok = decide (index r pos < s.len r)

theorem access (s : Source) (dense : Laws.dense s) (t : Term) :
    valid s (readOnly [Sequence.root s,bits pos] 1 (.branch (.has s pos) (yes [t]) no)).spec := by
  intro r
  rw [Laws.read,←Laws.isSome r dense]
  cases h : s.get r (index r pos) <;> simp [Adapter.Diagram.eval,Laws.observed,h,yes,no]

theorem displaced (item : Term) (fresh : Bool) :
    valid Sequence.buffer (fun r => Sequence.displaced r item fresh) := by
  intro r
  change _ = decide (index r pos < (r.store Sequence.buffer).2.size)
  by_cases h : index r pos < (r.store Sequence.buffer).2.size <;> simp [Sequence.displaced,h]

/-- Only a scalar copy requires the selected value to be a word. -/
abbrev Request (s : Source) (words : Bool) :=
  {r // Laws.bounded s r ∧ (words → ∃ n, value r (element s pos) = .word n)}
private def widen (b : Branch c)
    (x : Adapter.Sample (fun r : Request s words => classify c r.val) b) : Given b :=
  ⟨x.val.val,x.property⟩

private def compare (b : Branch c) (holds : valid s c.spec) (op : IR.Cmp) (a z : Number Scalar) :
    Option (Adapter.Comparison (world b ∘ widen (s:=s) (words:=words) b) op a z) :=
  have hit (x : Adapter.Sample (fun r : Request s words => classify c r.val) b) :
      decide (index x.val.val pos < index x.val.val (length s)) = b.out.ok := by
    rw [Laws.atLength _ _ x.val.property.1,←holds]
    exact congrArg Adapter.Call.ok (meaning (widen b x)).symm
  if h : op = .lt ∧ a = .ref pos ∧ z = .ref (length s) then
    some ⟨b.out.ok,fun x => by
      rw [h.1,h.2.1,h.2.2]
      exact hit x⟩
  else if h : op = .le ∧ a = .ref (length s) ∧ z = .ref pos then
    some ⟨!b.out.ok,fun x => by
      rw [h.1,h.2.1,h.2.2,←hit x,←decide_not]
      simp only [Nat.not_lt]
      rfl⟩
  else none

private def snapshot (b : Branch c) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (world b ∘ widen (s:=s) (words:=words) b) op f m) :=
  match op with
  | .set dst (.reg src) =>
    let t := (element s pos).symbol
    if h : words ∧ f[src]? = some t then
      some ⟨true,f.set! dst t,m,fun x => by
        obtain ⟨n,picked⟩ := x.val.property.2 h.1
        have same : (world b (widen b x)).value t = some (.word n) := congrArg some picked
        have live := (world b (widen b x)).live h.2 same
        dsimp only [Function.comp_apply]
        rw [runOp,readArg,live,Adapter.Env.put,same]
        rfl⟩
    else none
  | _ => none

def paths (c : Contract) (s : Source) (words : Bool) (spec : Input → Adapter.Call)
    (eq : ∀ r,c.spec r = spec r) (fits : valid s spec) (p : Checked) :
    Adapter.Cases (fun r : Request s words => spec r.val) (Branch c) Scalar Term p where
  all := (c.paths p).all
  covers := (c.paths p).covers
  classify r := classify c r.val
  world b := world b ∘ widen b
  pattern b := c.pattern b.out
  meaning b x := (meaning (widen b x)).trans (eq _)
  reader b :=
    let generic := (reader p b).specialize (widen b)
    {generic with
      compare := compare b (fun r => by rw [eq, fits])
      primitive op f m := snapshot b op f m <|> generic.primitive op f m}

open Dense.Edit (replyArgs reply response argsEval replyEval)

private def input (s : Source) := fill [Sequence.root s,bits pos]

/-- A caller can return the indexed copy in an Option or Result.
    Its receiver, index and memory survive either reply. -/
def tagged (format : Dense.Edit.Format) (x : Request s words) : Adapter.Call :=
  let r := x.val
  let args := interpret r (input s)
  let v := s.get r (index r pos)
  ⟨replyArgs format args none,r.mem,r.policy,0,true,reply format args v.isSome (v.getD default),r.mem⟩

def replies (s : Source) (dense : Laws.dense s) (words : Bool) (format : Dense.Edit.Format) (p : Checked) :
    Adapter.Cases (tagged (s:=s) (words:=words) format) (Branch (Sequence.copyAt s)) Scalar Term p :=
  let c := Sequence.copyAt s
  let direct := paths c s words c.spec (fun _ => rfl) (access s dense _) p
  let args := frame (input s)
  { direct with
    pattern b := ⟨replyArgs format args .vacant,true,response format args b.out.ok (element s pos),0⟩
    meaning b x := by
      have ok : b.out.ok = (s.get x.val.val (index x.val.val pos)).isSome := by
        have ans := congrArg Adapter.Call.ok (direct.meaning b x)
        change b.out.ok = (c.spec x.val.val).ok at ans
        rw [ans,Laws.isSome _ dense]
        exact access s dense _ _
      change Adapter.Pattern.eval _ (env x.val.val b.out).structured = _
      simp only [Adapter.Pattern.eval,args,argsEval,replyEval,ok,render]
      rfl }

end Vive.Core.Reference.Library.Collection.Indexed
