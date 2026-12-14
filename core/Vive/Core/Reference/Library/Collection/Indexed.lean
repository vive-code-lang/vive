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

private abbrev Target (s : Source) := {item : Term // ∀ r, value r item = value r (element s pos)}

private def snapshot (cell : Target s) (b : Branch c) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (world b ∘ widen (s:=s) (words:=words) b) op f m) :=
  match op with
  | .set dst (.reg src) =>
    let t := cell.val.symbol
    if h : words ∧ f[src]? = some t then
      some ⟨true,f.set! dst t,m,fun x => by
        obtain ⟨n,picked⟩ := x.val.property.2 h.1
        have same : (world b (widen b x)).value t = some (.word n) := by
          exact (Adapter.Payload.render ..).trans (congrArg some ((valued _ b.out _).trans ((cell.property _).trans picked)))
        have live := (world b (widen b x)).live h.2 same
        dsimp only [Function.comp_apply]
        rw [runOp,readArg,live,Adapter.Env.put,same]
        rfl⟩
    else none
  | _ => none

private def usingCell (c : Contract) (s : Source) (cell : Target s) (words : Bool) (spec : Input → Adapter.Call)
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
      primitive op f m := snapshot cell b op f m <|> generic.primitive op f m}

def paths (c : Contract) (s : Source) := usingCell c s ⟨element s pos,fun _ => rfl⟩

private def replaced (item : Term) : Target Sequence.buffer :=
  let change : Mutation.Request := ⟨.replace,.source Sequence.buffer,pos,capture item⟩
  ⟨change.removed,fun r => by
    let xs := (r.store Sequence.buffer).2
    let i := index r pos
    change (Mutation.Edit.replace.perform (.buffer _ xs) i _).item = (xs.toSubarray[i]?).getD default
    by_cases h : i < xs.size <;>
      simp [Mutation.Edit.perform,IndexedBuffer.exchange,Mutation.keep,Mutation.return_,
        Array.toSubarray,Subarray.size,getElem?_def,h]
    · change xs[i] = xs[0+i]'(by omega)
      simp
    · rfl⟩

def incoming (words : Bool) : Term := if words then bits (arg "item") else .atom (.arg "item")

def changes (fresh words : Bool) (p : Checked) :=
  let item := incoming words
  usingCell (Sequence.exchange item fresh) Sequence.buffer (replaced item) words
    (fun r => Sequence.displaced r item fresh) (fun r => Sequence.exchange_exact r item fresh)
    (displaced item fresh) p

def replace? (words : Bool) (format : Dense.Edit.Format) (p : Checked) (q : CheckedProc) :=
  format.read? (changes true words p) (fun _ _ => ⟨_,rfl⟩) q

/-- A caller can return the indexed copy in an Option or Result.
    Its receiver, index and memory survive either reply. -/
def tagged (format : Dense.Edit.Format) (x : Request s words) : Adapter.Call :=
  format.returned ((Sequence.copyAt s).spec x.val)

def reply? (s : Source) (dense : Laws.dense s) (words : Bool) (format : Dense.Edit.Format) (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation (tagged (s:=s) (words:=words) format) p q) :=
  let c := Sequence.copyAt s
  let direct := paths c s words c.spec (fun _ => rfl) (access s dense _) p
  format.read? direct (fun _ _ => ⟨_,rfl⟩) q

end Vive.Core.Reference.Library.Collection.Indexed
