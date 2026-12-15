-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Forward
import Vive.Core.Reference.Library.Adapter.Projection
import Vive.Core.Reference.Library.WordDeque.Transfer.Append
import Vive.Core.Reference.Library.WordDeque.Transfer.Split
import Vive.Core.Reference.Library.WordDeque.Transfer.Drop
import Vive.Core.Reference.Library.WordDeque.Transfer.Shrink
import Vive.Core.Reference.Library.WordDeque.Init.Reader
import Vive.Core.Reference.Library.WordDeque.Reserve.Reader
import Vive.Core.Reference.Library.WordDeque.Endpoint
import Vive.Core.Reference.Library.WordDeque.Runs.Reader
import Vive.Core.Reference.Library.WordDeque.Iter.Reader
import Vive.Core.Reference.Library.WordDeque.Acquire.Reader
import Vive.Core.Reference.Library.WordDeque.Rotate.Reader
import Vive.Core.Reference.Library.WordDeque.Pop.Reader
import Vive.Core.Reference.Library.WordDeque.Into.Reader
import Vive.Core.Reference.Library.WordDeque.Into.Release
import Vive.Core.Reference.Library.WordDeque.Insert.Reader
import Vive.Core.Reference.Library.WordDeque.Remove.Reader
import Vive.Core.Reference.Library.WordDeque.Swap.Reader
import Vive.Core.Reference.Library.WordDeque.Contiguous.Reader
import Vive.Core.Reference.Library.WordDeque.Resize.Reader
import Vive.Core.Reference.Library.WordDeque.Drain.Reader

/-! Core deque operations and their borrowed and owning cursors. -/
namespace Vive.Core.Reference.Library.WordDeque.Methods
open Adapter Adapter.Raw
private theorem appendWidth : Forward.Width Transfer.Append.spec 2 := by
  intro a;unfold Transfer.Append.spec Transfer.Append.output;split <;> exact ⟨rfl,rfl⟩
private theorem splitWidth : Forward.Width Transfer.Split.spec 3 := by
  intro r; unfold Transfer.Split.spec;split
  · simp only [Transfer.Split.output]; split <;> exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
private theorem emptyWidth : Forward.Width Transfer.Empty.spec 1 := by
  intro r;unfold Transfer.Empty.spec;split <;> exact ⟨rfl,rfl⟩

private theorem finishWidth : Forward.Width (Drain.Close.spec (α:=Reference.Value)) 2 := by
  intro x;unfold Drain.Close.spec Drain.Close.result;split <;> exact ⟨rfl,rfl⟩

variable [DecidableEq Instr] (caller : Option (Checked × Proc))

private def ring := "A valid word ring with capacity at most 2^63 and a valid head"
private def residents := "A valid ring of arbitrary residents with capacity at most 2^63"
private def cursor := "A valid drain of arbitrary residents with an unread interval inside the selected window"
private def always := "Always succeeds"
private def bad := "Refuses an invalid index, retaining the ring"
private def exhausted := "Refuses when empty, retaining the receiver"
private def readOnly := "Retains inputs and memory"
private def local_ := "Preserves capacity and memory"
private def cost := "shorter side of the split"
private def alloc := "Refuses an unrepresentable capacity or denied allocation"
private def account := "Retains the items in order, tracking exact allocation effects"
private def dispose := "Consumes the owner, releasing its capacity"
private def model (name success refusal frame : String) (unit := "constant") (input := ring) : Meaning :=
  ⟨"Vive.Core.Reference.Library.WordDeque."++name,input,success,refusal,frame,unit⟩

private def tagged (n : Nat) := caller.any fun (_,q) => q.args.length > n
private def outcome (explicit : Bool) (text : Meaning) :=
  if explicit then {text with frame := text.frame ++ ". The result tag is 0 on success and 1 on refusal"}
  else text

private def packedReply (i : Nat) := caller.any fun (p,d) =>
  match (d.args[i]?.map (·.ty) : Option Ty) with
  | some (.named name args) => (p.findRecord? name).any fun r =>
      !r.cases.isEmpty || (r.fieldsAt args).head?.any (·.ty == .word)
  | _ => false

/-- Propose an explicit tag and payload, or project the modeled outcome
    onto the caller's exits. The reader still checks the complete frame. -/
private def exposed [DecidableEq W] [DecidableEq V] (text : Meaning) (layout : Layout)
    (spec : I → Call) (cfg : (p : Checked) → Cases spec K W V p) : Contract :=
  let explicit := match layout.status with
    | .tag (.change (.output i) ..) _ => packedReply caller i
    | _ => tagged caller layout.input.length
  if explicit then
    ⟨outcome true text,I,spec,fun p proc => (cfg p).certify? proc⟩
  else project text layout spec cfg

def init : Contract :=
  let capacityFirst := caller.any fun (_,q) => q.args.head?.any (·.live)
  ⟨model "Init.Request.spec" "Creates an empty ring at the least legal capacity covering the request"
    alloc "Retains the capacity argument and tracks any allocation request" (input:="Any capacity word"),
    _,Init.Request.spec capacityFirst,fun p => (Init.cases_ capacityFirst p).certify?⟩
def reserve (q : Reserve.Operation) (mode : String) : Contract :=
  let explicit := tagged caller 2
  let text := model "Reserve.Operation.spec" ("Reserves the additional room with "++mode++" growth")
    alloc account (input:=residents)
  ⟨outcome explicit text,_,q.spec (α:=Reference.Value) (!explicit),
    fun p => (Reserve.cases_ p q (!explicit)).certify?⟩
def append := rule "Vive.Core.Reference.Library.WordDeque.Transfer.Append.spec"
  "Two valid rings of arbitrary residents with independently wrapped allocations"
  "Concatenates the sequences, retaining the emptied donor's head and capacity"
  "An unrepresentable length or allocation denial preserves both rings"
  "Accounts for receiver growth before moving any resident" "donor length"
  Transfer.Append.spec (Forward.read? 2 appendWidth Transfer.Append.read?)
def splitOff := rule "Vive.Core.Reference.Library.WordDeque.Transfer.Split.spec" residents
  "Keeps the prefix in place and returns the suffix in a fresh ring"
  "An invalid position or allocation denial retains the entire ring"
  "Accounts for the suffix allocation and preserves the split index" "suffix length"
  Transfer.Split.spec (Forward.read? 3 splitWidth Transfer.Split.read?)
def metric (capacity : Bool) := rule "Vive.Core.Reference.Library.WordDeque.Transfer.Metric.spec"
  residents (if capacity then "Returns the backing capacity" else "Returns the live length")
  always readOnly "constant" (Transfer.Metric.spec capacity)
  (Forward.total? 2 (fun _ => ⟨rfl,rfl⟩) (fun _ => rfl) (Transfer.Metric.read? capacity))
def drop := rule "Vive.Core.Reference.Library.WordDeque.Transfer.Drop.spec" residents
  "Disposes of every resident in descending physical slot order" always dispose "constant"
  Transfer.Drop.spec (Forward.total? 1 (fun _ => ⟨rfl,rfl⟩) (fun _ => rfl) Transfer.Drop.read?)
def releaseEmpty := rule "Vive.Core.Reference.Library.WordDeque.Transfer.Empty.spec" residents
  "Releases an empty backing" "A nonempty ring retains its residents, head and memory"
  dispose "constant" Transfer.Empty.spec (Forward.read? 1 emptyWidth Transfer.Empty.read?)
def shrink (fit : Bool) : Contract :=
  let make := rule (I:=Request Reference.Value)
    ("Vive.Core.Reference.Library.WordDeque.Transfer.Shrink." ++ if fit then "fitSpec" else "spec")
    residents ("Keeps the ring if capacity is zero or if the target exceeds half the capacity. " ++
      "Otherwise rounds " ++ (if fit then "the live length" else "the larger of the live length and minimum") ++
      " up to zero or a power of two")
    "A refused allocation preserves the whole ring and charges one attempt"
    "Transfers every resident in order before releasing the old backing" "live length"
  if fit then make Transfer.Shrink.fitSpec (Forward.read? 1 (fun _ => ⟨rfl,rfl⟩) Transfer.Shrink.Fit.read?)
  else make Transfer.Shrink.spec (Forward.read? 2 (fun _ => ⟨rfl,rfl⟩) Transfer.Shrink.read?)
def read (q : Read.Query) (result : String) (layout : Layout) :=
  let answer := if q == .get && tagged caller layout.input.length then "Returns the indexed word" else result
  exposed caller (model "Read.Query.spec" answer (if q=.get then bad else always) (if q=.release then dispose else readOnly))
    layout q.spec (fun p => Read.cases_ p q)
def endpoint (s : Side) : Contract :=
  ⟨model "Endpoint.observed" ("Returns a loan of the "++s.name++" resident") exhausted readOnly (input:=residents),
    _,Endpoint.observed s,fun p => (Endpoint.paths p s).certify?⟩
def isEmpty : Contract :=
  ⟨model "Endpoint.isEmpty" "Returns 1 iff the ring is empty" always readOnly (input:=residents),
    _,Endpoint.isEmpty,fun p => (Endpoint.emptyPaths p).certify?⟩
private def piece := "A contiguous window of a valid ring of arbitrary residents"
def runLen : Contract :=
  ⟨model "Runs.Input.length" "Returns the length of the run" always readOnly (input:=piece),
    _,Runs.Input.length (α:=Reference.Value),fun p => (Runs.Read.lengths p).certify?⟩
def runGet : Contract :=
  ⟨model "Runs.Input.get" "Returns a loan of the indexed logical item of the run"
    "Refuses an out-of-range index within the run" readOnly (input:=piece),
    _,Runs.Input.get (α:=Reference.Value),fun p => (Runs.Read.paths p).certify?⟩

/-- An explicit word reply may copy the resident through a scalar slot.
    A raw transfer or nonword reply keeps an arbitrary resident. -/
private def byItem (t : Ty) (explicit : Bool)
    (build : (α : Type) → [Resident α] → Contract) : Contract :=
  if t == .word && explicit then build UInt64 else build Reference.Value

private def contents (α : Type) [Resident α] :=
  if (Resident.scalar? (α:=α)).isSome then ring else residents

def push (t : Ty) (q : Insert.Operation) (n : Nat) (where_ : String) := byItem t (tagged caller n) fun α _ =>
  exposed caller (model "Insert.Operation.spec" ("Inserts the supplied item "++where_) (alloc++" or an invalid insertion point")
    (if tagged caller n then "Retains the item argument and accounts for growth on either exit"
     else "Consumes the item on success. Failed insertion retains the item and ring, with exact request effects") cost (contents α))
    (scalar n false [n-1]) (q.spec (α:=α)) (fun p => Insert.cases_ p q)
/-- A resident may itself be a nominal sum. Only a distinct result
    type wraps the extracted value. -/
private def taking (wordPair : Bool) (t : Ty)
    (build : (α : Type) → [Resident α] → Option Collection.Dense.Edit.Format → Contract) : Contract :=
  let f : Option Collection.Dense.Edit.Format := if tagged caller 2 then some .pair else do
    let (p,proc) ← caller
    let [_,out] := proc.args | none
    let .named name _ := out.ty | none
    guard (out.ty != t)
    Collection.Dense.Edit.Format.sum? p name
  let c := byItem t (f.any fun form => wordPair || form != .pair) (fun α _ => build α f)
  let text := c.meaning
  let reply := match f with
    | some .optional => {text with frame:=local_ ++ ". Tag 1 carries the item and tag 0 has no payload"}
    | some .result => {text with frame:=local_ ++ ". Tag 0 carries the item and tag 1 carries zero"}
    | _ => outcome f.isSome text
  {c with meaning:=reply}

def pop (wordPair : Bool) (t : Ty) (q : Pop.Operation) : Contract := taking caller wordPair t fun α _ f =>
  let words := (Resident.scalar? (α:=α)).isSome
  let input := match q.kind with
    | .deque => contents α
    | .iter => if words then "An iterator owning a valid word ring" else "An iterator owning a valid ring of arbitrary residents"
  ⟨model "Pop.Operation.spec" ("Removes and returns the "++q.side.name++" item") exhausted local_ (input:=input),
    _,q.spec (α:=α) f,fun p proc => Pop.read? p proc q f⟩
def remove (t : Ty) := byItem t (tagged caller 3) fun α _ => exposed caller (model "Remove.spec" "Removes and returns the indexed item, preserving the order of the others"
  bad local_ cost (contents α)) (scalar 2 true) (Remove.spec (α:=α)) Remove.cases_
def swap (t : Ty) (q : Swap.Operation) (success : String) := byItem t (q != .swap && tagged caller 3) fun α _ =>
  exposed caller (model "Swap.Operation.spec" success bad local_ (input:=contents α)) (if q=.swap then scalar 3 else scalar 2 true)
    (q.spec (α:=α)) (fun p => Swap.cases_ p q)
def rotate (q : Rotate.Operation) (direction : String) :=
  exposed caller (model "Rotate.Operation.spec" ("Rotates the logical sequence "++direction++" by the count")
    "Refuses a count larger than the length" local_ "positions moved in a partially filled ring" residents)
    (scalar 2) (q.spec (α:=Reference.Value)) (fun p => Rotate.Public.cases_ p q)
def contiguous := exposed caller (model "Contiguous.spec" "Moves the complete sequence into one contiguous run" always local_ (input:=residents))
  (scalar 1) (Contiguous.spec (α:=Reference.Value)) Contiguous.paths
def resize (q : Resize.Operation) (success : String) (α : Type := Reference.Value) [Resident α] : Contract :=
  exposed caller
    (model "Resize.Operation.spec" success (if q=.resize then alloc else always)
      "Tracks reservation and releases deleted items in logical order" "items inserted or removed"
      (contents α))
    (scalar (1+q.arity.size)) (q.spec (α:=α)) (fun p => Resize.Public.paths p q)
def clear := exposed caller (model "Resize.Operation.spec" "Releases all items in order and resets the head" always
    "Preserves capacity" "input length" residents)
  (scalar 1) (Resize.Operation.clear.spec (α:=Reference.Value)) (fun p => Resize.Public.paths p .clear)

def acquire (q : Acquire.Operation) : Contract :=
  ⟨model "Acquire.Operation.spec" (if q=.iter then "Borrows the whole sequence" else "Borrows the requested half-open interval")
    (if q=.iter then always else "Refuses reversed or out-of-range endpoints") readOnly (input:=residents),
    _,q.spec (α:=Reference.Value) true,fun p proc => Acquire.raw? p proc q Reference.Value⟩
def iter (t : Ty) (q : Iter.Operation) (success : String) := byItem t (tagged caller 3) fun α _ =>
  let words := (Resident.scalar? (α:=α)).isSome
  let result := match words,q with
    | true,.next => "Returns the first remaining word"
    | true,.back => "Returns the last remaining word"
    | _,_ => success
  exposed caller (model "Iter.Operation.spec" result (if q=.len then always else exhausted)
    "Retains the underlying ring and memory, returning the precise remaining window"
    (input:=if words then "A valid word ring and its anchored window"
      else "A valid ring of arbitrary residents and its anchored window"))
    (if q=.len then scalar 2 true else borrow 2) (q.spec (α:=α)) (fun p => Iter.cases_ p q)
def into (q : Into.Operation) (result frame : String) (layout : Layout) :=
  exposed caller (model "Into.Operation.spec" result always frame "live items"
    (if q=.construct then residents else "An iterator owning a valid ring of arbitrary residents"))
    layout (q.spec (α:=Reference.Value)) (fun p => Into.cases_ p q)
def remaining : Layout :=
  ⟨[.input 0,.vacant],.original,[.vacant,(Layout.Place.output 0).field 0],[]⟩
def intoLen : Layout :=
  ⟨[(Layout.Place.input 0).loan,.vacant],.original,[(Layout.Place.output 0).loan,.output 2],[]⟩

def releaseIterator : Contract :=
  ⟨model "Into.Release.spec" "Releases an exhausted iterator" "Retains the iterator while items remain" dispose
    (input:="An iterator owning a valid ring of arbitrary residents"),
    _,Into.Release.spec,fun p => (Into.Release.paths p).certify?⟩

def drainLayout : Layout := {packed [some 0,some 1,some 2,none] 3 with
  refusal := [(Layout.Place.output 3).field 1,.output 1,.output 2,.vacant]}
def drain := exposed caller (model "Drain.start" "Creates a drain over the selected half-open interval"
  "Refuses reversed or out-of-range endpoints, returning the original ring" "Transfers the ring on success, with memory retained" (input:=residents))
  drainLayout (Drain.start (α:=Reference.Value)) Drain.Open.paths
def drainLen := exposed caller (model "Drain.length" "Returns the number of remaining selected items" always readOnly (input:=cursor))
  (scalar 1 true) (Drain.length (α:=Reference.Value)) Drain.Read.lenPaths
def drainNext (wordPair : Bool) (t : Ty) (s : Side) : Contract := taking caller wordPair t fun α _ f =>
  let input := if (Resident.scalar? (α:=α)).isSome then "A valid word drain with an unread interval inside the selected window" else cursor
  ⟨model (if f.isSome then "Drain.advance" else "Drain.advanceRaw")
    ("Returns the "++s.name++" unread resident, advancing that endpoint") exhausted local_ (input:=input),
    _,Drain.advance (α:=α) s f,fun p proc => Drain.Read.next? p proc s f⟩
def finish : Contract :=
  let explicit := packedReply caller 1
  let claim := model (if explicit then "Drain.finish" else "Drain.Close.spec")
    "Closes the gap and returns the ring with the entire selected interval removed"
    "Refuses a drain with live items, retaining the drain" "Transfers custody of the ring. Preserves capacity and memory" cost cursor
  if explicit then
    ⟨outcome true claim,_,Drain.finish (α:=Reference.Value),fun p => (Drain.Dispose.finishPaths p).certify?⟩
  else ⟨claim,_,Drain.Close.spec (α:=Reference.Value),Forward.read? 2 finishWidth Drain.Close.raw?⟩
def closeAll : Contract :=
  ⟨model "Drain.Dispose.closeAll" "Releases unread items from the front and returns the ordered survivors"
    always "Preserves capacity and accounts for each release"
    "remaining items and shorter side of the gap" cursor,
    _,Drain.Dispose.closeAll (α:=Reference.Value),Forward.read? 2 (fun _ => ⟨rfl,rfl⟩) Drain.Dispose.closeAll?⟩
def discard := exposed caller (model "Drain.discard" "Consumes remaining items, closes the gap and drops the ring" always dispose
  "remaining items and shorter side of the gap" cursor) (scalar 1) (Drain.discard (α:=Reference.Value)) Drain.Dispose.releasePaths

def base : String → Option Contract
  | "deque_len" => some (read caller .len "Returns the length" (scalar 1 true))
  | "deque_capacity" => some (read caller .capacity "Returns the capacity" (scalar 1 true))
  | "deque_get" => some (read caller .get "Returns a shared reference to the indexed word" (borrow 2))
  | "deque_drop" => some (read caller .release "Disposes the ring" (scalar 1))
  | _ => none

def select (wordPair : Bool) : Registry
  | "deque_drain",[_] => some (drain caller)
  | "deque_drain_len",[_] => some (drainLen caller)
  | "deque_drain_next",[t] => some (drainNext caller wordPair t .front)
  | "deque_drain_next_back",[t] => some (drainNext caller wordPair t .back)
  | "deque_drain_finish_empty",[_] => some (finish caller)
  | "deque_drain_close",[_] => some closeAll
  | "deque_drain_discard",[_] => some (discard caller)
  | "deque_make_contiguous",[_] => some (contiguous caller)
  | "deque_rotate_left",[_] => some (rotate caller .left "left")
  | "deque_rotate_right",[_] => some (rotate caller .right "right")
  | "deque_swap",[t] => some (swap caller t .swap "Exchanges the two indexed items")
  | "deque_swap_remove_front",[t] => some (swap caller t (.remove .front) "Exchanges the indexed item with the front, then removes and returns it")
  | "deque_swap_remove_back",[t] => some (swap caller t (.remove .back) "Exchanges the indexed item with the back, then removes and returns it")
  | "deque_front",[_] => some (endpoint .front)
  | "deque_back",[_] => some (endpoint .back)
  | "deque_run_len",[_] => some runLen
  | "deque_run_get",[_] => some runGet
  | "deque_iter",[_] => some (acquire .iter)
  | "deque_range",[_] => some (acquire .range)
  | "deque_iter_len",[t] => some (iter caller t .len "Returns the window length")
  | "deque_iter_next",[t] => some (iter caller t .next "Borrows the first remaining resident and advances the front")
  | "deque_iter_next_back",[t] => some (iter caller t .back "Borrows the last remaining resident and retreats the back")
  | "deque_append",[_] => some append
  | "deque_split_off",[_] => some splitOff
  | "deque_shrink_to",[_] => some (shrink false)
  | "deque_shrink_to_fit",[_] => some (shrink true)
  | "deque_release_empty",[_] => some releaseEmpty
  | "deque_is_empty",[_] => some isEmpty
  | "deque_truncate",[_] => some (resize caller .truncate "Keeps at most the requested prefix")
  | "deque_clear",[_] => some (clear caller)
  | "deque_resize_copy",[ty] =>
    let result := "Truncates to the requested length or extends with the supplied value"
    some (if ty == .word then resize caller .resize result UInt64 else resize caller .resize result)
  | "deque_init",[_] => some (init caller)
  | "deque_push_front",[t] => some (push caller t (.push .front) 2 "at the front")
  | "deque_push_back",[t] => some (push caller t (.push .back) 2 "at the back")
  | "deque_insert",[t] => some (push caller t .insert 3 "at the requested position")
  | "deque_remove",[t] => some (remove caller t)
  | "deque_pop_front",[t] => some (pop caller wordPair t ⟨.deque,.front⟩)
  | "deque_pop_back",[t] => some (pop caller wordPair t ⟨.deque,.back⟩)
  | "deque_into_iter",[_] => some (into caller .construct "Returns an owning iterator" "Transfers the ring to the iterator" (packed [some 0,none] 1))
  | "deque_into_len",[_] => some (into caller .len "Returns the number of remaining items" readOnly intoLen)
  | "deque_into_remaining",[_] => some (into none .len "Returns the remaining ring" "Transfers the ring from the iterator, retaining memory" remaining)
  | "deque_into_discard",[_] => some (into caller .discard "Disposes the remaining residents in logical order" dispose (scalar 1))
  | "deque_into_release_empty",[_] => some releaseIterator
  | "deque_into_next",[t] => some (pop caller wordPair t ⟨.iter,.front⟩)
  | "deque_into_next_back",[t] => some (pop caller wordPair t ⟨.iter,.back⟩)
  | "deque_reserve",[_] => some (reserve caller .reserve "geometric")
  | "deque_reserve_exact",[_] => some (reserve caller .exact "exact")
  | name,[.word] => base caller name
  | "deque_len",[_] => some (metric false)
  | "deque_capacity",[_] => some (metric true)
  | "deque_drop",[_] => some drop
  | _,_ => none

def get : Registry := select none false

end Vive.Core.Reference.Library.WordDeque.Methods
