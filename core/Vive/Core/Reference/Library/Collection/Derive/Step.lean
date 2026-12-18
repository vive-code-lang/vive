-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Reader

/-! Recover symbolic choices from one named source instruction.
    The candidate builder uses the same primitive vocabulary as
    the proof reader. A completed candidate is rechecked in full. -/
namespace Vive.Core.Reference.Library.Collection

namespace Derive

private def word? (f : Frame) (i : Arg) := (f.number? i).map Adapter.Formula.get
def demand? (f : Frame) : Op → Option Demand
  | .alloc _ a => (word? f a).map (.fresh .owner)
  | .init _ a => (word? f a).map (.fresh .buffer)
  | .sinit _ a => (word? f a).map (.fresh .sparse)
  | .reserve i n => do return .grow (← locate? f i).source (← word? f n)
  | .shrinkTo i n => do return .shrink (← locate? f i).source (← word? f n)
  | _ => none
def question? (past : List Action) (f : Frame) : Op → Option Question
  | .cmp op a b | .select op _ a b _ _ => do
    return .cmp op (← word? f a) (← word? f b)
  | .openSlice _ i start size => do
    return .range (← locate? f i).source (← word? f start) (← word? f size)
  | .borrowCell dst i pos => do
    if let some l := locate? f i then return .has l.source (← word? f pos)
    Mutation.query? f (.borrowCell dst i pos)
  | .load _ i a => do return .fits (← locate? f i).source (← word? f a) 1
  | .byteStore dst i val layout => do return .writable (← Packed.prepare? f dst i val layout).request
  | .octetLoad _ i a layout => do return (← Octets.find? f i).val.question (← word? f a) layout
  | .byteLoad _ i a layout => do return .fits (← locate? f i).source (← word? f a) (Load.width layout)
  | .openWindow addr => do return (← Region.prepare? f addr).request.question
  | .openSpan _ i a z => do
    return .fits (← locate? f i).source (← word? f a) (← word? f z)
  | .scalar _ (.integer ⟨.eq,_,_⟩ a b) => do return .cmp .eq (← word? f a) (← word? f b)
  | .scalar _ (.octetOfWord a) => do return .cmp .lt (← word? f a) 256
  | .divmod _ _ _ d => do return .cmp .eq (← word? f d) 0
  | .releaseEmpty i => do return .empty (← locate? f i).source
  | op => (demand? f op).map (.admit past) <|> Mutation.query? f op
private def action? (f : Frame) (ok : Bool) : Op → Option Action
  | .byteStore dst i val layout => do return .write (← Packed.prepare? f dst i val layout).request
  | .drop i => (f.slot i).map .drop
  | .releaseEmpty i => (locate? f i).map (fun t => .free t.source)
  | op => (demand? f op).map fun d => .request d ok

structure Step where
  ok : Bool
  out : Frame
  trace : List Action

private def tryStep (p : Checked) (op : Op) (f : Frame) (past : List Action) (known : List (Question × Bool)) (probe : Option Question) (reply : Bool) (act : List Action) :
    Option Step := do
  let leaf := success [] (past++act)
  let test := probe.elim leaf fun q => .branch q leaf leaf
  let test := known.foldl (fun t prior => if prior.2 then .branch prior.1 t leaf else .branch prior.1 leaf t) test
  let b : Branch ⟨[],test⟩ := test.choose (fun q => (known.lookup q).getD reply)
  let e ← (reader p b).effect? op f past.length
  return ⟨e.ok,e.out,act.take (e.final-past.length)⟩

private def act (p : Checked) (op : Op) (f : Frame) (past : List Action) (known : List (Question × Bool)) (probe : Option Question) (reply : Bool) : Option Step := do
  if let some e := tryStep p op f past known probe reply [] then return e
  let action ← action? f reply op
  tryStep p op f past known probe reply [action]

inductive Decision where
  | next (s : Step)
  | choose (q : Question) (yes no : Step)
def analyze (p : Checked) (op : Op) (f : Frame) (past : List Action) (known : List (Question × Bool)) : Option Decision := do
  let facts := match op with | .octetLoad .. => known | _ => []
  if let some e := act p op f past facts none true then return .next e
  let q ← question? past f op
  if let some (_,reply) := known.find? (fun (k,_) => k==q) then
    return .next (← act p op f past facts q reply)
  return .choose q (← act p op f past facts q true) (← act p op f past facts q false)
end Derive

end Vive.Core.Reference.Library.Collection
