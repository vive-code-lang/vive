-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Endian.Field
import Vive.Core.Reference.Library.Endian.Actions
import Vive.Core.Reference.Library.Endian.Guard
import Vive.Core.Reference.Library.Adapter.Layout

/-! Check the complete selected instruction path for every
    width and preflight outcome. The loop trip count comes
    from the checked field width. -/
namespace Vive.Core.Reference.Library.Endian

open Adapter
private def paths (s : Format) (q : Operation) (p : Checked) : Cases (spec s q) Route Mark Part p where
  all := Route.all
  covers := Route.covers
  classify := classify
  world := env s
  pattern := pattern q
  meaning := describes q s
  reader t := {
    trips := width t
    compare := compare s t
    calculate := calculate s t
    primitive := fun op frame m => primitive s t op frame m <|> structured? (fun x : Input t => values s x.val) op frame m }

def certify? (p : Checked) (proc : CheckedProc) (s : Format) (q : Operation) : Option (Certificate p proc s q) :=
  if h : q.shape proc then ((paths s q p).certify? proc).map (Certificate.mk h) else none

/-- A domain-constrained width is already known to be in 1..8 at entry. -/
private def admitted := Route.all.filter fun t => status .read t != .invalid

private theorem admits (x : Input t) : t ∈ admitted ↔ x.val.good := by
  simp only [admitted,List.mem_filter,Route.covers,true_and,←selected x .read,mode]
  by_cases ok : x.val.good <;> by_cases space : x.val.room <;> simp [ok,space]

private abbrev Sized := {r : Request // r.good}
private def typed (s : Format) (q : Operation) (x : Sized) := spec s q x.val
private def limited (s : Format) (q : Operation) (p : Checked) :
    Family (typed s q) {t // t ∈ admitted} Mark Part p where
  all := admitted.attach
  covers := List.mem_attach _
  input t := Input t.val
  request t x := ⟨x.val,(admits x).mp t.property⟩
  complete x :=
    let sample : Input (classify x.val) := ⟨x.val,rfl⟩
    ⟨⟨_,(admits sample).mpr x.property⟩,sample,rfl⟩
  world t := env s t.val
  pattern t := pattern q t.val
  meaning t := describes q s t.val
  reader t := (paths s q p).reader t.val

inductive Reply where | tagged | exits

private def layout (q : Operation) (r : Reply) : Layout :=
  let n := if q = .read then 2 else 3
  let base := (List.range n).map Layout.Place.input
  let tag := Layout.Place.output n
  let value := Layout.Place.output (n+1)
  let vacant := base ++ [.vacant]
  match r,q with
  | .tagged,_ =>
    let out := base ++ [.record [n,n+1]]
    ⟨vacant,.original,out,out⟩
  | .exits,.read => ⟨vacant,.tag tag 0,base ++ [value],vacant⟩
  | .exits,.write => ⟨vacant ++ [.vacant],.tag tag 0,base ++ [value,.vacant],vacant ++ [.record [n+1]]⟩

private def reply? (q : Operation) (proc : CheckedProc) : Option Reply :=
  let carrier : Ty → Ty := fun t => match t with | .integer (.fixed _ ⟨false,.u64⟩) => .word | _ => t
  let args : List (Ty × Bool) := proc.decl.args.map (fun a => (carrier a.ty,a.live))
  match q,args with
  | .read,[(.bytes,true),(.integer (.interval _ 1 8),true),(.named ..,false)]
  | .write,[(.mutbytes,true),(.integer (.interval _ 1 8),true),(.word,true),(.named ..,false)] => some .tagged
  | .read,[(.bytes,true),(.integer (.interval _ 1 8),true),(.word,false)]
  | .write,[(.mutbytes,true),(.integer (.interval _ 1 8),true),(.word,true),(.integer (.interval _ 1 8),false),(.named ..,false)] => some .exits
  | _,_ => none

def sized? (p : Checked) (proc : CheckedProc) (s : Format) (q : Operation) :
    Option ((r : Reply) × Implementation ((layout q r).spec (typed s q)) p proc) := do
  let r ← reply? q proc
  return ⟨r,← (limited s q p).project? (layout q r) proc⟩

end Vive.Core.Reference.Library.Endian
