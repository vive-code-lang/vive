-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Lines.Client
import Vive.C.Callback.Lines.Weight

/-! Verify the emitted outer client’s captures, continuation after success, refusal branch and final word publication. A provider may edit the row counter before either return. Combined with the concrete scan, the public result is the weighted sum plus the number of completed row increments. -/
namespace Vive.C.Callback.Lines

open Core.Reference.Library
open VisitLines.Score (Config Handler)
open Views (Descriptor Heap)
open Workers (Path Term)
namespace Score

def path (c : Config) (l : Port u symbol s t) (name : String) (tag : Bool) : Path :=
  let limit := Term.cell 0
  let rows := Term.cell 1
  let total := Term.cell 2
  let before := fields c limit (.word c.first)
  let after_ := fields c limit rows
  let status := Status.ofBool tag
  let offer := Workers.Offer.mk (modes l.alias 2) (leaf s.worker before after_ 0 status (if tag then some total else none))
  callPath name (some limit) offer status (if tag then some (.plus total rows) else none)

structure Client (c : Config) (l : Port u sym s t) (name : String) : Prop where
  callback : Weigh c l
  yes : (path c l name true).check (Workers.program u)
  no : (path c l name false).check (Workers.program u)

instance : Decidable (Client c l name) := decidable_of_iff' _
  ⟨fun h => And.intro h.callback (And.intro h.yes h.no),fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

def issued (c : Config) (key : String) (d : Descriptor) (limit rows : UInt64) (total : Slot) :=
  leaf key (fields c limit c.first) (fields c limit rows) d (.ofBool total.isSome) total

def answer (c : Config) (key : String) (d : Descriptor) (limit rows : UInt64) (total : Slot) : Workers.Answer UInt64 Descriptor :=
  ⟨⟨.ofBool total.isSome,publicArgs d (some limit) (total.map (·+rows))⟩,[issued c key d limit rows total]⟩

section
variable {l : Port u sym s t} {c : Config} (b : Client c l name) (ready : Ready u n)
include ready

include b in
theorem Client.reply {h : Workers.Host UInt64 Descriptor} (rows : UInt64) (total : Slot)
    (supply : h s.worker (modes l.alias 2) (args (fields c limit c.first) d) = some (issued c s.worker d limit rows total).returned) :
    Workers.invoke u h n name (publicModes true) (publicArgs d (some limit) none) =
      some (answer c s.worker d limit rows total) := by
  let p := path c l name total.isSome
  let env := Workers.point d [limit,rows,total.getD 0]
  have offered : Workers.Supplies env p.offer h := by
    intro t ht
    cases ht
    rcases c with ⟨r,_,_⟩
    cases r <;> cases total <;> exact supply
  have test : Workers.Valid env p.side := by simp [Workers.Valid,p,path,callPath]
  have works : p.check (Workers.program u) := by cases total <;> first | exact b.yes | exact b.no
  have done_ := p.exec works test offered ready
  rcases c with ⟨r,_,_⟩
  cases r <;> cases total <;> exact done_

open VisitLines.Score (accepted row weighted amount)

def rows (c : Config) (lim : UInt64) (parts : List Core.Reference.ByteView) := row c c.first (accepted lim parts).length
def total (c : Config) (lim : UInt64) (parts : List Core.Reference.ByteView) := amount lim parts (weighted c c.first (accepted lim parts))

omit ready in
theorem formula (c : Config) (lim : UInt64) (parts : List Core.Reference.ByteView) :
    (total c lim parts).map (· + rows c lim parts) = VisitLines.Score.result c lim parts := by
  unfold total VisitLines.Score.result amount
  split <;> rfl

end

variable {l : Linked text u sym s t} {c : Config} (b : Client c l.toPort name) (ready : Ready u n)
include ready

theorem supplied (callback : Weigh c l.toPort) (q_ : Handler c p q)
    (ag : Reads heap d v (VisitLines.contents mem v)) (policy : Core.RunPolicy) :
    let parts := VisitLines.views mem v
    host text u n heap s.worker (modes l.alias 2) (args (fields c limit c.first) d) =
      some (issued c s.worker d limit (rows c limit parts) (total c limit parts)).returned := by
  have seen := callback.scan (l := l) (old := none) ready q_ ag limit policy
  rw [VisitLines.Score.initial_eq] at seen
  have r := callback.frame.supplies seen
  unfold observe at r
  dsimp only [retained] at r
  rw [captures] at r
  dsimp only [issued,leaf,rows,total]
  cases val : VisitLines.Score.amount limit _ _ <;> rw [val] at r <;> exact r

include b in
theorem Client.run (q_ : Handler c p q) (ag : Reads heap d v (VisitLines.contents mem v)) (policy : Core.RunPolicy) :
    let parts := VisitLines.views mem v
    Lines.run text u heap n name (publicModes true) (publicArgs d (some limit) none) =
      some (answer c s.worker d limit (rows c limit parts) (total c limit parts)) :=
  b.reply ready _ _ (supplied ready b.callback q_ ag policy)

end Score

end Vive.C.Callback.Lines
