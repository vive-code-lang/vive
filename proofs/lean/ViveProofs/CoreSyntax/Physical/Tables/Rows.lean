-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Tables.Series

/-! The number of entries is checked after expanding quoted byte
    sequences and is cumulative across physical rows. -/
namespace ViveProofs.CoreSyntax.Physical.Tables
open Vive.Core (WordWidth Line WordTable)
open Vive.Core.WordTable (appendEntry appendRow maxWord)
open Vive.Core.TableSpec (maxCount)

abbrev Row (w : WordWidth) (ln : Line) := Series (Entry w) ln.words
abbrev Rows (w : WordWidth) := Series (Row w)

private theorem empty_iff {p : List UInt64 → Prop} : Accept p #[] out ↔ p out.toList ∧ out.size ≤ maxCount := by
  constructor
  · rintro ⟨_,entries,cap,rfl⟩
    simpa [append] using And.intro entries cap
  · rintro ⟨ok,room⟩
    exact ⟨out.toList,ok,by simpa using room,by simp [append]⟩

theorem row_iff {init : Array UInt64} (room : init.size ≤ maxCount) :
    appendRow name wd (maxWord wd) init ln = .ok out ↔ Accept (Row wd ln) init out :=
  fold (f := appendEntry name ln.location wd (maxWord wd)) (p := Entry wd) (fun _ _ _ h => entry_iff h) ln.words room

theorem decode_iff : WordTable.decodeRow name wd ln = .ok out ↔ Row wd ln out.toList ∧ out.size ≤ maxCount :=
  (row_iff (by simp)).trans empty_iff

theorem rows_iff (rs : Array Line) :
    rs.foldlM (appendRow name w (maxWord w)) #[] = .ok out ↔ Rows w rs.toList out.toList ∧ out.size ≤ maxCount := by
  rw [← Array.foldlM_toList]
  exact (fold (f := appendRow name w (maxWord w)) (p := Row w) (fun _ _ _ h => row_iff h)
    rs.toList (data := #[]) (out := out) (by simp)).trans empty_iff

theorem Rows.origin (r : Rows w lines vals) (v : n ∈ vals) :
    ∃ ln ∈ lines, ∃ token ∈ ln.words, ∃ segment, Entry w token segment ∧ n ∈ segment := by
  obtain ⟨ln,m,_,items,h⟩ := r.value v
  exact ⟨ln,m,items.value h⟩

theorem Rows.fits (r : Rows w lines vals) (v : n ∈ vals) : Fits w n :=
  let ⟨_,_,_,_,_,entry,index⟩ := r.origin v
  entry.bound index

end ViveProofs.CoreSyntax.Physical.Tables
