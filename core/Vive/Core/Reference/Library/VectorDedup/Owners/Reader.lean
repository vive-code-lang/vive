-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDedup.Owners.Compact

namespace Vive.Core.Reference.Library.VectorDedup.Owners
open Machine
open OwnerKey (Key)

private def slots (r : Input) (i : Option Nat) (loan : Bool) : Slots :=
  #[some (.buffer r.cap (residents r.keys)),none,none,none,none,i.map (fun j => .word j.toUInt64),
    if loan then some (Scan.view r) else none,none,none]

private theorem prepare (h : Certificate p q) (r : Input) (ks : List Key) (x : Key) (ys : List Key)
    (present : r.keys = ks++x::ys) :
    Returns p r.policy (18*size ys+10) ⟨q,3,slots r (some ks.length) false⟩ r.mem true
      (Compact.vector r.cap (ks++(fold x ys).kept)) (settle r.mem (fold x ys).released) := by
  let cut := ks.length
  let w := Compact.window ks 0 x ys
  let cursor := Core.Compaction.mk (residents ks) 0 (x.owner :: ys.map Key.owner)
  let before := slots r (some cut) false
  let open_ : Slots := #[none,some (.compact r.cap cursor),none,none,none,word cut.toUInt64,none,none,none]
  let live := Compact.live r.cap cut w none
  let taken := live.set! 7 none
  have valid : cut ≤ (residents r.keys).size := by simp [cut,residents,present]
  have fits : cut < UInt64.size := by
    have e := r.fits
    simp only [present,List.length_append,List.length_cons] at e;unfold cut;omega
  have partition : Core.Compaction.startAt (residents r.keys) cut = cursor := by
    simp [Core.Compaction.startAt,residents,present,cut,cursor]
  have begin_ : runOp r.policy before r.mem (.compactOpen 1 0 (.reg 5)) =
      .ok ⟨true,open_,r.mem⟩ := by
    rw [compactOpen_at _ _ _ _ _ r.cap (residents r.keys) _ cut.toUInt64 rfl rfl,
        UInt64.toNat_ofNat_of_lt' fits,if_pos valid,partition]
    rfl
  have take : runOp r.policy open_ r.mem (.compactNext 1 2) = .ok ⟨true,taken,r.mem⟩ := rfl
  have loan : runOp r.policy taken r.mem (.borrow 7 2 {}) = .ok ⟨true,live,r.mem⟩ := rfl
  have keep := Compact.loop (cap:=r.cap) (cut:=cut) (policy:=r.policy) h ks 0 x ys none r.mem
  exact ((keep.before (step (h.body.site 5) loan)).before
    (step (h.body.site 4) take)).before (step (h.body.site 3) begin_)

private theorem resume (h : Certificate p q) (r : Input) :
    let pos := first r.keys
    Returns p r.policy (18*size r.keys+11) ⟨q,if pos.isSome then 2 else 26,slots r pos true⟩
      r.mem true (Compact.vector r.cap (run r.keys).kept) (settle r.mem (run r.keys).released) := by
  have free (i : Option Nat) : runOp r.policy (slots r i true) r.mem (.drop 6) =
      .ok ⟨true,slots r i false,r.mem⟩ := Scan.drop_view (v:=.buffer r.cap (residents r.keys)) rfl
  dsimp only
  cases pos : first r.keys with
  | none =>
    rw [unique pos]
    let f := slots r none false
    have same_ : Returns p r.policy 1 ⟨q,27,f⟩ r.mem true (Compact.vector r.cap r.keys) r.mem :=
      ⟨f,ret (h.body.site 27),rfl⟩
    exact (same_.before (step (h.body.site 26) (free none))).extend (by omega)
  | some i =>
    obtain ⟨ks,x,ys,rfl,present,split⟩ := located pos
    rw [split]
    have go := prepare h r ks x ys present
    have bound := size_suffix (ks++[x]) ys
    simp only [List.append_assoc,List.singleton_append,←present] at bound
    exact (go.before (step (h.body.site 2) (free (some ks.length)))).extend (by omega)

/-- Scan without modifying residents. Only when a duplicate exists,
    compact from the earlier resident of that pair and close the cursor. -/
theorem Certificate.executes (h : Certificate p q) (r : Input) :
    (spec r).runs p q (18+34*size r.keys) := by
  have borrowed : runOp r.policy (slots r none false) r.mem (.borrow 6 0 {}) =
      .ok ⟨true,slots r none true,r.mem⟩ := rfl
  have called := h.scan.call (s:=slots r none true) (h.body.site 1) rfl
    (h.scan.cert.returns r) (by exact Nat.le_refl 2) rfl (resume h r)
  dsimp only [Adapter.Call.runs,spec]
  rw [frame,entry_vacant_locals h.body.vacant]
  exact (called.before (step (h.body.site 0) borrowed)).extend (by omega)

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation spec p q) := do
  let scan ← Worker.find? p q 1 (Scan.certify? p)
  let close ← Worker.find? p q 20 Compaction.Finish.certify?
  let body ← body? q (code scan.name scan.cert.cmp.name close.name) 8
  return ⟨⟨18,34⟩,Certificate.executes ⟨scan,close,body.down⟩⟩

end Vive.Core.Reference.Library.VectorDedup.Owners
