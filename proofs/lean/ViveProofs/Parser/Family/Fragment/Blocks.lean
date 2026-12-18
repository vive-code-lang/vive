-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Fragment.Input

/-! Block placement uses a single traversal. It sees exactly the
    ordinary declaration and fragment trees, including their first
    refusal. Each position counts the preceding leaves. -/
namespace ViveProofs.Parser.Family.Fragment
open Vive.Surface.Frame (ExpandedRow)
open Vive.Surface.Frame.FamilyPass (Prepared)
open Vive.Surface.Frame.FamilyFragment (Batch Active Pending invokes indentation)
open Vive.Surface.Frame.FamilyFragment.Body (Blocks hole supplied start close line collect)
open Vive.Surface.Frame.FamilyBody (padding content)

def indented (site : ExpandedRow) (rs : List ExpandedRow) :=
  (rs.find? (fun r => content r.text)).any fun r => padding r.text > padding site.text

private theorem supplied_eq (site) (ps : List Pending) :
    supplied site ps = indented site (ps.map Prod.fst) := by
  induction ps with
  | nil => simp [supplied,indented]
  | cons x xs ih =>
    rcases x with ⟨r,a⟩
    cases h : content r.text <;> simp [supplied,indented,h,ih]

def pieces (ts : List Tree) (ignore : Nat → Bool)
    (i : Nat) (seen : Array ExpandedRow) (out : Blocks) (more : List ExpandedRow := []) : Blocks :=
  match ts with
  | [] => out
  | .leaf r :: tail =>
    let next := out.map fun xs => xs.push (line r seen.size (ignore i))
    pieces tail ignore (i+1) (seen.push r) next more
  | .branch r u kids :: tail =>
    let before := start out ((hole u).isSome || indented r (tail.map Tree.row ++ more)) seen
    let nested := pieces kids (fun _ => false) 0 seen (before.map fun _ => #[])
    pieces tail ignore (i+1) (seen ++ (leaves kids).toArray) (close r u (hole u) before nested) more
termination_by sizeOf ts

private theorem done : collect path fs [] ignore i batch out = .ok (batch,out) := by rw [collect]; rfl

private theorem shift (b : Batch) (r) (ts) :
    extend {b with rows:=b.rows.push r} ts = extend b (.leaf r :: ts) := by
  simp [extend,leaves,Tree.changed,←Array.toList_inj]

private theorem join (b : Batch) (r) (u) (cs ts) :
    extend (extend {b with expanded:=true} cs) ts = extend b (.branch r u cs :: ts) := by
  simp [extend,leaves,Tree.changed]

private theorem descend (h : Ready path fs r a u kids) (ok : ignore i = false) :
    collect path fs ((r,a)::tail) ignore i b out = (do
      let before := start out ((hole u).isSome || supplied r tail) b.rows
      let (next,children) ← collect path fs (under (a.enter r u) kids) (fun _ => false) 0
        {b with expanded:=true} (before.map fun _ => #[])
      collect path fs tail ignore (i+1) next (close r u (hole u) before children)) := by
  rw [collect,ok,invokes_iff.mpr h.1]
  simp only [Bool.not_false,Bool.true_and,↓reduceIte,resolve_iff.mpr h.2.1,bind,Except.bind,
    suppliedRows_iff.mpr ⟨kids,h.2.2,rfl⟩,List.append_nil]

private theorem Forest.blocks (h : Forest path fs ps ts) (tail : List Pending) (i : Nat) (b : Batch) (out : Blocks) :
    collect path fs (ps++tail) (fun _ => false) i b out =
      collect path fs tail (fun _ => false) (i+ps.length) (extend b ts)
        (pieces ts (fun _ => false) i b.rows out (tail.map Prod.fst)) := by
  induction h generalizing tail i b out with
  | empty => simp [pieces]
  | leaf plain _ ih =>
    rw [List.cons_append,collect]
    simp only [Bool.not_false,Bool.true_and,if_neg (mt invokes_iff.mp plain)]
    rw [ih,pieces,shift]
    simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  | @branch r a u _ _ stack _ ready _ following kids rest =>
    rw [List.cons_append,descend ready rfl]
    have inner := kids [] 0 {b with expanded:=true} ((start out ((hole u).isSome || supplied r (stack ++ tail)) b.rows).map fun _ => #[])
    rw [List.append_nil,done] at inner
    simp only [inner,bind,Except.bind]
    rw [rest,pieces,←join,supplied_eq,List.map_append,following.roots]
    simp [extend,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

private def numbered (fs : Context) (n : Nat) (rs : List ExpandedRow) : List Pending :=
  rs.mapIdx fun i r => (r,(activeAt fs (i+n)))

private theorem numbered_cons : numbered fs n (r::rs) = (r,(activeAt fs n)) :: numbered fs (n+1) rs := by
  simp [numbered, List.mapIdx_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

private theorem numbered_rows (i) (rs) : (numbered fs i rs).map Prod.fst = rs := by
  induction rs generalizing i with
  | nil => simp [numbered]
  | cons _ _ ih => simp [numbered_cons,ih]

private theorem Series.blocks {rows : List ExpandedRow} (h : Series path fs m i rows ts) (same : ∀ i, ignore i = true ↔ m i)
    (tail : List Pending) (b : Batch) (out : Blocks) :
    collect path fs (numbered fs i rows ++ tail) ignore i b out =
      collect path fs tail ignore (i+rows.length) (extend b ts) (pieces ts ignore i b.rows out (tail.map Prod.fst)) := by
  induction h generalizing tail b out with
  | nil => simp [numbered,pieces]
  | @next n r _ rs _ head following rest =>
    rw [numbered_cons,List.cons_append]
    cases head with
    | leaf copy =>
      have no : ¬(!ignore n && invokes r) := by
        intro hit
        obtain ⟨neg,pos⟩ := Bool.and_eq_true_iff.mp hit
        exact copy ⟨fun yes => by simp [(same n).mpr yes] at neg, invokes_iff.mp pos⟩
      rw [collect,if_neg no,rest,pieces,shift]
      simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
    | @branch u _ _ visible ready kids =>
      rw [descend ready (Bool.eq_false_iff.mpr (mt (same _).mp visible))]
      have inner := kids.blocks [] 0 {b with expanded:=true} ((start out ((hole u).isSome || supplied r (numbered fs (n+1) rs ++ tail)) b.rows).map fun _ => #[])
      rw [List.append_nil,done] at inner
      simp only [inner,bind,Except.bind]
      rw [rest,pieces,←join,supplied_eq,List.map_append,numbered_rows,following.rows]
      simp [extend,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

private theorem Fault.blocks (h : Fault path fs r a msg) (ok : ignore i = false) :
    collect path fs ((r,a)::tail) ignore i b out = .error msg := by
  cases h with
  | request inv bad =>
    rw [collect,ok,invokes_iff.mpr inv]
    simp only [Bool.not_false,Bool.true_and,↓reduceIte,refused_iff.mpr bad,bind,Except.bind]
  | render inv picked bad =>
    rw [collect,ok,invokes_iff.mpr inv]
    simp only [Bool.not_false,Bool.true_and,↓reduceIte,resolve_iff.mpr picked,bind,Except.bind,suppliedFailed_iff.mpr bad]

private theorem Rejected.blocks (h : Rejected path fs ps msg) :
    collect path fs ps (fun _ => false) i b out = .error msg := by
  induction h generalizing i b out with
  | first bad => exact bad.blocks rfl
  | child ready _ ih => rw [descend ready rfl]; simp only [ih,bind,Except.bind]
  | @later x t xs _ one _ ih =>
    change collect path fs ([x] ++ xs) _ _ _ _ = _
    rw [one.blocks,ih]

private theorem Forest.collected (h : Forest path fs ps ts) :
    collect path fs ps (fun _ => false) i b out =
      .ok (extend b ts,pieces ts (fun _ => false) i b.rows out) := by
  have step := h.blocks [] i b out
  rwa [List.append_nil,done] at step

/-- An unmasked stack yields exactly its forest's leaves and block placements. -/
theorem collect_iff :
    collect path fs ps (fun _ => false) i b out = .ok pair ↔
      ∃ ts, Forest path fs ps ts ∧ pair = (extend b ts,pieces ts (fun _ => false) i b.rows out) := by
  constructor
  · intro hit
    rcases outcome path fs ps with ⟨ts,tree⟩ | ⟨_,bad⟩
    · exact ⟨ts,tree,Except.ok.inj (hit.symm.trans tree.collected)⟩
    · rw [bad.blocks] at hit; cases hit
  · rintro ⟨_,tree,rfl⟩; exact tree.collected

theorem collect_failed :
    collect path fs ps (fun _ => false) i b out = .error msg ↔ Rejected path fs ps msg := by
  constructor
  · intro hit
    rcases outcome path fs ps with ⟨_,tree⟩ | ⟨_,bad⟩
    · rw [tree.collected] at hit; cases hit
    · rw [bad.blocks] at hit; cases hit; exact bad
  · exact fun bad => bad.blocks

private theorem Failure.blocks (h : Failure path fs m i rows msg) (same : ∀ i, ignore i = true ↔ m i) :
    collect path fs (numbered fs i rows) ignore i b out = .error msg := by
  induction h generalizing b out with
  | @first i r msg rs issue =>
    have ok := Bool.eq_false_iff.mpr (mt (same _).mp issue.1.1)
    rw [numbered_cons]
    cases issue.2 with
    | first fault => exact fault.blocks ok
    | child ready bad => rw [descend ready ok]; simp only [bad.blocks,bind,Except.bind]
    | later _ bad => cases bad
  | @later i r t rs _ one _ ih =>
    have eq : numbered fs i (r :: rs) = numbered fs i [r] ++ numbered fs (i+1) rs := by
      rw [numbered_cons,numbered_cons]; rfl
    rw [eq]
    rw [(Series.next one Series.nil).blocks same]
    exact ih

open Vive.Surface.Frame.FamilyFragment.Body renaming read → readBlocks

def blocks (p : Prepared) (ts : List Tree) : Blocks :=
  if interested p then pieces ts (hidden p).contains 1 #[] none else none

/-- Test the selected definitions, independent of any unused imports. -/
def Ordinary : List Tree → Prop
  | [] => True
  | .leaf _ :: tail => Ordinary tail
  | .branch r u kids :: tail => hole u = none ∧ indented r (tail.map Tree.row) = false ∧ Ordinary kids ∧ Ordinary tail
termination_by ts => sizeOf ts

private theorem skipped (ts : List Tree) (h : Ordinary ts) :
    pieces ts ignore i seen none = none := by
  match ts with
  | [] => simp [pieces]
  | .leaf _ :: tail =>
    rw [Ordinary] at h
    rw [pieces]
    exact skipped tail h
  | .branch _ _ kids :: tail =>
    rw [Ordinary] at h
    simp [pieces,h.1,h.2.1,start,close,skipped kids h.2.2.1,skipped tail h.2.2.2]
termination_by sizeOf ts

theorem Ordinary.blocks (h : Ordinary ts) : blocks p ts = none := by
  simp [Fragment.blocks,skipped ts h]

private theorem Roots.issue (roots : Roots path p ts) :
    readBlocks path p = .ok (extend (initial p) ts,blocks p ts) := by
  unfold readBlocks blocks
  dsimp only [interested]
  split
  · have step := Series.blocks roots (mask p) [] (initial p) none
    rw [List.append_nil,done] at step
    simpa only [numbered,activeAt,initial,inputs] using step
  · rename_i no
    change ¬interested p at no
    obtain ⟨_,plain,copy⟩ := idle (path:=path) no
    rw [Series.unique roots plain,copy]

private theorem Interrupted.issue (issue : Interrupted path p msg) :
    readBlocks path p = .error msg := by
  unfold readBlocks
  dsimp only
  split
  · have step := Failure.blocks issue (mask p) (b:=initial p) (out:=none)
    simpa only [numbered,activeAt,initial,inputs] using step
  · rename_i no
    change ¬interested p at no
    obtain ⟨_,plain,_⟩ := idle (path:=path) no
    have step := Series.blocks plain (mask p) [] (initial p) none
    rw [List.append_nil,done,Failure.blocks issue (mask p)] at step
    cases step

theorem read_iff :
    readBlocks path p = .ok pair ↔ ∃ ts, Roots path p ts ∧ pair = (extend (initial p) ts,blocks p ts) := by
  constructor
  · intro hit
    rcases seriesOutcome path p (Protected p) 1 (inputs path p) with ⟨ts,roots⟩ | ⟨_,bad⟩
    · exact ⟨ts,roots,Except.ok.inj (hit.symm.trans (Roots.issue roots))⟩
    · rw [Interrupted.issue bad] at hit; cases hit
  · rintro ⟨_,roots,rfl⟩; exact roots.issue

theorem read_failed :
    readBlocks path p = .error msg ↔ Interrupted path p msg := by
  constructor
  · intro hit
    rcases seriesOutcome path p (Protected p) 1 (inputs path p) with ⟨_,roots⟩ | ⟨_,bad⟩
    · rw [Roots.issue roots] at hit; cases hit
    · rw [Interrupted.issue bad] at hit; cases hit; exact bad
  · exact fun issue => issue.issue

end ViveProofs.Parser.Family.Fragment
