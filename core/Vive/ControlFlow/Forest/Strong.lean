-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow.Components

/-! Every forward-closed region is a union of whole components. Finishing
    order keeps reverse walks from crossing its boundary. -/
namespace Vive.ControlFlow.Forest

private theorem stack (g : Graph) (seen : Array Bool) (todo rest : Stack) (done extra : List Nat) :
    walk g seen (todo ++ rest) (done ++ extra) =
      (walk g seen todo done).bind fun (mid,xs) => walk g mid rest (xs ++ extra) := by
  fun_induction walk g seen todo done
  · rw [List.nil_append,walk]; rfl
  · rename_i ih
    rw [List.cons_append,walk,walk]
    exact ih
  · rename_i bad
    rw [List.cons_append,absent bad,absent bad]; rfl
  · rename_i eq ih
    rw [List.cons_append,revisit eq,revisit eq]
    exact ih
  · rename_i eq update ih
    rw [List.cons_append,begin eq,begin eq]
    simpa only [push,push_eq,List.append_assoc,List.cons_append] using ih

private theorem fresh {roots : List Nat} (ran : walk g seen (roots.map Int.ofNat) [] = some (after,out)) (v) :
    v ∈ out ↔ ¬Marked seen v ∧ Marked after v := by
  simpa [List.mem_map,-Int.ofNat_eq_coe] using (walked ran).finished v

private theorem spread {P : Nat → Prop} (ran : walk g seen todo done = some (after,out))
    (roots : ∀ v, Int.ofNat v ∈ todo → ¬Marked seen v → P v)
    (closed : ∀ v, P v → ∀ w ∈ g[v]!, ¬Marked seen w → P w) :
    ∀ v, ¬Marked seen v → Marked after v → P v := by
  fun_induction walk g seen todo done
  · rw [walk] at ran
    cases Option.some.inj ran
    exact fun _ no yes => (no yes).elim
  · rename_i ih
    rw [walk] at ran
    exact ih ran (fun v mem => roots v (List.mem_cons_of_mem _ mem)) closed
  · rename_i bad
    rw [absent bad] at ran; contradiction
  · rename_i eq ih
    rw [revisit eq] at ran
    exact ih ran (fun v mem => roots v (List.mem_cons_of_mem _ mem)) closed
  · rename_i seen done pc rest eq update ih
    rw [begin eq] at ran
    have now := roots pc List.mem_cons_self (by simp [Marked,eq])
    have old : ∀ v, ¬Marked update v → ¬Marked seen v := by simp [update]
    intro v no yes
    by_cases same : v = pc
    · exact same ▸ now
    refine ih ran ?_ (fun v pv w e h => closed v pv w e (old w h)) v (by simp [update,no,same]) yes
    intro w m h
    exact (entering.mp m).elim (fun e => closed pc now w e (old w h))
      (fun r => roots w (List.mem_cons_of_mem _ r) (old w h))

/-- A suffix beginning at a vertex in P contains a region of P around it
    which no edge from the rest of that suffix can enter. -/
private inductive Post (g : Graph) (P : Nat → Prop) : List Nat → Prop
  | nil : Post g P []
  | cons (tail : Post g P xs) (region : P r → ∃ block : List Nat,
      r ∈ block ∧ block ⊆ r :: xs ∧ (∀ v ∈ block, P v) ∧
      ∀ v ∈ xs, ∀ w ∈ block, w ∈ g[v]! → v ∈ block) : Post g P (r :: xs)

private theorem Post.append (a : Post g P xs) (b : Post g P ys)
    (cut : ∀ v ∈ ys, ∀ w ∈ xs, w ∉ g[v]!) : Post g P (xs ++ ys) := by
  induction a with
  | nil => exact b
  | cons _ reg ih =>
    refine .cons (ih (fun v y w x => cut v y w (List.mem_cons_of_mem _ x))) fun pr => ?_
    obtain ⟨part,root,sub,inside,closed⟩ := reg pr
    refine ⟨part,root,fun _ h => List.mem_append_left _ (sub h),inside,?_⟩
    intro v mem w dst edge
    exact (List.mem_append.mp mem).elim (fun x => closed v x w dst edge)
      (fun y => (cut v y w (sub dst) edge).elim)

private theorem post {roots : List Nat} {P : Nat → Prop}
    (closed : ∀ v, P v → ∀ w ∈ g[v]!, P w)
    (run : walk g seen (roots.map Int.ofNat) [] = some (after,out)) : Post g P out := by
  cases ht : roots with
  | nil => rw [ht,List.map_nil,walk] at run; cases Option.some.inj run; exact .nil
  | cons pc rest =>
    rw [ht,List.map_cons] at run
    cases h : seen[pc]? with
    | none => rw [absent h] at run; contradiction
    | some flag =>
      cases flag with
      | true => rw [revisit h] at run; exact post closed run
      | false =>
        let more := seen.set pc true (Array.getElem?_eq_some_iff.mp h).1
        let children := g[pc]!.reverse.map Int.ofNat
        rw [begin h,push,push_eq] at run
        change walk g more (children ++ Int.negSucc pc :: rest.map Int.ofNat) ([] ++ []) = _ at run
        rw [stack] at run
        obtain ⟨⟨mid,under⟩,below,over⟩ := Option.bind_eq_some.mp run
        simp only [List.append_nil,walk] at over
        have top : walk g mid (rest.map Int.ofNat ++ []) ([] ++ (pc :: under)) = some (after,out) := by simpa using over
        rw [stack] at top
        obtain ⟨⟨last,xs⟩,above,done⟩ := Option.bind_eq_some.mp top
        change walk g last [] (xs ++ pc :: under) = some (after,out) at done
        rw [walk] at done
        have out_eq := (Prod.mk.inj (Option.some.inj done)).2.symm
        rw [out_eq]
        have lower := post closed below
        have upper := post closed above
        have first : Post g P (pc :: under) := .cons lower fun yes => by
          refine ⟨pc :: under,List.mem_cons_self,fun _ m => m,?_,fun _ m _ _ _ => List.mem_cons_of_mem _ m⟩
          intro v m
          rcases List.mem_cons.mp m with rfl | sub
          · exact yes
          obtain ⟨no,hit⟩ := (fresh below v).mp sub
          refine spread below ?_ (fun a pa b ab _ => closed a pa b ab) v no hit
          intro w entry _
          exact closed _ yes w (by simpa [children,-Int.ofNat_eq_coe] using entry)
        apply upper.append first
        intro v m w upper edge
        apply ((fresh above w).mp upper).1
        rcases List.mem_cons.mp m with rfl | sub
        · exact (walked below).entered w (by simpa [children,-Int.ofNat_eq_coe] using edge)
        obtain ⟨no,hit⟩ := (fresh below v).mp sub
        exact (walked below).children _ no hit _ edge
termination_by (out.length,roots.length)
decreasing_by
  · exact Prod.Lex.left _ _ (by simp [out_eq]; omega)
  · exact Prod.Lex.left _ _ (by simp [out_eq])
  · exact Prod.Lex.right _ (by simp [ht])

private theorem walked_forest (run : gather g roots seen gs = some result) :
    ∃ after, walk g seen (roots.map Int.ofNat) gs.flatten = some (after,result.flatten) := by
  induction roots generalizing seen gs with
  | nil => cases Option.some.inj run; exact ⟨seen,by rw [List.map_nil,walk]⟩
  | cons pc rest ih =>
    cases flag : seen[pc]? with
    | none => simp [gather,flag] at run
    | some marked =>
      cases marked with
      | true =>
        simp [gather,flag] at run
        rw [List.map_cons,revisit flag]
        exact ih run
      | false =>
        rw [gather,flag] at run
        change ((walk g seen [.ofNat pc] []).bind fun t => gather g rest t.1 (t.2 :: gs)) = some result at run
        obtain ⟨⟨mid,xs⟩,tree,more⟩ := Option.bind_eq_some.mp run
        obtain ⟨after,ran⟩ := ih more
        refine ⟨after,?_⟩
        change walk g seen ([.ofNat pc] ++ rest.map Int.ofNat) ([] ++ gs.flatten) = _
        rw [stack,tree]
        exact ran

private def Uniform (P : Nat → Prop) (gs : Trees) :=
  ∀ xs ∈ gs, ∀ x ∈ xs, ∀ y ∈ xs, P x → P y

private theorem reverse_uniform (order : Post g P roots)
    (closed : ∀ v, P v → ∀ w ∈ g[v]!, P w)
    (inside : Inside g.size roots) (pending : ∀ v < g.size, ¬Marked seen v → v ∈ roots)
    (prior : Uniform P gs) (run : gather (transpose g) roots seen gs = some result) :
    Uniform P result := by
  induction order generalizing seen gs with
  | nil => cases Option.some.inj run; exact prior
  | @cons rest r _ region ih =>
    have left : Inside g.size rest := fun v mem => inside v (List.mem_cons_of_mem _ mem)
    have later {next} (keep : ∀ v, Marked seen v → Marked next v) (root : Marked next r) :
        ∀ v < g.size, ¬Marked next v → v ∈ rest := by
      intro v hv no
      exact (List.mem_cons.mp (pending v hv (mt (keep v) no))).resolve_left (fun e => no (e ▸ root))
    cases flag : seen[r]? with
    | none => simp [gather,flag] at run
    | some marked =>
      cases marked with
      | true =>
        simp [gather,flag] at run
        exact ih left (later (fun _ h => h) flag) prior run
      | false =>
        rw [gather,flag] at run
        change ((walk (transpose g) seen [.ofNat r] []).bind fun t =>
          gather (transpose g) rest t.1 (t.2 :: gs)) = some result at run
        obtain ⟨⟨mid,xs⟩,scan,more⟩ := Option.bind_eq_some.mp run
        have info := walked scan
        refine ih left (later info.kept (info.entered _ List.mem_cons_self)) ?_ more
        intro ys mem
        rcases List.mem_cons.mp mem with rfl | old
        · have go {Q : Nat → Prop} (start : Q r)
              (next : ∀ x, Q x → ∀ y ∈ (transpose g)[x]!, ¬Marked seen y → Q y) :
              ∀ v ∈ ys, Q v := by
            intro v seen_
            obtain ⟨no,yes⟩ := (tree scan v).mp seen_
            exact spread scan (by simpa [-Int.ofNat_eq_coe] using fun _ => start) next v no yes
          by_cases root : P r
          · obtain ⟨block,member,sub,all,back⟩ := region root
            have cut : ∀ v ∈ ys, v ∈ block := go (Q := (· ∈ block)) member fun v vmem w edge new_ => by
              obtain ⟨bound,e⟩ := (reversed (inside v (sub vmem))).mp edge
              exact (List.mem_cons.mp (pending w bound new_)).elim (fun eq => eq ▸ member)
                (fun wmem => back w wmem v vmem e)
            exact fun _ _ y m _ => all y (cut y m)
          have denied : ∀ v ∈ ys, v < g.size ∧ ¬P v :=
            go (Q := fun v => v < g.size ∧ ¬P v) ⟨inside r List.mem_cons_self,root⟩ fun v hv w edge _ => by
              obtain ⟨bound,e⟩ := (reversed hv.1).mp edge
              exact ⟨bound,fun pw => hv.2 (closed w pw v e)⟩
          exact fun x m _ _ yes => ((denied x m).2 yes).elim
        exact prior ys old

private theorem uniform (run : components? g = some groups) (closed : ∀ v, P v → ∀ w ∈ g[v]!, P w) :
    Uniform P groups := by
  unfold components? at run
  obtain ⟨order,forward,back⟩ := Option.bind_eq_some.mp run
  obtain ⟨_,ran⟩ := walked_forest forward
  have spec := partition forward
  exact reverse_uniform (post closed ran) closed spec.inside (fun _ h _ => spec.covered (List.mem_range.mpr h))
    (by simp [Uniform]) back

private theorem Uniform.level (h : Uniform P gs) (inside : x ∈ gs.flatten)
    (same : Forest.level gs x = Forest.level gs y) (start : P x) : P y := by
  induction gs with
  | nil => simp at inside
  | cons xs gs ih =>
    by_cases a : x ∈ xs <;> by_cases b : y ∈ xs <;> simp [Forest.level,a,b] at same
    · exact h _ List.mem_cons_self x a y b start
    · exact ih (fun t m => h t (List.mem_cons_of_mem _ m)) (by simpa [a] using inside) same

/-- A component cannot straddle a forward-closed set. Applied to the
    vertices reachable from a member, this gives mutual reachability. -/
theorem component_closed {P : Nat → Prop} (run : components? g = some groups)
    (closed : ∀ v, P v → ∀ w ∈ g[v]!, P w) (src : x < g.size)
    (same : level groups x = level groups y) (start : P x) : P y :=
  (uniform run closed).level ((components run).has.mpr src) same start

end Vive.ControlFlow.Forest
