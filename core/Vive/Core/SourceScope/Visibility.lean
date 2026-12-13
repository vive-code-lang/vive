-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SourceScope.Bindings

/-! Source resolution before the compiler publishes generated split helpers.
A defining module's spelling takes precedence. Across origins only public
declarations in this unit or its explicitly attached imports are visible. -/
namespace Vive.Core.ProcedureScope

/-- The public declaration advertised under a name. -/
def Public (ps : List Proc) (name : String) (d : Proc) :=
  d ∈ ps ∧ d.name = name ∧ d.isPrivate = false

private abbrev Pubs := Std.HashMap String Proc
private def Provides (ps : List Proc) (m : Pubs) :=
  ∀ (n : String) (d : Proc), m[n]? = some d ↔ Public ps n d

private theorem Provides.push {m : Pubs} (h : Provides ps m)
    (fresh : p.isPrivate = false → ¬m.contains p.name) :
    Provides (ps ++ [p]) (if !p.isPrivate then m.insert p.name p else m) := by
  intro n d
  have both : Public (ps ++ [p]) n d ↔ Public ps n d ∨ (d = p ∧ p.name = n ∧ p.isPrivate = false) := by
    unfold Public
    constructor
    · rintro ⟨mem,name,pub⟩
      rcases List.mem_append.mp mem with old | new
      · exact .inl ⟨old,name,pub⟩
      · cases List.mem_singleton.mp new
        exact .inr ⟨rfl,name,pub⟩
    · rintro (⟨mem,name,pub⟩ | ⟨rfl,name,pub⟩)
      · exact ⟨List.mem_append_left _ mem,name,pub⟩
      · exact ⟨by simp,name,pub⟩
  rw [both,←h]
  cases private_ : p.isPrivate
  · have missing := Std.HashMap.getElem?_eq_none_of_contains_eq_false (Bool.eq_false_iff.mpr (fresh private_))
    by_cases match_ : p.name = n
    · subst n
      simp [missing,eq_comm]
    · simp [Std.HashMap.getElem?_insert,match_]
  · simp

private abbrev State := MProd (Std.HashMap Key Proc) (MProd (Std.HashMap String String) (MProd Pubs (Std.HashSet String)))

private theorem index_public (done : index ds = .ok (scope,shared)) : Provides ds scope.publics := by
  obtain ⟨state,loop,last⟩ := Result.bind_ok done
  have inv : Provides ([] ++ ds) state.snd.snd.fst := by
    refine scan_prefix (fun rows (s : State) => Provides rows s.snd.snd.fst) ?_ ?_ loop
    · intro prior p s out old step
      dsimp at step
      split at step
      · contradiction
      · rename_i fresh
        simp only [Bool.or_eq_true,not_or,Bool.and_eq_true,Bool.not_eq_true'] at fresh
        have add := old.push (p := p) (fun pub occupied => fresh.2 ⟨pub,occupied⟩)
        split at step <;> split at step <;> cases step <;> refine ⟨_,rfl,?_⟩ <;> simpa [*] using add
    · simp [Provides,Public]
  obtain ⟨_,_,_,_⟩ := state
  cases last
  exact inv

private theorem bind_public (done : bind ds stable = .ok scope) : Provides ds scope.publics := by
  obtain ⟨⟨initial,shared⟩,start,done⟩ := Result.bind_ok done
  have h := index_public start
  dsimp only at done
  split at done
  · cases done; exact h
  · simp only [pure_bind] at done
    obtain ⟨⟨_,_,_,_⟩,_,last⟩ := Result.bind_ok done
    cases last
    exact h

private abbrev AttachedState := MProd (Std.HashSet String) ProcedureScope

private structure Attached (ps : List Proc) (base : ProcedureScope) (extras : List Proc) (s : AttachedState) : Prop where
  locals : s.snd.locals = base.locals
  publics : Provides (ps ++ extras) s.snd.publics
  known : ∀ n d, Public (ps ++ extras) n d → s.fst.contains n

private theorem add_public (linked : bind ds stable = .ok base) (done : base.addImports extras = .ok scope) :
    scope.locals = base.locals ∧ Provides (ds ++ extras) scope.publics := by
  have start := bind_public linked
  have lex := bind_lexical linked
  unfold addImports at done
  split at done
  · rename_i empty
    cases done
    simp [List.isEmpty_iff.mp empty,start]
  · simp only [pure_bind] at done
    obtain ⟨s,loop,last⟩ := Result.bind_ok done
    have all : Attached ds base ([] ++ extras) s := by
      refine scan_prefix (Attached ds base) ?_ ?_ loop
      · intro prior d state out prev step
        split at step
        · contradiction
        · rename_i unused
          cases step
          refine ⟨_,rfl,prev.locals,?_,?_⟩
          · have fresh : ¬state.snd.publics.contains d.name := by
              rw [Std.HashMap.contains_eq_isSome_getElem?]
              cases h : state.snd.publics[d.name]? with
              | none => simp
              | some q => exact (unused (prev.known _ _ ((prev.publics _ _).mp h))).elim
            have next := prev.publics.push (p := d) (fun _ => fresh)
            cases priv : d.isPrivate <;> simpa [priv] using next
          · rintro n q ⟨mem,rfl,pub⟩
            rw [← List.append_assoc] at mem
            rcases List.mem_append.mp mem with old | new
            · simp [Std.HashSet.contains_insert,prev.known q.name q ⟨old,rfl,pub⟩]
            · simp [List.mem_singleton.mp new]
      · refine ⟨rfl,by simpa using start,?_⟩
        rintro n q ⟨mem,rfl,pub⟩
        simp only [List.append_nil] at mem
        have exists_ : q ∈ base.procs := by
          rw [lex.ordered]
          exact List.mem_map.mpr ⟨q,mem,lex.public_eq _ mem pub⟩
        simpa [Std.HashSet.contains_ofList] using (show q.name ∈ base.procs.map Proc.name from
          List.mem_map.mpr ⟨q,exists_,rfl⟩)
    obtain ⟨_,_⟩ := s
    cases last
    exact ⟨all.locals,all.publics⟩

def Local (ps : List Proc) (origin name : String) (d : Proc) :=
  d ∈ ps ∧ key d = (origin,name)

/-- Resolution relative to a source-ordered collection of declarations and
    a separately attached collection of imported declarations. A local
    candidate shadows the public candidate with the same spelling. -/
inductive Visible (ps imports : List Proc) (bindName : Proc → Proc)
    (origin name : String) : Proc → Prop
  | here (mem : Local ps origin name p) : Visible ps imports bindName origin name (bindName p)
  | exported (absent : ¬∃ p, Local ps origin name p) (mem : Public (ps ++ imports) name p) :
      Visible ps imports bindName origin name p

private theorem local_iff {s : ProcedureScope} {origin name : String} (h : Lexical base ps) (eq : s.locals = base.locals) :
    s.locals[(origin,name)]? = some q ↔ ∃ d, Local ps origin name d ∧ base.installed d = q := by
  rw [eq]
  constructor
  · intro found
    obtain ⟨d,mem,keyEq⟩ := List.mem_map.mp (h.domain _ _ found)
    have lookup := h.each d mem
    rw [keyEq,found] at lookup
    exact ⟨d,⟨mem,keyEq⟩,Option.some.inj lookup.symm⟩
  · rintro ⟨d,⟨mem,keyEq⟩,rfl⟩
    rw [←keyEq]
    exact h.each d mem

theorem resolve_iff (linked : bind ps stable = .ok base) (ready : base.addImports imports = .ok s) :
    s.resolve origin name kind = .ok q ↔ Visible ps imports base.installed origin name q := by
  obtain ⟨eq,pubs⟩ := add_public linked ready
  have here (q : Proc) := local_iff (origin := origin) (name := name) (q := q) (bind_lexical linked) eq
  have empty : s.locals[(origin,name)]? = none ↔ ¬∃ d, Local ps origin name d := by
    constructor
    · rintro missing ⟨d,hd⟩
      have h := (here _).mpr ⟨d,hd,rfl⟩
      rw [missing] at h
      contradiction
    · intro missing
      cases h : s.locals[(origin,name)]? with
      | none => rfl
      | some q =>
        obtain ⟨d,mem,_⟩ := (here _).mp h
        exact (missing ⟨d,mem⟩).elim
  constructor
  · intro hit
    simp only [resolve,pure_bind] at hit
    cases h : s.locals[(origin,name)]? <;> simp only [h] at hit
    · split at hit
      · rename_i body public_
        cases hit
        exact .exported (empty.mp h) ((pubs _ _).mp public_)
      · split at hit <;> contradiction
    · cases hit
      obtain ⟨d,mem,rfl⟩ := (here _).mp h
      exact .here mem
  · intro hit
    cases hit with
    | here mem =>
      unfold resolve
      rw [(here _).mpr ⟨_,mem,rfl⟩]
      rfl
    | exported no pub =>
      simp only [resolve,pure_bind,empty.mpr no,(pubs _ _).mpr pub]
      rfl

/-- Every private success came from the caller's defining module. Its
    lexical name can differ from the name assigned to its checked worker. -/
theorem private_origin (linked : bind ps stable = .ok base) (ready : base.addImports imports = .ok s)
    (hit : s.resolve origin name kind = .ok q) (priv : q.isPrivate = true) :
    ∃ d ∈ ps, d.origin = origin ∧ d.name = name ∧ d.isPrivate = true ∧ base.installed d = q := by
  cases (resolve_iff linked ready).mp hit with
  | @here d mem =>
    obtain ⟨present,keys⟩ := mem
    have private_ : d.isPrivate = true := by
      cases flag : d.isPrivate
      · rw [(bind_lexical linked).public_eq d present flag,flag] at priv
        contradiction
      · rfl
    exact ⟨d,present,congrArg Prod.fst keys,congrArg Prod.snd keys,private_,rfl⟩
  | exported _ mem =>
    rw [mem.2.2] at priv
    contradiction


private def assigned (shared : Std.HashSet String) (stable : PrivateLinks) (di : Proc × Nat) :=
  assignName shared stable di.1 di.2

private abbrev RenameState := MProd (Std.HashSet String) (MProd (Array Proc) (MProd (Std.HashMap Key Proc) (Std.HashMap String String)))

private theorem assign_order (done : bind ps stable = .ok scope) :
    ∃ base shared, index ps = .ok (base,shared) ∧ scope.procs = ps.zipIdx.map (assigned shared stable) := by
  obtain ⟨⟨initial,shared⟩,start,done⟩ := Result.bind_ok done
  refine ⟨initial,shared,start,?_⟩
  dsimp only at done
  split at done
  · rename_i plain
    cases done
    simp only [Bool.and_eq_true] at plain
    have no : stable = .file := by cases stable <;> simp_all [PrivateLinks.isFile]
    obtain ⟨⟨_,_,_,_⟩,_,start⟩ := Result.bind_ok start
    cases start
    have eq : assigned shared stable = Prod.fst := by
      funext di
      simp [assigned,assignName,no,PrivateLinks.fixed,Std.HashSet.contains_of_isEmpty plain.1]
    rw [eq,List.zipIdx_map_fst]
  · simp only [pure_bind] at done
    obtain ⟨state,loop,last⟩ := Result.bind_ok done
    have h : state.snd.fst.toList = ([] ++ ps.zipIdx).map (assigned shared stable) := by
      refine scan_prefix (fun prior (s : RenameState) => s.snd.fst.toList = prior.map (assigned shared stable)) ?_ ?_ loop
      · intro prior entry before out ok step
        obtain ⟨d,i⟩ := entry
        dsimp at step
        split at step <;> split at step <;> try contradiction
        all_goals
          cases step
          exact ⟨_,rfl,by simp [Array.push_toList,assigned,ok]⟩
      · rfl
    obtain ⟨_,_,_,_⟩ := state
    cases last
    exact h

/-- The index uses positional suffixes for colliding private names or
    origin suffixes in stable package mode. Its chosen declaration is
    exactly the assigned worker at the declaration's source ordinal. -/
theorem installed_eq (done : bind ps stable = .ok scope) :
    ∃ base shared, index ps = .ok (base,shared) ∧
      ∀ d i, (d,i) ∈ ps.zipIdx → scope.installed d = assignName shared stable d i := by
  obtain ⟨initial,shared,ok,ordered⟩ := assign_order done
  refine ⟨initial,shared,ok,?_⟩
  have all : ps.zipIdx.map (scope.installed ∘ Prod.fst) = ps.zipIdx.map (assigned shared stable) := by
    rw [← List.map_map,List.zipIdx_map_fst,← (bind_lexical done).ordered,ordered]
  exact fun d i mem => List.map_eq_map_iff.mp all (d,i) mem

theorem installed_shape (done : bind ps stable = .ok scope) (mem : d ∈ ps) :
    scope.installed d = { d with name := (scope.installed d).name } := by
  have ord : d ∈ ps.zipIdx.map Prod.fst := by simpa using mem
  obtain ⟨⟨x,i⟩,idx,rfl⟩ := List.mem_map.mp ord
  obtain ⟨_,_,_,assigned_⟩ := installed_eq done
  rw [assigned_ x i idx]
  unfold assignName
  split <;> first | rfl | split <;> rfl

theorem resolve_private (linked : bind ps stable = .ok base) (ready : base.addImports imports = .ok s)
    (hit : s.resolve origin name kind = .ok q) (priv : q.isPrivate = true) :
    q.origin = origin ∧ { q with name } ∈ ps := by
  obtain ⟨d,mem,owner,spelling,_,rfl⟩ := private_origin linked ready hit priv
  rw [installed_shape linked mem,← spelling]
  exact ⟨owner,mem⟩

theorem peer_target_issued {s : ProcedureScope} (hit : s.peerTarget? site name = some q) :
    s.resolve q.origin name = .ok q ∧ q.grants site := by
  unfold peerTarget? at hit
  split at hit
  · rename_i owner _
    cases found : s.locals[(owner,name)]? with
    | none => simp [found] at hit
    | some target =>
      simp [found,Option.filter] at hit
      obtain ⟨⟨orig,permit⟩,rfl⟩ := hit
      exact ⟨by simp [ProcedureScope.resolve,orig,found,pure,Except.pure],permit⟩
  · cases hit

theorem resolveCall_source {s : ProcedureScope} (hit : s.resolveCall site n = .ok q) :
    s.resolve site.file n = .ok q ∨ (s.resolve q.origin n = .ok q ∧ q.grants site) := by
  cases ordinary : s.resolve site.file n with
  | ok target =>
    left
    simpa [resolveCall,ordinary] using hit
  | error reason =>
    cases peer : s.peerTarget? site n <;> simp [resolveCall,ordinary,peer] at hit
    subst q
    exact .inr (peer_target_issued peer)

theorem resolveCall_origin {s : ProcedureScope} (hit : s.resolveCall site n = .ok q) :
    ∃ origin, s.resolve origin n = .ok q := by
  rcases resolveCall_source hit with own | ⟨owner,_⟩ <;> exact ⟨_,by assumption⟩

theorem grants_issued {q : Proc} (permit : q.grants site) :
    q.isPrivate ∧ q.peer? = some site.file ∧ site.issuedIn = some site.file ∧ q.issuedIn = some q.origin := by
  simpa only [Proc.grants,Proc.layoutSite,LayoutSite.grants,Bool.and_eq_true,beq_iff_eq,and_assoc] using permit

theorem resolveAt_private {s : ProcedureScope} (hit : s.resolveAt site (some file) n = .ok q) :
    q.origin = file ∧ q.isPrivate ∧
      (s.resolve file n = .ok q ∨ (q ∈ s.procs ∧ q.name = n ++ "@" ++ file)) := by
  let owns := fun (p : Proc) => p.isPrivate && p.origin == file
  let id := n ++ "@" ++ file
  have chosen : ((s.locals[(file,n)]?).filter owns <|> (s.linked? id).filter owns) = some q := by
    unfold resolveAt at hit
    dsimp only at hit
    split at hit
    · cases Except.ok.inj hit; assumption
    · cases hit
  cases local_ : (s.locals[(file,n)]?).filter owns with
  | none =>
    simp only [local_,Option.none_orElse,Option.filter_eq_some,owns,Bool.and_eq_true,beq_iff_eq] at chosen
    have found := (s.linked.get.property id).symm.trans chosen.1
    have key := List.find?_some found
    exact ⟨chosen.2.2,chosen.2.1,.inr ⟨List.mem_of_find?_eq_some found,beq_iff_eq.mp key⟩⟩
  | some p =>
    have eq : p = q := by simpa [local_] using chosen
    subst p
    simp only [Option.filter_eq_some,Option.mem_def,owns,Bool.and_eq_true,beq_iff_eq] at local_
    exact ⟨local_.2.2,local_.2.1,.inl (by simp [resolve,local_.1,pure,Except.pure])⟩

/-- Resolve a source spelling or identify the exact linked private worker. -/
theorem resolveAt_origin {s : ProcedureScope} (hit : s.resolveAt site issuer n = .ok q) :
    (∃ file, s.resolve file n = .ok q) ∨
    (q ∈ s.procs ∧ issuer = some q.origin ∧ q.isPrivate ∧ q.name = n ++ "@" ++ q.origin) := by
  cases issuer with
  | none => exact .inl (resolveCall_origin hit)
  | some file =>
    obtain ⟨origin,private_,chosen⟩ := resolveAt_private hit
    rcases chosen with own | ⟨member,name⟩
    · exact .inl ⟨file,own⟩
    · exact .inr ⟨member,by rw [origin],private_,by rwa [origin]⟩

/-- A private issuer can change the selected declaration, but every
    successful binding still names a retained procedure. -/
theorem Lexical.resolvesBinding (lex : Lexical scope raw)
    (hit : scope.resolveBinding origin n issuer = .ok q) : q ∈ scope.procs := by
  unfold resolveBinding at hit
  split at hit
  · exact lex.resolves hit
  · rcases (resolveAt_private hit).2.2 with own | linked
    · exact lex.resolves own
    · exact linked.1

/-- Issuing, sibling and archive grants all select a retained declaration. -/
theorem resolveAt_shape (base : bind ps stable = .ok b) (ext : b.addImports hs = .ok scope)
    (hit : scope.resolveAt site issuer n = .ok q) : ∃ d ∈ ps ++ hs, q = {d with name := q.name} := by
  have ordinary {file} (h : scope.resolve file n = .ok q) : ∃ d ∈ ps ++ hs, q = {d with name := q.name} := by
    cases (resolve_iff base ext).mp h with
    | here local_ => exact ⟨_,List.mem_append_left _ local_.1,installed_shape base local_.1⟩
    | exported _ public_ => exact ⟨_,public_.1,rfl⟩
  cases issuer with
  | none =>
    obtain ⟨_,source⟩ := resolveCall_origin hit
    exact ordinary source
  | some file =>
    rcases (resolveAt_private hit).2.2 with own | ⟨mem,_⟩
    · exact ordinary own
    rw [(imports_wellNamed (bind_wellNamed base) ext).1,(bind_lexical base).ordered] at mem
    rcases List.mem_append.mp mem with here | dep
    · obtain ⟨d,src,rfl⟩ := List.mem_map.mp here
      exact ⟨d,List.mem_append_left _ src,installed_shape base src⟩
    · exact ⟨q,List.mem_append_right _ dep,rfl⟩

end Vive.Core.ProcedureScope
