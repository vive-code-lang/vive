import Vive.Core.Optimize.Loops.Iteration

open Vive.Core.Loops

private def directions (x : Int) : String :=
  s!"{decide (x < 0)}, {x.natAbs}ULL"

/-- Compile the runtime predicates against the mathematical result of each
    query. A declined trip has no count to compare. -/
def main : IO Unit := IO.FS.withTempDir fun tmp => do
  let max := UInt64.size-1
  let seeds : List (Nat × Nat × Int × Int) := [
    (0,0,1,0), (3,11,2,0), (3,12,2,0), (12,3,-3,0), (12,4,-3,0),
    (0,1,-1,-1), (max-2,max,2,1), (max,max,1,0), (max,0,-1,0), (0,max,1,0)]
  let relations : List (Vive.Core.IR.WordRelation × String) :=
    [(.less,"VV_LOOP_LT"), (.atMost,"VV_LOOP_LE"), (.greater,"VV_LOOP_GT"),
     (.atLeast,"VV_LOOP_GE"), (.equal,"VV_LOOP_EQ"), (.different,"VV_LOOP_NE")]
  let mut trips := #[]
  for (first,limit,step,phase) in seeds do
    for (relation,tag) in relations do
      for post in [false,true] do
        let trip : Trip := ⟨0,0,step,phase,.lit limit.toUInt64,relation,1,2,post,.upper⟩
        let count := trip.count? first limit
        trips := trips.push (s!"{first}ULL, {limit}ULL, {directions step}, {directions phase}, " ++
          s!"{tag}, {post}, {count.isSome}, {count.getD 0}ULL")
  let mut spans := #[]
  let indices : List (Nat × Int × Int × Int) :=
    [(0,0,0,1), (0,1,0,4), (1,1,0,4), (7,1,0,-2), (7,-1,11,2), (1,3,-4,1), (max,1,1,-1),
     (max-1,2,0,1), (max,1,0,1), (12,1,-4,-4), (max,1,0,-1)]
  for (base,scale,offset,step) in indices do
    for count in [0,1,3,max] do
      for (width,extent) in [(1,0),(1,1),(2,8),(4,12),(1,max)] do
        let span : Span := ⟨0,0,width,.reg 0,scale,offset,step⟩
        spans := spans.push (s!"{count}ULL, {extent}ULL, {width}, {base}ULL, {directions scale}, " ++
          s!"{directions offset}, {directions step}, {span.fits base count extent}")
  let array := fun (ty : String) (rows : Array String) =>
    "static const struct " ++ ty ++ " " ++ ty ++ "s[] = {\n" ++
    String.intercalate ",\n" (rows.toList.map fun fields => "{" ++ fields ++ "}") ++ "\n};\n"
  IO.FS.writeFile (tmp/"queries.h") (array "trip" trips ++ array "span" spans)
  let cc := (← IO.getEnv "CC").getD "cc"
  let runner := (tmp/"guards").toString
  let _ ← IO.Process.run {cmd := cc, args := #["-std=c11","-Iruntime","-I" ++ tmp.toString,
    "tests/integration/ordered_loops/guards.c","-o",runner]}
  let _ ← IO.Process.run {cmd := runner}
  IO.println s!"{trips.size} trip counts and {spans.size} span guards agreed with Lean."
