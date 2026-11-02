import Vive.ScopedTraversal

open Vive.ScopedTraversal

private def add (x y : String) := s!"{x} + {y}"

/-- Lower the admitted mutable traversal to a scoped Rust host function. The
    host checks Send, Sync and the lifetime of each callback argument. All
    loan witnesses disappear before execution. -/
private def render : Plan → UInt16 → String
  | ⟨.write, _⟩, serialBelow =>
    let mid := cutWith (fun x => s!"({x} / 2)") (fun x y => s!"{x} * {y}") "chunks" "width"
    let index := indexWith add "base" "offset"
    let rightBase := indexWith add "base" "cut"
    "pub fn for_each_parallel<T: Send>(slots: &mut [T], work: impl Fn(usize, &mut T) + Sync) {\n" ++
    r#"    #[inline]
    fn visit<T>(base: usize, slots: &mut [T], work: &impl Fn(usize, &mut T)) {
        for (offset, slot) in slots.iter_mut().enumerate() {
            work("# ++ index ++ r#", slot);
        }
    }

    fn split<T: Send, F: Fn(usize, &mut T) + Sync>(
        base: usize, slots: &mut [T], width: usize, work: &F,
    ) {
        let chunks = slots.len().div_ceil(width);
        if chunks <= 1 {
            visit(base, slots, work);
            return;
        }
        let cut = "# ++ mid ++ r#";
        let started = std::thread::scope(|scope| {
            let (left, right) = slots.split_at_mut(cut);
            if std::thread::Builder::new()
                .spawn_scoped(scope, || split("# ++ rightBase ++ r#", right, width, work))
                .is_err()
            {
                return false;
            }
            split(base, left, width, work);
            true
        });
        // A refused spawn ran neither child. The whole slice is ours again.
        if !started {
            visit(base, slots, work);
        }
    }

    if !slots.is_empty() && slots.len() >= "# ++ toString serialBelow ++ r#" {
        let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
        if threads > 1 {
            let width = slots.len().div_ceil(threads);
            return split(0, slots, width, &work);
        }
    }
    visit(0, slots, &work);
}
"#

def main : IO Unit := do
  let some plan := check .write | throw (IO.userError "expected a mutable slice")
  IO.print (render plan 4096)
