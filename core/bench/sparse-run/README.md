# Moving occupied runs inside sparse storage

`slots.move_within` moves a contiguous occupied range inside one exclusive backing. Overlap reads the original sequence. The source and destination must fit, every source must be occupied, and newly covered cells must be vacant. Refusal preserves all cells. The compiled operation checks occupancy using flags or intervals, moves the payload once and updates the exposed ends. It allocates nothing. Deques use it [after growth](../deque-exact/README.md) and [during long indexed edits](../deque-index-shifts/README.md).

The [typed client](trace.vive) records the outcome, number of live cells and resulting table. Each resident carries a tag and an independently allocated payload. If setup or observation fails, the client walks the remaining physical slots and settles each mandatory resident before releasing the backing.

The Rust comparator stores two-word payloads in individual boxes and retains their addresses. The native observer tracks the original allocation behind each tag. In the original study of 24,255 cases, 2,210 moves succeeded, 22,045 refused, and 48 succeeded with genuine overlap. The observer saw 55,148 original payload releases across the runs, including allocation denials in 70 setup histories. Release and fatal-sanitizer builds agreed with Rust. The study also ran 50 cases through the Reference interpreter. [Driver](check.py) · [Rust comparator](stock.rs)

The Reference proof shows that refusal leaves the entire frame unchanged. Success replaces exactly the selected sparse backing with a permutation, and both exits preserve the allocator. The deque admission lemmas identify why each move after a successful ring reservation has a fully occupied source and vacant newly covered destinations. The separate mandatory-element comparator exercised 2,426 Rust histories, 41,296 native allocation and settlement histories, and 219 Reference cases. [Frame and permutation](Semantics.lean) · [Ring admission](../deque-exact/RunAdmission.lean)

## Check overlap and refusal

From `core/`, with the [Core tools](../README.md) built, GCC with ASan/UBSan and the Rust 1.88.0 toolchain installed through rustup, run

```sh
work=$(mktemp -d)
CC=gcc RUSTC="$(rustup which --toolchain 1.88.0 rustc)" \
  python3 bench/sparse-run/check.py "$PWD" "$work/moves"
```

The first argument selects the issuing compiler and runtime. The second is a new output directory. On success, inspect `$work/moves/qualification.json` for the number of accepted overlaps, refused moves and tracked releases. The [runner](check.py) checks both native builds against the Rust result and replays every move and refused setup through the [compiled Reference reader](../collections/README.md#check-the-operation). For the operation that uses this move during growth, see [exact deque reservation](../deque-exact/README.md).

## Exact reservation cost

Each cell below adds one slot to a wrapped deque of 65,536 elements on an Intel Xeon Platinum 8573C. The range spans two native code layouts. Each comparison row uses its own paired runs, so the Vive median differs slightly between rows. The timed region includes reservation and ring relocation and excludes setup and destruction. Native C used Clang 18.1.3. Rust used 1.88.0.

| Elements | Comparison | Checked bulk move | Comparison median |
| --- | --- | ---: | ---: |
| Word | Previous exact reserve | 7.059–7.078 µs | 51.638–51.703 µs |
| Word | Rust VecDeque | 7.039–7.041 µs | 5.287–5.302 µs |
| Two-word owner | Previous exact reserve | 78.788–79.346 µs | 113.810–114.731 µs |
| Two-word owner | Rust VecDeque | 79.112–79.116 µs | 72.569–73.365 µs |

The complete grid includes seven operations, three comparators, two layouts and two element types. It contains 84 cells and 672 accepted pairs, with zero parked-sibling ticks across 1,778 native subjects. The elapsed run used deque source `c058616fea3232b2b5b138d125a70083b4aafb72`, compiler `8c1d0610528242310cd3cc1c2604606319054685`, and previous exact reserve `bd4061dc574d492f3923b9fd36eb8d837de210ed` with the same compiler. In the inclusive Callgrind worker for the word case, the checked, previous and Rust counts were 34,430, 792,778 and 24,775 instructions. For owners they were 59,014, 792,780 and 49,358. [Elapsed pairs](results/elapsed.tsv) · [Instruction counts](results/instructions.tsv)
