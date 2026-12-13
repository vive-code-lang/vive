# Sorting fixed-width records in caller-owned storage

`std/record_span.vive` opens an exclusive position on a caller's mutable byte descriptor. The caller gives a byte offset, record count and nonzero width. Opening first divides the remaining length by the width, so validating a large count never requires an overflowing multiplication. A checked field read or swap validates both coordinates before writing. A swap moves all record bytes, including padding. The span does not allocate.

The sorter asks the caller to compare two byte windows inside that same descriptor. An answer of 0, 1 or 2 means less, equal or greater. An invalid answer returns the pending comparison with its windows intact. Cancelling returns the span with all original rows and exterior bytes preserved. Earlier exchanges may already have changed the order. The general sort is unstable. Short tables use adjacent insertion. A nondecreasing input finishes after a scan, a strictly descending input reverses once, and disordered larger tables use heapsort.

Vive's checker ties a mutable position to its exact descriptor. Mutating the underlying bytes directly, passing them around the position, transferring the position to a different view or declaring two live mutable positions on one formal descriptor are errors. Distinct descriptor roots can carry independent positions. The FFmpeg adapter explicitly trusts one private nonescaping foreign leaf. The type checker cannot establish what arbitrary foreign code does with a pointer.

## Read a row

`record_span_row` and `record_span_u32le` borrow the descriptor and
position for reading. A returned row remains tied to `data` after the
position closes. Use `record_span_swap(data, edit span, i j)?` to swap two rows.
It validates both indices before writing.

<!-- vive:check -->
```vive
import std.record_span (record_span_mut, record_span_row)

pub fn row(data:mutbytes, count width i:word) -> view:bytes@data
  using span := record_span_mut(data, 0, count width)?
  return record_span_row(data span, i)?
```

## Reproduce the byte comparisons

Start in `core/` with the [Core tools](../README.md) built and GCC with ASan/UBSan installed. The first script checks descriptor exclusivity at calls, including rejected programs. The second compares the complete byte images, including padding and the untouched bytes on both sides of the selected span.

```sh
work=$(mktemp -d)
python3 bench/mutable-records/check_safety.py "$PWD" "$work/safety"
CC=gcc lake env python3 bench/mutable-records/check.py "$PWD" "$work/rows"
```

Each runner creates its output directory. A successful run reports checker/export rejections and counts sorts, swaps and refusals. The row fixture writes native and reference traces under `$work/rows`. It runs independently of the two FFmpeg builds used for the application result below. [Descriptor checks](check_safety.py) · [Image comparisons](check.py)

## Qualification

The integrated compiler at `f35ec1b5` built the normal endpoints and audited 7,676 public theorem declarations. `Bounds.lean` proves field extent, disjoint record coordinates and the byte source on both sides and outside an exchange. The declaration checker proves exclusivity at procedure boundaries. Ten invalid source programs failed at both checking and native export.

The native suite compared full byte images across widths 1, 4, 8, 9 and 16, including high keys, nonzero offsets, padding and near-word-limit extents. It observed 637 completed sorts, 747 comparator refusals, 380 invalid answers and ten invalid sort openings. The swap and field cases produced 98 successes and 919 refusals. The reference machine agreed on 49 images. The follow-up at `6996217b` injected an invalid answer before each real comparison across 1,774 sort histories, then requested the exact same pair again. Optimized and fatal ASan/UBSan executions produced the same bytes and allocation attempts aborted.

`nintendo.py` relinks the generated Vive sorter into two real FFmpeg builds. Four RSTM inputs crossed the comparison boundary through both file and pipe on each build. All 16 comparisons of complete packet and PCM output matched stock. The eight CSTM/FSTM observations matched stock and bypassed the sort. For the natural RSTM file, the packet stream contained 49,376 bytes and the PCM stream contained 172,032 bytes. The adapter passed original record addresses to the stock comparator.

## Native timings

Each TSV row compares the same operation on the same Intel Xeon Platinum 8573C core. Both code layouts use eight balanced pairs. The harness restores the full original byte image before the timed call and reads all output bytes afterward. Vive, libc qsort and Rust 1.88 unstable slice sorting call the same compiled FFmpeg `sort_offsets` object. Only the four six-row cases came from FFmpeg. Larger tables are synthetic.

| Input | Vive run scan | Earlier Vive | libc qsort | Rust |
| --- | ---: | ---: | ---: | ---: |
| Natural six | 45 ns | 46 ns | 56 ns | 25 ns |
| Reversed six | 57 ns | 105 ns | 75 ns | 37 ns |
| Tied six | 100 ns | 86 ns | 68 ns | 33 ns |
| High key six | 101 ns | 85 ns | 72 ns | 33 ns |
| Reversed 256 | 1.59 µs | 16.33 µs | 3.82 µs | 0.42 µs |
| Sorted 256 | 1.11 µs | 18.10 µs | 3.79 µs | 0.31 µs |
| Scrambled 256 | 20.09 µs | 17.82 µs | 5.83 µs | 3.22 µs |
| Almost sorted 256 | 20.10 µs | 18.05 µs | 4.25 µs | 2.81 µs |

The table uses the first layout. Candidate times come from its libc comparison and each control comes from its own pair. The original 24-cell campaign used `7f7324fb`. The expanded 54-cell campaign used library and fixture `c4f8ba4d`, the earlier library at `a7fe992c`, and the same compiler `36171dbe`. It admitted all 432 pairs, with minimum child CPU/wall 0.9982 and zero parked sibling ticks. The complete paired quartiles and both layouts are in [the baseline measurements](results/baseline-elapsed.tsv) and [the run-scan measurements](results/run-aware-elapsed.tsv).
