# Exclusive child reversal and ordered partition

These clients measure an operation on a fully constructed collection. The reversal client creates one or two exclusive children of a vector, reverses the selected ranges and verifies the complete word sequence or every original owner. The partition client splits a map or set at a borrowed key and independently drains and checks both resulting trees. Construction, final readback and destruction stay outside the operation clock.

| Study | Measured treatments | Original comparison cells |
|---|---|---:|
| `stdlib-child-reversal-words-clock` | Word source/issuer `2e54c92ee`, previous `58edececa`, Rust and Clang++ | 30 |
| `stdlib-child-reversal-owners-clock` | Owning source/issuer `8d92c2ec0`, previous source `d6ffd0ed4` on issuer `58edececa`, matched Rust and Clang++ | 30 |
| `stdlib-child-reversal-owner-width-clock` | Earlier equal-width descriptor control, `d6ffd0ed4` on `58edececa`, compared with `96d112b22` on `d55df2982`, Rust and Clang++ | 30 |
| `stdlib-ordered-partition-dedicated` | One-walk `bc0495007`, ranked `d081923bf`, packed `9ce86ef2a` and Rust | 228 |
| `stdlib-ordered-partition-selected` | Joint split/append source `d56a7da3e` on `36fcf7a4b`, ranked `d081923bf`, one-walk `bc0495007` and Rust | 120 |

The two descriptor programs preserve a pointer and variable payload length in each language. Five inputs cover zero length, sixteen items, one child of 4,096 items, both children of 16,384 items and complete 65,536-item reversal. The two partition protocols use 38 and 20 original inputs. The former covers 4,096 and 65,536-entry maps, 16,384-entry sets, sorted and mixed insertion orders, and interior pivot fractions. The latter retains the selected 20 map/set inputs. Each case runs in the original two executable placements. The dedicated and selected tables use different algorithms and comparator roles.

## Run an input

Prepare the original products on x86-64 Linux with Lean 4.19, Clang 18 and Rust 1.88. The source package retains the compiler recipes, original standard library, checked caller and native clients. For example, the following prepares the two real checked word programs and both independent language controls.

```sh
python3 benchmarks/studies/stdlib/ordered_intervals/prepare.py \
  --cache .research-cache/ordered-intervals --family reverse-words \
  --role candidate --role previous
./benchmarks/bench study stdlib-child-reversal-words-clock
```

Each default takes one real input through both placements and all original comparator roles. Add `--input LABEL` to choose an original input, or `--all --original-order` to replay all admitted original blocks. `--batch-divisor 64` shortens child batches while preserving the operation, original input size and pair order. Use `--cpu`, `--sibling` and `--min-cpu-wall` on a reserved Linux core. The original timing, process accounting, accepted and excluded pairs and complete child digests can be regraded without compiling any program.

```sh
./benchmarks/bench study stdlib-ordered-partition-dedicated -- --regrade-only
./benchmarks/bench study stdlib-child-reversal-owners-clock -- \
  --input descriptor-left --out /tmp/reversed-owners.json
```

Prepare `--role before --role after` and choose `--comparison unification` to hold the selected library and checked client fixed across Core issuers. The unified source omits its retired explicit storage import. The partition compiler comparison uses the genuine Clang++ split client from the same original workload, alongside Rust and the pre-unification issuer. The two historical partition tables compared three checked algorithms and Rust. The original and compiler-comparison records preserve their respective role names and schedules.

The normal four-arm suite also has bounded word/owner prefix and sibling reversals and a 128-entry map split at its midpoint. Those cases can run on M5 or Xeon without rebuilding the historical compiler products. [Word reversal cases](../../../cases/stdlib/slices/std_slice_reverse_words/) and [owning reversal cases](../../../cases/stdlib/slices/std_slice_reverse_owners/)

The earlier 228-cell dedicated table and 30-cell equal-width descriptor table are literal matches for the two retained Core TSVs. The three later cohorts contribute another 180 distinct cells. Every series preserves eight admitted paired blocks per cell. [Dedicated split table](../../../../core/bench/btree-order/results/split-off-partitions.tsv) and [descriptor table](../../../../core/bench/typed-slice-loans/lexical/results/child-reverse-descriptor-elapsed.tsv)

## Qualification

On the Xeon Platinum 8573C, the archived and source-built programs reproduced every original input and all 438 paired comparison cells. Two separately balanced compiler comparisons covered 146 input/layout pairs. None had a post/pre slowdown of at least 5% in both seeds. All ten before/after checked executable text sections were identical. The five ordinary study commands also passed. In total these cohorts admitted 14,136 pairs and retained 28,280 child observations, including rejected attempts. The original/reissued executables had equal text extents in all 40 comparisons. The linked checked workers with retained symbols matched byte-for-byte. [Linux qualification](qualification-linux.json)

The selected ordered split took longer than Rust in all 40 input/layout comparisons. The earlier one-walk implementation did so in all 76. The shipping library retains the arena strategy. On an interior split it moves the smaller partition's residents individually or walks and repacks both indexes. Rust's ordered tree can detach nodes. The Clang++ control transfers standard-library node handles one by one, and the comparison with Vive depends on the pivot. A separate source-built check compares the shipping library with the selected implementation using the same issuer, both link placements and the three original controls. [Shipping split observations](../../../results/2026-11-02-history/evidence/stdlib/ordered-intervals/shipping-split.json.gz) · [Ordered collection issue](https://github.com/vive-code-lang/vive/issues/151)

Run the shipping-library diagnostic after preparing the historical cache. It compiles the selected client against the library in the recorded Git revision and checks both output trees on every call.

```sh
python3 benchmarks/studies/stdlib/ordered_intervals/shipping_split.py \
  --cache "$cache" --after-core "$after/core" --cpu "$cpu" --sibling "$sibling" \
  --out "$cache/shipping-split.json"
```

The shipping library transfers or repacks residents around interior pivots. The issue tracks subtree or page transfer with independent readback and allocation-refusal checks. [Interior split investigation #247](https://github.com/vive-code-lang/vive/issues/247)

The [earlier ordered source clocks](EARLY-CLOCKS.md) measure the packed, ranked and one-walk splits and the initial word/owner child reversal under their own original source and placements.
