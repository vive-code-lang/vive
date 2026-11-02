# Prepared resident split modes

`stdlib-slice-split-resident-modes` collects one marked `state_query` on each selected prepared slice. The cursor and Rust actors use the original `663374d94` source. The direct actor uses `68c1de0c5`. Each returned word folds the lengths of the yielded pieces and the number of predicate calls, including the final unprobed remainder for bounded iterators. Construction and destruction occur outside the mark.

| Mode | Operation |
|---:|---|
| 0 | Return no pieces |
| 1 | Return the whole input as one remainder |
| 3 | Split forward with the resident or periodic predicate |
| 4 | Split in reverse with the same predicate |
| 5 | Alternate ends starting from the reverse iterator |
| 6 | Return at most four forward pieces |
| 7 | Return at most four reverse pieces |

The original 168 marks cross these seven modes, 4,096 and 65,536 elements, word and owning-element slices, three actors and both link orders. The six-call default selects alternating words and bounded forward owners. The mode-2 equality clocks and counters have their own selector. [Equality clocks](README.md)

```sh
./benchmarks/bench study stdlib-slice-split-resident-modes
./benchmarks/bench study stdlib-slice-split-resident-modes --full --artifacts /tmp/vive-split-modes
./benchmarks/bench study stdlib-slice-split-resident-modes --mode 5 --kind owner --size 65536
./benchmarks/bench study stdlib-slice-split-resident-modes --events regrade
```

The source receiver shares the existing cursor, direct and Rust product builder. It grades every returned digest with the original independent split model and records Valgrind's marked instruction count for the selected executable and placement. `--events regrade` joins all original process counts to the independently retained three-role table. [Original marks and table](mode-observations.json.gz)

On the Xeon 8573C, all 168 source-built calls and all 168 calls from the retained executables matched the original marked instruction counts and returned values. The six-call default took 1.67 seconds. Each of the twelve source-built workers placed the same `state_query` bytes at the original address. The complete executable files differed outside those regions. [Linux observations](mode-qualification-linux.json.gz)

The frozen predicate clock separately ran all 64 timed geometries with both compiler editions and two seeds. The registered native word and owner cases compare the checked operations with Clang++ and Rust. The long single-separator equality query has its own measured investigation. [Frozen predicate clocks](../slice_predicate/qualification-linux.json) · [Native and original scope](../../../coverage/stdlib-split-resident-modes.json) · [Vive issue #93](https://github.com/vive-code-lang/vive/issues/93)
