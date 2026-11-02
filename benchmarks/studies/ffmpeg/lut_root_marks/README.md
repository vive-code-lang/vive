# Retained packed LUT rows

FFmpeg splits four decoded 128 × 96 frames, applies a channel lookup table to one branch, and horizontally stacks it with the original branch. Keeping the input alive selects the separate-output checked row. The study counts guest instructions in the registered stock or checked packed slice and grades the complete transformed and retained rows against an independent saturating lookup.

```sh
./benchmarks/bench study ffmpeg-lut-retained-root-instructions
./benchmarks/bench study ffmpeg-lut-retained-root-instructions -- --full
./benchmarks/bench study ffmpeg-lut-retained-root-instructions -- --select
./benchmarks/bench study ffmpeg-lut-retained-root-instructions -- --history
```

The normal command runs RGB24 with seven programs. The full command adds RGBA64LE. Each program receives four frames. RGB24 produces 294,912 output bytes and RGBA64LE produces 786,432. The original interposed registered clients recorded 384 separate-output calls and zero in-place calls per format. Four source-built external clients independently reproduced those counts with Callgrind call edges. The ordinary checked programs compile the same exports into the FFmpeg caller.

| Caller-local program | RGB24 instructions | RGBA64LE instructions |
| --- | ---: | ---: |
| Stock FFmpeg 8.1.1 | 522,496 | 670,020 |
| Held product9 and source-built issuer | 760,300 | 1,244,780 |
| Joined W35 | 660,428 | 1,144,932 |
| Before unification | 655,772 | 1,150,372 |
| After unification | 655,772 | 1,150,372 |

The held registration and W35 contribute the four original marked profiles. All four instruction totals and both stock controls reproduced exactly. The original W35 receipt identifies compiler `786e8562`, which joins `b5fc50f1` with the incoming-arity work at `3b21d185`. The source-level selector reported PCs 9 and 12 for each separate-output procedure and zero selections for both in-place procedures. The original product9 source grade records `b5fc50f1` as its issuer, `66395ee7` as its registered port and the same product9 ELF used by both held profiles. Its separate comparison matched all 30 external and 34 caller-local artifacts. All eleven staged port, build and notice files matched that original port byte for byte. The source-built held actor reproduced both marked counts.

Public source `04479ca4` and the two scoped Git patches restore the historical compilers. Source qualification matched all 299 and 303 staged compiler, runtime and embedded inputs respectively against the original Git trees. Each generic SDK carries five other hash-library or coverage files from the public carrier. The compact checked LUT source uses the same historical dispatch and H.264 input as the [registered LUT slice study](../board_marked/README.md). The frozen pair is `b5df8260` and `c6014b6e`.

On a prepared Xeon Platinum 8573C, the ordinary seven-profile command took 5.05 s and the fourteen-profile full command took 10.38 s. Use `--check-only --full` to grade all fourteen output wires without collecting instructions. `--stage-only` restores the required public source, `--select` executes the historical source selector, and `--comparison historical|shipping` chooses the compiler roles. A prepared FFmpeg 8.1.1 static Git SDK can be supplied with `--stock-sdk DIR`.

The two registered C controls in the preceding LUT study also run through this retained-frame graph with `--comparison shipping --controls DIR --full`. On RGB24, assembling a packed pixel cost 842,832 instructions and loading its components individually cost 597,456. RGBA64LE took 1,088,164 and 745,636 respectively. Every complete output matched. The component controls still cost 14.3% and 11.3% more than the stock slices. [Packed lookup lowering issue #280](https://github.com/vive-code-lang/vive/issues/280)

[The qualification record](qualification.json.gz) preserves the observed programs, arguments, PIDs, source selections, complete output extents and original-to-fresh instruction joins. [The original four marks](original.json) can be read with the portable history command.
