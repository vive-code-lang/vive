# AVOption providers

The providers plug into `libavutil/opt.c`. Callers keep FFmpeg's public
option tables, object layouts and function signatures.

| Configure option | Surface work |
| --- | --- |
| `--enable-libvive-dict-options` | Dictionary-valued assignment, retrieval, default comparison, copying, cleanup and applying option dictionaries |
| `--enable-libvive-option-string` | Explicit and implicit keys, quoted values, shorthand names and partial application on error |
| `--enable-libvive-option-serialize` | Child traversal, selection by flags and defaults, escaping, and serialized output ownership |
| `--enable-libvive-opt-lookup` | Iteration, name and unit matching, child-first instance or class lookup, pointer access, flag queries and default lookup by name |
| `--enable-libvive-opt-defaults` | Initialize fields from the option table and compare current values with typed defaults, including parsed fields, arrays and dictionaries |
| `--enable-libvive-opt-ranges` | Default ranges for scalar and compound options, AVClass callbacks, range ownership and cleanup |
| `--enable-libvive-opt-number` | Range and flag validation, numeric reads and writes, signed and unsigned storage, rational conversion, and typed getters |
| `--enable-libvive-opt-access` | Write permission, runtime-state and type admission for setters, string and binary replacement, and decoding hexadecimal option values |
| `--enable-libvive-opt-expression` | Numeric expressions, named constants, rational input, and incremental flag edits |
| `--enable-libvive-opt-values` | Typed image-size, pixel/sample format, and channel-layout getters and setters |
| `--enable-libvive-opt-parse-values` | Public text assignment, scalar/array dispatch, boolean and format parsing, ranges, and media errors |
| `--enable-libvive-opt-arrays` | Typed array access and edits, delimited values, deep copies, and release |
| `--enable-libvive-opt-render` | Text output for option fields, duration, binary, and nullable values |
| `--enable-libvive-opt-listing` | Help output, option traversal, filtering, callback order, and default formatting |

The first three families were recovered from Git revision
`a8a2e0dd3acf11e9aec66296d569c1103a82d1f4` and transcribed into Surface.
The same FFmpeg string and dictionary APIs are available to each provider.
Native adapters expose the C layouts, user-supplied AVClass callbacks,
formatting, and allocator functions.

Run `make fate-opt` in each FFmpeg build. The public clients exercise callbacks
that search real and fake hierarchies, round-trip dictionaries and strings
across option APIs, and compare serialized output. The Linux clients add
allocator fault injection and ownership checks. For a static build, supply
each checked archive needed by libavutil.

```sh
set --
for archive in "$B"/link/libvive_*.a; do
  set -- "$@" --library "$archive"
done
python3 ports/ffmpeg/avutil/options_check.py --stock "$B/stock" --vive "$B/vive" \
  --work "$B/option-check" "$@"
```


The numeric client compares the return status, stored bits, and results of all
three getters for 15 option types under four rounding modes. Its `--effects`
argument also prints the host floating-point exception flags after each call.
The original Xeon rational setter converts both lanes of a register that
carries one scalar. The unused lane alone can change those flags for the
same public input.
