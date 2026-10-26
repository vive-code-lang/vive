# Static library forms for private one-word resources

Two opt-in library forms remove 377 tokens across the checked Matroska remux and raw-video transcode applications under both tested tokenizers. They expand into the same ordinary checked operations as the existing wrappers. The production compiler has no form syntax. The research expander, form bodies and replayer live here.

| Boundary source | Baseline o200k / cl100k | With acquire and consume | Complete driver + boundary |
| --- | ---: | ---: | ---: |
| Remux with stream clocks, 74636da | 2,639 / 2,635 | 2,474 / 2,470 | 4,014 / 3,998 → 3,849 / 3,833 |
| Transcode, ec916ed | 1,619 / 1,615 | 1,407 / 1,403 | 2,853 / 2,846 → 2,641 / 2,634 |
| Earlier remux, d08ce8e | 1,506 / 1,504 | 1,341 / 1,339 | 2,717 / 2,704 → 2,552 / 2,539 |

The latest two boundary files shrink by 8.9% under o200k. Including both application drivers gives a 5.5% reduction. These numbers count authored application source including comments. The two reusable form definitions cost 123 tokens once under either tokenizer. The experimental Python expansion engine costs 680 / 666 tokens and is separate tooling.

## What the library expresses

```text
acquire remux_open input?:RemuxInput via raw_input
consume remux_close_input input:RemuxInput via raw_close_input
```

`acquire` calls a statically named private leaf with one vacant word. If the call succeeds, the form packs the live word into the resource. Both remain vacant on refusal. `consume` unpacks a resource and calls a leaf that consumes its sole live word on either exit. The eligible interfaces contain three acquire and four consume wrappers in remux, and four acquire and five consume wrappers in transcode. Their exported names, nominal resource types, generated C and native symbol sets are preserved.

The engine takes a resource field layout, a private nounwind leaf signature and a normal procedure body from each definition. It compares parameter and return occupancy by position, so the foreign formal can have any name. It requires both the nominal resource and the fixed private foreign declaration in the using module, chooses a fresh local, emits ordinary source, and then uses the existing parser, checker and host grant. An independent definition in `retaining-control.txt` packs the resource back on refusal. The same engine accepts a caller retry there and the checker rejects retry after successful consumption. This third form is a test of extensibility. The application counts use only the first two. [Form definitions](forms.txt) · [Expander](forms.py) · [Checks](template-controls.json)

The remux header changes a config into a writer on success and returns the config on refusal. Mapping retains the packet and writer on refusal. Writing releases the mapped state into distinct input, writer and empty packet owners even on refusal. Finalizing changes the writer state on either exit. These routines keep their explicit transitions. Each remaining live native handle reaches its matching typed owner on the paths on which the trusted leaf says it survives.

A library must check both foreign exit sets explicitly. After a wrapper unpacks its resource, the handle is a plain word and ordinary Core permits an unused live word local on return. An intentionally incorrect source wrapper using `call try_release h ?` therefore checks even if the foreign returns `h` on refusal. `consume` rejects this signature. The correct retaining wrapper repacks the owner before returning. [Executable controls](library-controls.json)

## What ordinary Core can share today

Generic moves work for an opaque resource. A module can define a nominal `Handle<Tag>`, pack it locally and use fixed private host leaves. A library with only an abstract `R` cannot pack or unpack `R`. A type parameter does not bind a procedure name, and the only implemented parameter bound here is `:key`. A matching structural key operation specializes successfully for a record of words. A resource fails the same bound. A public `adopt<Tag>(bits)` admits user-fabricated handles, as the checked client demonstrates.

The current frontend allows shared read loans to explicitly marked nominal fields. A foreign module can read an exported serial number while the private handle on the very same resource stays inaccessible. It cannot pack the resource. Granting the original module host authority does not authorize a redeclared C symbol in an unrelated module. [All 28 source, template and authorization probes](library-controls.json)

Use the two source forms for an initial external, opt-in library experiment. If the syntax moves into Core, resolve the type and leaf in the using module, check exact field and foreign entry/exit signatures, expand a hygienic ordinary body there and pass it through existing checks. This adds an authoring facility with no new ownership operation, function pointer, foreign authority or allocator. The example expander handles the selected source shapes. A production frontend would use resolved declarations and source locations from the parser.

Private word projection remains a separate control. Twelve retained handle reads across the two applications save another 152 authored tokens. The checked loans change generated C and instrumented objects, although all optimized objects still match. Existing loan operations and the new selective field-read feature cover the semantics. The two acquire/consume forms alone have identical C, regular objects and sanitizer objects throughout. [Full variant matrix](results.json)

## Qualification

The merged compiler is 7e197016083eb22b794435c5b4e8b0676f7a4a2e. Both remux applications were checked and linked against the same FFmpeg n8.1.1 libraries used by stock. Each baseline and candidate passed 11 timeline and decoded-output copy cases; the newer stream-clock program also passed seven real refusal cases and 27 diagnostic outcomes. The earlier one passed six and 24 respectively. Hook and sanitizer receipts for baseline and candidate are identical, including acquisition, destruction and refusal counters. Ten invalid remux clients and four invalid transcode clients were rejected for every generated alternative. The original ABI authorization checks ran for each.

The selected transcode was tested through the published executable oracle on ordinary and ASan/UBSan clients. It checks 15 byte comparisons, 15 real refusals and 21 injected refusals. The host implementations and FFmpeg libraries are the pinned application controls. Time and throughput were outside this source-size study. The raw receipts retain packet timelines and fault counters. [Current remux](qa/remux-clock.json) · [Earlier remux](qa/remux-initial.json) · [Transcode](qa/transcode.json)

## Replay

Use a checkout containing the pinned Git objects, the compiled `vive` and `nativeC` executables for 7e19701, Lean 4.19, Clang and Python with tiktoken. A linked FFmpeg 8.1.1 stock build must include FFmpeg, ffprobe and static libraries. The transcode replay also uses the existing hybrid build. The first command prepares both pinned source snapshots in a new work directory, checks all six variants and runs both real remux campaigns. The second checks the selected published transcode with the existing black-box oracle.

```sh
python3 replay.py --repo "$VIVE_ROOT" --work "$RUN/remux" \
  --native-c "$COMPILER/core/.lake/build/bin/nativeC" --lean "$LEAN" \
  --stock "$STOCK"
python3 transcode_replay.py --repo "$VIVE_ROOT" --work "$RUN/transcode" \
  --native-c "$COMPILER/core/.lake/build/bin/nativeC" --lean "$LEAN" \
  --stock-build "$STOCK" --hybrid-build "$HYBRID"
```

The patches contain research source requiring expansion. Each replay writes C and objects only in its work directory. The same C input pathname is used within each comparison because sanitizer objects record source locations. Absolute object sizes may differ between replay directories. [Latest remux example](remux-bindings.patch) · [Selected transcode example](transcode-bindings.patch)
