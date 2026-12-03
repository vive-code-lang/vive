# Measuring which entries have a proof

Run the census to find the concrete entries for which the [specification reader](../ViveProofs/Specification.lean) returns a certificate. It also runs the compiler's [coverage query](../../../core/Vive/Compiler/Coverage.lean) and keeps every claim, its assumptions, and the first unsupported site. Use [`./dev coverage`](../../../core/design/checked-declarations.md#check-proof-coverage) to inspect a single entry.

## Compare two compilers on the same inputs

Use the [pinned Lean installation](../README.md), Python 3.12, Git, tar and the host C compiler. Run from a checkout that contains the census tools. Pass the checkouts of the compilers to measure. They need their ordinary build dependencies and an API that the probe can import.

```sh
tool=proofs/lean/tools/census.py
python3 "$tool" run /tmp/before.tar.xz --compiler /path/to/before
python3 "$tool" run /tmp/after.tar.xz --compiler /path/to/after --repeat /tmp/before.tar.xz
python3 "$tool" compare /tmp/before.tar.xz /tmp/after.tar.xz > /tmp/change.json
```

The first run exports the input tree from Git at the compiler's `HEAD`. Pass `--source-revision REV` to choose the corpus independently. The second run reads the original Git revision, list of queries and generated package inputs from the first archive. Its checkout must contain that Git revision. Each run builds the [native probe](Census.lean) against the selected compiler and mounts the input tree's standard library. The source revision supplies the package manifest resolver. The compiler supplies the Lean loaders, linker and proof readers. Build output lives in the compiler's ordinary Lake cache.

Pass `--select 'examples/durable-kv/*/vive.toml'` to select a group of inputs. Repeat the flag to include more paths. Use `--kind client` for the original explicit library cohort. Repeat `--kind` to combine contexts. Run the second compiler again with its current corpus to measure newly added programs separately. The comparison pairs entries by context, path, provider and procedure. It lists context changes, added and removed entries, status transitions, and changes to assumptions or evidence within a status.

For a source tree after the application split, add `--application ffmpeg --application defradb` to a fresh run to include the pinned application programs under `ports/`. This invokes the [benchmark input resolver](../../../benchmarks/inputs.py) in the exported Git tree. It fetches that revision's pinned projects into the temporary directory. The archive records their repositories and revisions in `meta.json`. A repeated run restores the same applications using the recorded source revision. Use `--select 'ports/ffmpeg/*'` to measure only one subtree.

## Read the results

```sh
tar -xOf /tmp/before.tar.xz meta.json
tar -xOf /tmp/before.tar.xz summary.json
tar -xOf /tmp/before.tar.xz results.jsonl | jq -c '
  .input as $context | .local[]? | select(.specification.status == "unsupported")
  | {context: $context, entry: .procedure, reason: .specification.error}'
```

The archive contains the exact queries in `cohort.json`. Every row in `results.jsonl` identifies the query and its result. The directory `fixture/` preserves generated sources and package archives. Diagnostics abbreviate the temporary working directory as `$CENSUS`. Use `meta.json` for the corpus, compiler and harness revisions, the producer of the package fixtures, and the Lean version. Use a committed compiler tree when sharing a result.

| Context | Input and reader |
| --- | --- |
| `file` | Every tracked `.vive` file as a standalone input, with imports. The [batch reader](../ViveProofs/Specification/FileReader.lean) shares the loaded graph and catalog, and Lean proves that its result for each root equals `Specification.certify` on the captured files. |
| `package` | Every tracked `vive.toml` with its default selection. `Specification.certifyPackage` reads the images and retained sources from the editor's package loader. |
| `fixture` | The ten [inference manifests](../../../surface/tests/inference/) whose tests generate sources or package archives. The [fixture recipes](census_inputs.py) stage the tracked candidates and pack their dependencies. These query the prepared packages separately. |
| `client` | Distinct client and provider paths named in the Surface tests' JSON metadata. The [discovery rule](census_inputs.py) retains the metadata keys for each pair. The compiler's `--core-library` loader supplies the public claim inventory. |
| `binding` | Additional pairs from the fields `provider`, `core_provider` and `core_library` and from recorded `--core-library` invocations in JSON under `surface`, `docs/spec` and `docs/research`. For a command, the path after the flag identifies the library and one other tracked `.vive` argument identifies the client. Paths prefixed with `$VIVE_ROOT/` resolve in the input tree. Every pair records its metadata path and keys. We run these queries with the selected source and compiler revisions using the `client` loader. |
| `host` | Three files with an explicit `--host-types` layout and destructor symbol. The [shrink fixture](../../../core/bench/buffer-shrink/check.py) supplies its expected 64-byte, 64-aligned Rust layout. Two fault-stack examples use a symbolic eight-byte, eight-aligned `File`. `Specification.certify` and the coverage loader apply the same `HostOwned.bindMetadata` grant. The descriptor is an assumption about layout and drop authority. |
| `vendored` | A tracked source directly imports a missing `std.NAME` module present in the [Surface standard library](../../../surface/std/README.md#choose-a-module-and-provider). The probe copies the local sources into a private project and stages each missing module at `std/NAME.vive`. It tries the documented Core provider for a module with external definitions and uses the standalone loader when the modules supply all definitions. The [document index](../../../surface/tests/algorithms/storage-uvarint/document-index/check.py) additionally requires its named storage-key module. The `copies` field lists each destination and its tracked source. |
| `forwarding` | One generated client per tracked `surface/std` module. The [declaration reader](../ViveProofs/Libraries/Forwarding.lean) provides a call to each parsed public function, with the module installed under its declared import path and the documented Core provider when needed. Numeric parameters use a public unsigned 64-bit domain. The deque `iter` and `range` clients return the iterator's length while its parent is in scope. |

For the forwarding cohort, the harness checkout generates each client's source when the cohort is created. The generator revision, complete source, declared names, numeric domains and scoped observations are retained in `cohort.json` under `generated`. Repeating the archive materializes these exact clients. `summary.json` groups the named public operations under `forwarding.publicCalls` and their claim statuses under `forwarding.publicClaims`. The module certificate includes every eligible local helper as well. To inspect only this cohort, run `python3 proofs/lean/tools/census.py run /tmp/public-calls.tar.xz --kind forwarding`.

The `moduleCertificate` field records whether the [module reader](../ViveProofs/Specification/Modules.lean) certified every eligible local body in the input. Its `roots` are the exact procedure names in the compiler's inventory in declaration order. An empty list means the module compiled and contained no local concrete bodies. On success, the probe obtains each individual certificate from this batch by a proof of membership. The [inventory theorem](../ViveProofs/Specification/Inventory.lean) identifies each witness with the result of the individual reader. On failure, the batch preserves the first error and the probe runs the individual readers to find every unsupported root. The `modules` summary counts successful and unsupported batches, including the number of successful empty batches. The tool queries individual entries on revisions preceding the module API.

For every explicit library, [`Specification.certifyClient`](../ViveProofs/Specification.lean) replays compilation on the [snapshot](../ViveProofs/Supplied.lean) of the client, its imports and the library, then certifies the selected graph. The `supplied` field records the reader, the client's logical-to-physical file mapping and the library's source paths. On compiler revisions predating this reader, `Specification.check` certifies the graph selected by `Surface.select` after admission. The report records which reader produced the result. To list the inputs and their captured paths, use `tar -xOf /tmp/after.tar.xz results.jsonl | jq -c 'select(.supplied) | {input, supplied}'`.

The inputs can overlap. An entry in a standalone file, a package and a provider query contributes to each corresponding row. The input counts distinguish an unavailable load, an admitted graph without a concrete local body, and an admitted graph with local entries. The declaration query includes open generics. The entry denominator follows `Coverage.inventory` and includes private concrete helpers. Local generic declarations, methods and native leaves have separate counts. An unavailable input can be a deliberate rejection fixture or require another context.

A certificate witnesses the [combined contract](../README.md#what-a-certificate-guarantees) for that entry. Its resource conclusions require valid inputs and funding. The selected graph may also rely on a provider contract. The report lists these leaves and the runner's dispatch mode. Each optional compiler claim has its own applicability and status. An `unsupported` claim records where the reader stopped. A counterexample would require an observed execution that violates the stated property. Use `make proof` for the kernel and axiom audit.

The [grammar query](CensusGrammar.lean) checks one sentence per admitted file or library client, using the corpus revision's [Surface grammar](../../../surface/spec/grammar.ebnf). The profile comes from the production header. The logical profile also contains physical Core files. We count local authored and raw Core bodies using the compiler's retained catalog, then record a separate outcome for logical inputs containing only raw Core and inputs without a body. The summary groups logical inputs containing both types of body separately. Recognition means the token stream has a derivation under the `program` rule. Per-entry certification additionally depends on typing, selection and execution evidence.

## Search possible single-file providers

A standalone file can require a provider that its test metadata leaves implicit. To find possible bindings, start with a completed archive that includes the standalone files and documented client contexts. Supply it to a compiler with the `Coverage.ProviderSource` API.

```sh
tool=proofs/lean/tools/census.py
python3 "$tool" run /tmp/supplied.tar.xz --compiler /path/to/compiler --discover /tmp/before.tar.xz
tar -xOf /tmp/supplied.tar.xz fixture/discovery/summary.json
python3 "$tool" run /tmp/supplied-after.tar.xz --compiler /path/to/after --repeat /tmp/supplied.tar.xz
```

Each candidate client had a standalone admission diagnostic in the first archive and no successful context using that file as the entry source. Generated forwarding clients have their own entry text. The search uses the initial Git sources and applications. `--select` selects client paths. Each file from the initial standalone cohort is tried as a potential Core provider. The ordinary Surface loader first captures the client's lexical graph. The provider loader then admits each library and binds each captured client against it. This gives the complete set of successful single-file choices for those client captures and that provider path list. A binding can supply a module's dependencies through its imports. The `trial` context records the exact chosen provider. These are possible configurations, and several can supply one source. Provider contracts and any native leaves are specific to that choice. [Discovery reader](CensusProviders.lean)

The result contains the ordinary per-entry and module proofs for every admitted pair. Under `fixture/discovery/`, `captures.json` gives each capture diagnostic or the module paths it loaded. `admission.jsonl` contains one record per provider. Its `results` is a string on provider failure, or an array in the order of `clients.json`. Each array element is the binding diagnostic or the admitted local procedure names, including an empty inventory. `summary.json` in that directory records both selection revisions and all denominators. The repeat invocation keeps this discovery evidence and runs the same admitted pairs through the later compiler. Run a new discovery to evaluate changes in admission itself.

To compare grammar editions, pass `--grammar-revision REV` with a fixed compiler and `--repeat` archive. The recognizer reads `surface/spec/grammar.ebnf` from that revision. The archive records the grammar and source revisions separately and subsequent repeats use its recorded edition.

## Additional provider contexts

A `family` query supplies a module from a test suite with the provider used by that suite. Every row records the test driver, literal module and provider. A suite may also compose variants of its provider for specific cases. The family query uses the committed provider as written. For explicit metadata containing a copied provider packet, `binding` uses that packet's recorded path.

A supplied client may import local modules with further public procedures. Run `python3 "$tool" run /tmp/imported.tar.xz --imports /tmp/after.tar.xz` to compile each distinct captured import directly with the provider of its importing client. The selector considers tracked paths with a previously unqueried provider pairing. It resolves a vendored copy to the original tracked file and records the importing client and logical label. Selecting the import as the top-level file exercises its own loading and entry selection. The output kind is `dependency`.

A `staged` query recreates a test's recorded logical file layout. The inventory includes each mapping of `source.vive` and its siblings to committed files, plus the resource forwarding drivers with a selected bridge. Each job records the entry label, every copied file, its metadata path and any associated provider. The selector invokes the compiler on that directory and keeps it separate from ordinary single-file results. Use `--kind staged` to replay these queries.

When a reader issues a directional proof, `summary.json` records its direction and verdict under `directions`. For `sourceLexical`, `equivalence` covers execution in both directions and `referenceToSource` establishes an authored derivation for each Reference execution. Comparisons retain a change of direction within the claim evidence.

For files, supplied clients and packages, the optional `sourceTasks` field measures each retained lexical parent with a task scope against the program admitted with its configured grants. A success lists the launched workers, its theorem and its assumptions. `unrestricted` means that the parent ABI suffices for the proof on all initial memories. The other successful profile requires disjoint editable input ranges. A declined proof reports `firstUnsupported`. The summary counts parents, verdicts and unrestricted successes by input kind. `sourceTaskChanges` compares the records by context and parent name. This reader uses the implementation in the compiler revision being measured. [Task reader](CensusTasks.lean)

A combined certificate that reaches any generated structural key worker also has a `specification.structuralKeys` verdict. The reader checks each retained operation and concrete type against the same selected graph. The report lists their generated symbols and any first unsupported request. The positive theorem assumes inputs of the declared Reference shapes and word-sized lengths for owners read by the traversal. The summary counts entries and worker occurrences by the verdict on the whole group. The same worker may occur under multiple selected roots. Scalar comparisons performed directly as built-ins have their own operation semantics. [Key reader](CensusKeys.lean) · [Structural key theorem](../ViveProofs/Libraries/StructuralKeys.lean)

The `specification.residentSelection` and `specification.residentSort` fields cover each retained rank selection and sorting worker, including specializations using a caller-supplied comparator. Each field inventories the worker names and physical signatures in the selected graph. Each successful record identifies the natural and comparator theorems and their respective assumptions about the window, typed residents and comparator behavior. The summary counts roots and worker occurrences by verdict. [Resident reader](CensusResident.lean)

The `specification.sharedSlices` inventory covers retained workers from the public slice, slice-match and slice-search APIs. Each operation is checked against the selected implementation under its stated storage and comparator assumptions. The worker list gives instantiated signatures. [Slice reader](CensusSlices.lean)

For `nativeWordDecisions` and `nativeTagDecisions`, the summary's `decisionSites` adds the site counts from each root’s native plan and groups them by verdict. A shared worker contributes its sites in each plan that includes it. The regular `claims` field counts roots.

The optional `sourceHost` field covers owned concrete public value declarations with a retained lexical body. Generated adapters are excluded. Each proof relates the lexical interpretation on host arguments to the finite outcomes of the public `runHostObserved` entry through its actual specialization and scheduler. `unrestricted` admits any host input, and the nominal profile requires inputs satisfying the source parameter types. The raw row gives the precise theorem and any assumption or failure. An `unavailable` verdict carries the preparation diagnostic and a theorem that every host input produces it. An `unsupported` verdict identifies a gap in the lexical proof. The summary counts candidate entries, verdicts and unrestricted successes, and `sourceHostChanges` compares each result. [Reader](CensusTasks.lean)

Run `python3 "$tool" paths FILES.tar.xz CONTEXTS.tar.xz ...` on archives from the same source tree to count distinct file paths. The standalone queries in the supplied archives define the file population. For each prefix of the archive list, the result counts files with an admitted context, with at least one eligible local root, and with at least one successful combined certificate. A package contributes the paths in the local declaration locations. A prepared fixture contributes its recipe source. Generated forwarding clients have their own source text and are counted in their public-call inventory. The final lists identify unavailable files, admitted files with zero eligible entries, and files with eligible entries but zero certificates.
