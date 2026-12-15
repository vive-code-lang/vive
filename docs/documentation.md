# Maintain the Vive manual

When a change affects how someone writes, checks, builds or calls a program, update the page they would have used **in the same commit as the behavior**. Start at the [documentation map](README.md) and follow the reader’s route. Try the old instructions on the changed checkout. The first step that gives a different result tells you where to start editing.

## Find the page that owns the change

| If you change… | Update… |
| --- | --- |
| How to install the tools or run a first program | The [toolchain setup](../core/README.md#try-it) or [first program](first-program.md). Check the short path from the [repository README](../README.md) too. |
| A command, flag, diagnostic or output format | The guide for the driver that accepts it. Start with [Surface commands](../surface/BUILDING.md#choose-the-entry-point), [project builds](../core/design/packages.md), [native tools](../core/tools/native.md) or the [Python wheel](../python/README.md). Check the driver’s help and its examples together. |
| Accepted syntax, a type rule, an observable outcome or an ABI | The [paired references](spec/README.md#choose-the-change-path) and the affected caller’s guide. Follow the specification workflow for rule IDs, compatibility, independent expectations and generated editions. |
| A library operation, provider or port | Its module guide, reached through the [standard library](../core/std/README.md) or [port index](ports.md). Show the call and explain its outcomes. |
| A compiler pass, proof or developer command | Its design or tool guide. Update the [repository and test map](repository-architecture.md) if the owner or check moved. For a guarantee, link the theorem and name the model and assumptions. |
| A proposed feature or a measurement | Put the next decision in the owning layer’s plan. Put the method, revision, inputs, environment and observations with the [study](research/README.md) or [benchmark](../benchmarks/README.md). Follow the [artifact guide](artifacts/README.md) for retained material. |

For example, a new package build option belongs beside the command in the package guide. Show what file the option produces and how to use it. If it changes the interface of that file, update the consumer’s guide and the relevant contract. A new optimizer implementation with the same public behavior belongs in the optimizer guide when it changes how contributors investigate the pass.

## Write a page someone can use

- **Start with the reader’s task.** In a tutorial, take one program from source to an observable result and explain a choice the reader can change. In a procedure, give the working directory, prerequisites, commands and expected result in execution order. Identify commands that open a server, write files or need a separate toolchain. Show how to stop a long-running example.
- **Use the names readers see.** Use the same terms as the source, API and diagnostics. Define an unfamiliar term through the example that needs it. Name the component that does the work. A heading such as “Build a shared library” helps someone find the command again.
- **Make the contract concrete.** In a reference, state what inputs are accepted, what the operation does and what the caller receives. For a borrowed or owned value, name who can use it after success and after refusal. For a compiler explanation, trace a small input through the relevant stages and link the implementation or independent test.
- **Name the scope where it matters.** Specify the driver, source form and target. For instance, `./vive check FILE` checks a lowered program through Core. `./vive surface check FILE` reports the source profile and whether it included Core admission. Use present tense for behavior a reader can exercise. Identify proposed work, finite test results and modeled guarantees precisely. A timing needs a workload, a baseline, units and a link to the run.
- **Give each fact one home.** Keep a full procedure beside the tool or module it describes. Link it from the nearest guide, using a relative path and a label that names the task. Add a route from the documentation map when introducing a new subject. Prefer a link to a checked-in source example for longer programs. Keep commonly linked headings and stable rule IDs addressable when reorganizing a page.
- **Replace superseded advice.** Rewrite the affected paragraph so it describes the current checkout. Keep a plan focused on open decisions and a checkpoint focused on what the next contributor should do. Link a dated record or an exact Git revision for the history. Preserve original inputs, outputs, failures and attribution in the record. Cite a restored file by its published release or pinned Git URL from the [artifact catalog](artifacts/catalog.json) so the link works in a clean checkout. Edit the source of generated pages and regenerate through the owning tool.

## Maintain the standalone authoring guide

[Writing Vive](agent-guide.md) is the text to load into an agent. The whole
file, including source, headings and markup, has a **25,000-token budget**
under `o200k_base`. No attachment, tool call or link should be necessary to
understand an example. The paired references own the language rules. The
guide teaches how to use them together.

The author of a change to syntax, permissions, a library call, a driver or
an ABI should try the affected pattern on the new checkout. Fix a stale
pattern in the same commit. For a new feature, identify a task it simplifies
or a mistake it prevents before giving it space. Keep the full catalogue in
the owning reference. Ask the relevant compiler, library or host maintainer
to resolve discrepancies between the guide, the specification and a real call.

| Changed behavior | Where to test transfer |
| --- | --- |
| Parameters, tuple order, errors or cleanup | [Procedure exits](agent-guide.md#2-design-a-procedure-from-its-exits) and the caller that observes the refused state |
| Numeric types, bytes or indexing | [Arithmetic](agent-guide.md#3-choose-arithmetic-before-writing-expressions), [wire formats](agent-guide.md#6-parse-and-write-bytes) and the corresponding [domain or variant](agent-guide.md#13-choose-a-numeric-domain-or-a-variant) |
| A type, collection or generic method | [Borrowed results](agent-guide.md#5-represent-data-and-lend-it-to-a-caller), [collection calls](agent-guide.md#9-use-the-standard-collections) and a concrete specialization |
| Dispatch, code generation or a primitive | [Interfaces](agent-guide.md#10-share-a-contract-without-hiding-effects), [declaration families](agent-guide.md#11-generate-repeated-code-from-one-source) and [physical procedures](agent-guide.md#15-read-or-write-a-physical-core-procedure) |
| Commands, providers or exports | [First project](agent-guide.md#1-choose-a-source-form-and-run-it), [native command](agent-guide.md#12-write-a-native-command-and-join-work), [package caller](agent-guide.md#16-package-and-export-a-stable-boundary) and the [repair procedure](agent-guide.md#17-repair-the-first-failing-boundary) |

### Rework the explanation

1. **Start with a failure.** Save the smallest caller, input and expected
   outcome that distinguish the right rule from a plausible mistake. Include
   state after refusal when an operation edits or takes an input.
2. **Find the decision the writer missed.** A wrong driver, narrow
   intermediate, early output assignment and lost owner require different
   remedies. Put the distinction where the writer chooses the representation
   or operation. Teach the general rule with a different example.
3. **Reallocate space.** Compare a rule alone, a worked example and a
   counterexample. Merge repetitive examples into one that shows the interaction.
   Preserve whole files, imports, exit policies and the exceptional case.
   When several authors are editing, agree on the space needed for pending
   examples and condense overlapping material first. Retest what it taught.
   Avoid padding to hit a number or copying a growing list of release notes.
4. **Exercise the text and a new caller.** A working example tests the
   published source. A fresh task tests whether a reader can use the lesson.
   Keep both kinds of evidence. Change expectations only when the intended
   behavior changes.

For example, if writers use `map_insert_if_absent` to replace an existing value, a
second list of method names won't fix the mistake. Put both operations beside
the decision about duplicate keys. Exercise a second write to the same key,
then refuse an update and inspect the resident. In a separate task, ask the
writer to maintain an aggregate per key without naming the method to use.

### Test the published files

Put each complete example's relative filename in backticks on its own line,
then a blank line and its fenced source. Files in one directory can form a
package. The [example runner](../scripts/check_agent_guide.py) extracts the
actual blocks into temporary storage. Add an input and independently derived
answer for new behavior. Use a small caller when the entry returns a loan or
an owner. For a packaged library, pack the provider and move its source
out of reach before building the consumer. The [cache example](agent-guide.md#share-a-group-and-an-opaque-type)
uses an archived group’s default and edits one of two independently owned
records. Check both indices and the first invalid one.

`make docs-examples` runs the [inspection commands](agent-guide.md#ask-the-compiler-a-small-question)
and the [programs](agent-guide.md#maintain-this-file). To run both from the
page, use `python3 scripts/check_doc_examples.py docs/agent-guide.md`. To
exercise only the programs during an edit, run the following command.

```sh
python3 scripts/check_agent_guide.py
```

```text
Vive agent guide examples passed.
```

To test a [wheel](../python/README.md) in an isolated Python environment, run
`python -I scripts/check_agent_guide.py --installed` with that environment's
interpreter. This checks the guide calls through the wheel's Reference and
package commands and compiles both the C and C++20 callers with its runtime.

To inspect the files, pass `--extract` and a new directory. Pass `--native`
to compare native C with Reference and run the C++20 caller. The latter
checks a successful empty range and a refused read just beyond the end. For changes to
generated headers, try both `CC=gcc CXX=g++` and `CC=clang CXX=clang++`.
Install the optional [pinned tokenizer](../surface/authoring/requirements.txt)
in the documentation environment for guide edits. The first count may download
encoding data. Ordinary `make docs-check` works without it.

```sh
.venv/bin/python -m pip install -r surface/authoring/requirements.txt
scratch=$(mktemp -d)
git show HEAD:docs/agent-guide.md > "$scratch/previous.md"
.venv/bin/python scripts/check_agent_guide.py --compare-tokens "$scratch/previous.md"
```

After committing, compare with the last published revision. The table pairs
identical headings and lists both names for a renamed section. The whole-file
row counts the exact Markdown without the task prompt. Other tokenizers can
differ.

**Before publishing guide changes, run `make docs-check docs-budget` on
the integrated revision.** Several individually small additions can overflow
the shared budget. `make docs-budget` reports section sizes and exits
unsuccessfully above 25,000 tokens. If the combined text is too long, use
the comparison to choose what to condense, then rerun the affected examples
and report the final token count.

### Test transfer to new code

For substantial edits, compare the old and proposed guides on the same
compiler. First try a known good answer and one with the mistake the
caller should expose. If two valid designs use different physical result
slots, adapt the caller to each. Keep the submissions unchanged and retain
the original diagnostic along with the correction.

The [writing probes](../scripts/probe_agent_guide.py) provide
public development tasks for arithmetic, byte offsets, cursor updates, partial and
all-or-nothing writes, filtering, map updates, generic loans, private fragment
names and refused owner transfers. The prompt includes only the selected
guide, task and response instructions. The grader keeps its caller and
expected outcomes separate. It makes no model requests.

```sh
python3 scripts/probe_agent_guide.py prompt cursor --guide "$scratch/previous.md" > "$scratch/before.txt"
python3 scripts/probe_agent_guide.py prompt cursor > "$scratch/after.txt"
```

Give each prompt to a fresh session with the same model and settings.
Disable tools, history, repository context and retrieval. Save the first
responses verbatim as `before/cursor.vive` and `after/cursor.vive` in the
scratch directory. Review them before running them. Use a disposable
environment for untrusted submissions. Check the requested signature,
algorithm, resource use and absence of hidden dependencies as well as
the observable results.

If several details differ, change one at a time in separate copies of a
failed answer. For instance, changing `import input.vive` to `imports input`
cannot make a private input group visible. Adding `pub` to the provider’s
`signature` can. Keep the original grade and teach the distinction that
explains the failure.

The `offsets` task exposed a missing declaration. A writer used the
right index units but invented `layout BE48 = u48be`. Changing only
that line to `type BE48 = bytes<u48be>` made the program pass. Keep the
declaration beside both uses in the [index table](agent-guide.md#know-the-unit-of-every-index).
Test with seven distinct bytes. A six-byte field fits at byte 1.
Cell 1 starts at byte 6 and refuses.

For example, the `lane` task checks an indexed edit with a name collision.
A shortened explanation once led a writer to list the same name as both
an input and a private local. A complete fragment header resolved the
ambiguity. Check that the answer actually opens the indexed edit in a
fragment. Scalar branches could compute the same result.

```sh
.venv/bin/python scripts/probe_agent_guide.py compare "$scratch/before" "$scratch/after" --tasks cursor --native
```

Omit `--tasks` to score all the public tasks. The comparison reports
outcomes by task and counts missing submissions in the denominator. It totals
source tokens only where both answers passed the same checks. This measures
the delivered source, excluding prompt and reasoning tokens. Inspect diagnostics
on stderr. The report can finish successfully even with failed tasks. For one
submission, `python3 scripts/probe_agent_guide.py grade cursor FILE --native`
exits nonzero on failure and needs no tokenizer.

Pair results by task. Vary the order, repeat close comparisons and record
first-pass successes over **all** attempts. Name the tasks gained and lost
even if the total stays the same. Distinguish invalid source, a rejected
caller, wrong behavior, an unnecessarily expensive solution and a provider
failure. Score repairs separately. For an uncertain addition, repeat without
it to see whether it helped. Compare the size and work of correct solutions.
For example, teaching a checked field store may replace a sequence of byte
stores and manual checks. Verify the destination after a short write before
crediting the shorter program. Measure runtime separately.

For instance, two programs can maintain a sliding sum correctly. One scans
every retained item. The other stores a total beside the queue. Submit a
single new item to a full queue and vary the queue length. Time the update
separately from initialization. Check an eviction, a refused append and a
change in window size. If the total survives each transition and the code
avoids the scan, keep the advice about representation and update order.

Before concluding that an edit generalizes, freeze the text and try fresh
tasks that combine the concepts differently. Keep their answers out of the
guide. Once a failure informs a revision, it becomes a development case.
Report the revision, token change, tasks, model, observation counts and
remaining failures with the change. A finite trial does not guarantee
correctness on arbitrary programs. For a formal comparison use the
[authoring study protocol](../surface/authoring/README.md).

## Check what the reader sees

The [public documentation](https://vive-code-lang.github.io/vive/) publishes `docs/` and opens the rest of the repository on GitHub. Keep links relative to the Markdown file so they work in the checkout and in the local manual too. For a directory listing, include the trailing `/`. To link to a guide, name its Markdown file, including `README.md` for a directory’s introduction.

From the repository root, run `make setup` for the documentation dependencies. `make docs-check` checks local files, images and heading fragments across the maintained guides. It also checks that both generated language references match their sources. The site and the checker discover Markdown guides throughout the repository, including component guides that a reader finds through search. Link a new guide from its parent so someone can browse to it as well. [Guide discovery](../scripts/documentation.py) · [Specification checks](spec/README.md#normal-commands)

While editing, run `.venv/bin/python scripts/check_docs.py docs/first-program.md`
to check links from that page, including fragments on other pages. Pass more
filenames to check them together. After renaming a page or heading, run
`make docs-check` to catch broken links from other guides.

### Run the examples

`make docs-examples` builds the tools and runs the marked examples. Run the full set in a Git checkout with a Unix shell, the [pinned Lean toolchain](../core/README.md#try-it), C and C++ build tools (`cc`, `clang`, `clang++`, `ar`) and `rustc` 1.82 or later. The benchmark example reads the Git revision, and the server example uses a loopback connection. To run just one page, install its prerequisites, run `./dev build`, then use `.venv/bin/python scripts/check_doc_examples.py docs/first-program.md`. For an unmarked procedure, run the affected commands in order from the stated directory and inspect the result against the text. Verify steps that require a clean directory or an installed wheel in that environment.

For a small, repeatable shell example, put `<!-- vive:run -->` immediately before a fenced `sh` block. Follow it with a fenced `json` or `text` block containing the expected standard output. The [first run in the README](../README.md#run-a-program) shows the rendered pair. The runner starts each block in a fresh shell at the repository root, in page order. Blocks on a page share a temporary directory through `$TMPDIR`. For a command that demonstrates a failure, give the expected exit status in the marker, such as `<!-- vive:run exit=1 -->`. Derive expected values from the example’s semantics, and review changes to them alongside the code.

For a complete standalone program, put `<!-- vive:check -->` immediately
before a fenced `vive` block. The runner copies the published code into
a temporary file and calls `./vive check` on it. Include imports and
type defaults, as in [this collection example](../core/std/map.md#copy-or-borrow-a-value).
To check the result of calling a procedure, use a shell example with
`./vive run` and the expected output.

### Check the local site

For navigation or rendering changes, run `./vive docs`, open the [local manual](http://localhost:8787) and follow the affected route from the home page. Check the destination heading, code blocks and tables at a narrow width. In a second terminal, run `.venv/bin/python scripts/check_site.py` to check the generated links. With Playwright installed, `node scripts/browser_check.cjs` exercises navigation, search, keyboard access and themes. Set `BROWSER_ENGINE=firefox` for Firefox. Keep the site available until the checks finish.

For changes to a specification, use its [reader and conformance checks](spec/README.md). Include the page or section and the check you actually exercised in the [handoff](agent-coordination.md).
