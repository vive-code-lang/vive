# Maintain the Vive manual

When a change affects how someone writes, checks, builds or calls a program, update the page they would have used **in the same commit as the behavior**. Start at the [documentation map](README.md) and follow the reader’s route. Try the old instructions on the changed checkout. The first step that gives a different result tells you where to start editing.

## Find the page that owns the change

| If you change… | Update… |
| --- | --- |
| How to install the tools or run a first program | The [toolchain setup](../core/README.md#try-it) or [first program](first-program.md). Check the short path from the [repository README](../README.md) too. |
| A command, flag, diagnostic or output format | The guide for the driver that accepts it. Start with [Surface commands](../surface/BUILDING.md#choose-the-entry-point), [project builds](../core/design/packages.md), [native tools](../core/tools/native.md) or the [Python wheel](../python/README.md). Check the driver’s help and its examples together. |
| Accepted syntax, a type rule, an observable outcome or an ABI | The [paired references](spec/README.md#choose-the-change-path) and the affected caller’s guide. Follow the specification workflow for rule IDs, compatibility, independent expectations and generated editions. |
| A library operation, provider or port | Its module guide, reached through the [Surface library](../surface/std/README.md), [Core library](../core/std/README.md) or [port index](../ports/README.md). Show the call and explain its outcomes. |
| A compiler pass, proof or developer command | Its design or tool guide. Update the [repository and test map](repository-architecture.md) if the owner or check moved. For a guarantee, link the theorem and name the model and assumptions. |
| A proposed feature or a measurement | Put the next decision in the owning layer’s plan. Put the method, revision, inputs, environment and observations with the [study](research/README.md) or [benchmark](../benchmarks/README.md). Follow the [artifact guide](artifacts/README.md) for retained material. |

For example, a new package build option belongs beside the command in the package guide. Show what file the option produces and how to use it. If it changes the interface of that file, update the consumer’s guide and the relevant contract. A new optimizer implementation with the same public behavior belongs in the optimizer guide when it changes how contributors investigate the pass.

## Write a page someone can use

- **Start with the reader’s task.** In a tutorial, take one program from source to an observable result and explain a choice the reader can change. In a procedure, give the working directory, prerequisites, commands and expected result in execution order. Identify commands that open a server, write files or need a separate toolchain. Show how to stop a long-running example.
- **Use the names readers see.** Use the same terms as the source, API and diagnostics. Define an unfamiliar term through the example that needs it. Name the component that does the work. A heading such as “Build a shared library” helps someone find the command again.
- **Make the contract concrete.** In a reference, state what inputs are accepted, what the operation does and what the caller receives. For a borrowed or owned value, name who can use it after success and after refusal. For a compiler explanation, trace a small input through the relevant stages and link the implementation or independent test.
- **Name the scope where it matters.** Specify the driver, source form and target. For instance, `./surface/vive run` takes a Surface module, while `./vive run` on a standalone file selects the numeric control. Use present tense for behavior a reader can exercise. Identify proposed work, finite test results and modeled guarantees precisely. A timing needs a workload, a baseline, units and a link to the run.
- **Give each fact one home.** Keep a full procedure beside the tool or module it describes. Link it from the nearest guide, using a relative path and a label that names the task. Add a route from the documentation map when introducing a new subject. Prefer a link to a checked-in source example for longer programs. Keep commonly linked headings and stable rule IDs addressable when reorganizing a page.
- **Replace superseded advice.** Rewrite the affected paragraph so it describes the current checkout. Keep a plan focused on open decisions and a checkpoint focused on what the next contributor should do. Link a dated record or an exact Git revision for the history. Preserve original inputs, outputs, failures and attribution in the record. Cite a restored file by its published release or pinned Git URL from the [artifact catalog](artifacts/catalog.json) so the link works in a clean checkout. Edit the source of generated pages and regenerate through the owning tool.

## Check what the reader sees

From the repository root, run `make setup` for the documentation dependencies. `make docs-check` checks local files, images and heading fragments across the maintained guides. It also checks that both generated language references match their sources. The site and the checker discover Markdown guides throughout the repository, including component guides that a reader finds through search. Link a new guide from its parent so someone can browse to it as well. [Guide discovery](../scripts/documentation.py) · [Specification checks](spec/README.md#normal-commands)

### Run the examples

`make docs-examples` builds the tools and runs the marked examples. Run the full set in a Git checkout with a Unix shell, the [pinned Lean toolchain](../core/README.md#try-it), C and C++ build tools (`cc`, `clang`, `clang++`, `ar`) and `rustc` 1.82 or later. The benchmark example reads the Git revision, and the server example uses a loopback connection. To run just one page, install its prerequisites, run `./dev build`, then use `.venv/bin/python scripts/check_doc_examples.py docs/first-program.md`. For an unmarked procedure, run the affected commands in order from the stated directory and inspect the result against the text. Verify steps that require a clean directory or an installed wheel in that environment.

For a small, repeatable shell example, put `<!-- vive:run -->` immediately before a fenced `sh` block. Follow it with a fenced `json` or `text` block containing the expected standard output. The [first run in the README](../README.md#run-a-program) shows the rendered pair. The runner starts each block in a fresh shell at the repository root, in page order. Blocks on a page share a temporary directory through `$TMPDIR`. For a command that demonstrates a failure, give the expected exit status in the marker, such as `<!-- vive:run exit=1 -->`. Derive expected values from the example’s semantics, and review changes to them alongside the code.

### Check the local site

For navigation or rendering changes, run `./vive docs`, open the [local manual](http://localhost:8787) and follow the affected route from the home page. Check the destination heading, code blocks and tables at a narrow width. In a second terminal, run `.venv/bin/python scripts/check_site.py` to check the generated links. With Playwright installed, `node scripts/browser_check.cjs` exercises navigation, search, keyboard access and themes. Set `BROWSER_ENGINE=firefox` for Firefox. Keep the site available until the checks finish.

For changes to a specification, use its [reader and conformance checks](spec/README.md). Include the page or section and the check you actually exercised in the [handoff](agent-coordination.md).
