<picture>
  <source media="(prefers-reduced-motion: reduce) and (prefers-color-scheme: dark)" srcset="assets/brand/readme/vive-readme-dark.png">
  <source media="(prefers-reduced-motion: reduce)" srcset="assets/brand/readme/vive-readme-light.png">
  <source media="(prefers-color-scheme: dark)" srcset="assets/brand/readme/vive-readme-dark.gif">
  <img src="assets/brand/readme/vive-readme-light.gif" alt="Vive. Two linked golden Yuzus in dark glasses jiving with white mobility canes. Built for agents." width="1280">
</picture>

<p align="center"><strong>A programming language for agents.</strong><br>Humans welcome. Tokens aren't free.</p>

Vive puts agent authoring first: compact source, explicit contracts, and a compiler that handles the bookkeeping. Human readability is a convenience, not the design constraint.

<p align="center">
  <a href="surface/README.md">Get started</a> &nbsp; / &nbsp;
  <a href="surface/spec/SPEC.md">Surface spec</a> &nbsp; / &nbsp;
  <a href="core/spec/SPEC.md">Core spec</a> &nbsp; / &nbsp;
  <a href="surface/RESEARCH.md">Research</a> &nbsp; / &nbsp;
  <a href="surface/PLAN.md">Roadmap</a>
</p>

## Try Vive

Check a Surface program with Python 3.10+. No packages required.

```sh
git clone https://github.com/vive-code-lang/vive.git
cd vive
./surface/vive check surface/spec/examples/sum.vive
./surface/vive api surface/spec/examples/sum.vive --entry sum_to
```

To run or build it, follow the [Surface quick start](surface/README.md) for Core's pinned Lean toolchain and a C compiler.

## Built so far

- **Surface:** numeric domains, local inference, structured control flow and scalar `Result` returns.
- **Core:** Lean-checked ownership and concurrency, with native C emission.
- **Full-flow tests:** Surface source through Core admission to reference and native execution.

Vive is experimental. The implemented subset is growing; the full language and production compiler are still in development. The mascots have shipped their dance moves ahead of schedule.

## Explore the atlas

```sh
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
./vive docs
```

Open **[localhost:8787](http://localhost:8787)** for the paired language specs, research and executable demos. Contributing? Start with [AGENTS.md](AGENTS.md).

[Apache 2.0 with LLVM exception](LICENSE) · [Design identity and GitHub asset guide](docs/design-identity.md).
