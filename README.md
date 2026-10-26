<picture>
  <source media="(prefers-reduced-motion: reduce) and (prefers-color-scheme: dark)" srcset="assets/brand/readme/vive-readme-dark.png">
  <source media="(prefers-reduced-motion: reduce)" srcset="assets/brand/readme/vive-readme-light.png">
  <source media="(prefers-color-scheme: dark)" srcset="assets/brand/readme/vive-readme-dark.gif">
  <img src="assets/brand/readme/vive-readme-light.gif" alt="Vive. Two linked golden Yuzus in dark glasses dancing the jive." width="1280">
</picture>

<p align="center"><strong>A language for agent-built systems.</strong><br>Precise contracts. Compact programs. Smaller deployments by design.</p>

<p align="center">
  <a href="docs/vive/18-domain-frontend.md">Get started</a> &nbsp; / &nbsp;
  <a href="surface/spec/SPEC.md">Surface spec</a> &nbsp; / &nbsp;
  <a href="core/spec/SPEC.md">Core spec</a> &nbsp; / &nbsp;
  <a href="docs/vive/14-size-optimization.md">Research</a> &nbsp; / &nbsp;
  <a href="docs/vive/13-roadmap.md">Roadmap</a>
</p>

## Try Vive

Requires Python 3 and Clang.

```sh
git clone https://github.com/vive-code-lang/vive.git
cd vive
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
./vive run examples/domains/kernel.vive --input 10
```

The example returns **285**. Inspect its contracts with `./vive api examples/domains/kernel.vive`.

## Built so far

- **Numeric domains** with checked bounds and inferred helpers.
- **Native and WebAssembly kernels** from the same source.
- **A Lean-checked systems core** with resource ownership, concurrency and native C output. See the [core guide](core/README.md).
- **A local research atlas** with the language specification, 100-language audit and reproducible experiments.

Vive is experimental. The compiler and full language are in active development.

## Explore the atlas

```sh
./vive docs
```

Open **[localhost:8787](http://localhost:8787)** for the specification, interactive results and live compiler demo.


## Build with us

Start with the [roadmap](docs/vive/13-roadmap.md), [examples](examples/) or [contributor context](AGENTS.md). Run `./vive verify` to check the executable subset.

[Apache 2.0 with LLVM exception](LICENSE) · [Design identity and GitHub asset guide](docs/design-identity.md).
