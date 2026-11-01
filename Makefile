PYTHON := .venv/bin/python

.PHONY: setup docs site research experiments size-research verify brand mascot-motion yuzu-assets proof specs spec-check spec-conformance spec-assets

setup:
	python3 -m venv .venv
	$(PYTHON) -m pip install -r requirements.txt

docs:
	./vive docs

site:
	./vive docs --build-only

specs:
	$(PYTHON) scripts/specs.py --write

spec-check:
	$(PYTHON) scripts/specs.py --check

spec-conformance:
	$(PYTHON) scripts/specs.py --check --conformance

spec-assets:
	$(PYTHON) scripts/build_spec_assets.py

research:
	$(PYTHON) scripts/build_research.py
	$(PYTHON) scripts/build_matrices.py
	$(PYTHON) scripts/build_results.py

experiments:
	./vive experiment all
	$(PYTHON) scripts/build_results.py

size-research:
	$(PYTHON) -m pip install -r requirements/research.txt
	./vive experiment size-optimization
	./vive experiment generic-sharing
	$(PYTHON) scripts/verify_size.py
	$(PYTHON) scripts/build_size_report.py
	$(PYTHON) scripts/build_results.py

verify:
	./vive verify

proof:
	$(PYTHON) scripts/check_lean.py

brand:
	$(PYTHON) -m pip install -r requirements/brand.txt
	$(PYTHON) scripts/build_theme.py --check
	node scripts/prepare_golden_swing.cjs
	$(PYTHON) scripts/build_brand_assets.py
	node scripts/render_assets.cjs
	node scripts/render_github_assets.cjs
	$(PYTHON) scripts/finalize_brand_assets.py

mascot-motion:
	$(PYTHON) scripts/build_mascot_motion.py
	node scripts/render_mascot_motion.cjs
	$(PYTHON) scripts/build_mascot_motion.py

yuzu-assets:
	$(MAKE) brand
	$(MAKE) mascot-motion

# Scope names describe what executes. The broad Python sweep includes legacy mixed tests.
SURFACE_TESTS := test-surface-unit test-surface-component test-surface-evidence test-surface-python test-surface-core test-surface-exports

.PHONY: test-root $(SURFACE_TESTS)
test-root $(SURFACE_TESTS): export PYTHONPATH := $(CURDIR):$(CURDIR)/surface/tests$(if $(PYTHONPATH),:$(PYTHONPATH))

test-root:
	$(PYTHON) -m unittest discover -s tests

test-surface-unit:
	$(PYTHON) -m unittest discover -s surface/tests/unit

test-surface-component:
	$(PYTHON) -m unittest discover -s surface/tests/component

test-surface-evidence:
	$(PYTHON) -m unittest discover -s surface/tests -p 'test_*_evidence.py'

test-surface-python:
	$(PYTHON) -m unittest discover -s surface/tests -p 'test_*.py'

test-surface-core:
	@work=$$(mktemp -d "$${TMPDIR:-/tmp}/vive-scalar.XXXXXX") && \
	  echo "Scalar report in $$work/report.json" && \
	  $(PYTHON) surface/tests/integration.py --report "$$work/report.json"

test-surface-exports:
	cd core && lake build nativeC
	@work=$$(mktemp -d "$${TMPDIR:-/tmp}/vive-exports.XXXXXX") && \
	  echo "Export artifacts in $$work" && \
	  $(PYTHON) surface/tests/exports.py --artifacts "$$work/run"
