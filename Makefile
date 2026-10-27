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
	$(PYTHON) -m pip install -r requirements-research.txt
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
	$(PYTHON) -m pip install -r requirements-brand.txt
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
