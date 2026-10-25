PYTHON := .venv/bin/python

.PHONY: setup docs site research experiments size-research verify brand mascot-motion yuzu-assets

setup:
	python3 -m venv .venv
	$(PYTHON) -m pip install -r requirements.txt

docs:
	./vive docs

site:
	./vive docs --build-only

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

brand:
	$(PYTHON) -m pip install -r requirements-brand.txt
	$(PYTHON) scripts/build_brand_assets.py
	node scripts/render_assets.cjs
	$(PYTHON) scripts/finalize_brand_assets.py

mascot-motion:
	$(PYTHON) scripts/build_mascot_motion.py
	node scripts/render_mascot_motion.cjs
	$(PYTHON) scripts/build_mascot_motion.py

yuzu-assets:
	node scripts/render_yuzu_assets.cjs
	$(PYTHON) scripts/build_mascot_motion.py
	VIVE_MASCOT_ROUND=round-03 node scripts/render_mascot_motion.cjs
	$(PYTHON) scripts/build_mascot_motion.py
