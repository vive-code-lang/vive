PYTHON := .venv/bin/python

# The standalone macOS Lean toolchain otherwise links for a future deployment target.
ifeq ($(shell uname -s),Darwin)
export MACOSX_DEPLOYMENT_TARGET ?= 14.0
endif

.PHONY: setup docs site research experiments size-research verify brand mascot-motion yuzu-assets proof specs spec-check spec-conformance spec-assets

setup:
	python3 -m venv .venv
	$(PYTHON) -m pip install -r requirements.txt

docs:
	./vive docs

site:
	./vive docs --build-only

specs spec-check spec-conformance: export PYTHONPATH := $(CURDIR):$(CURDIR)/scripts$(if $(PYTHONPATH),:$(PYTHONPATH))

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
	node scripts/render_vive_assets.cjs
	node scripts/render_github_assets.cjs
	$(PYTHON) scripts/finalize_brand_assets.py

mascot-motion:
	$(PYTHON) scripts/build_mascot_motion.py
	node scripts/render_mascot_motion.cjs
	$(PYTHON) scripts/build_mascot_motion.py

yuzu-assets:
	$(MAKE) brand
	$(MAKE) mascot-motion

# Scope names describe what executes. Broad discovery includes the unit, component and evidence suites.
SURFACE_TESTS := test-surface-unit test-surface-component test-surface-evidence test-surface test-surface-core test-surface-exports

.PHONY: test-root $(SURFACE_TESTS)
test-root $(SURFACE_TESTS): export PYTHONPATH := $(CURDIR):$(CURDIR)/surface/tests$(if $(PYTHONPATH),:$(PYTHONPATH))

test-root:
	$(PYTHON) -m unittest discover -s tests

test-surface-unit:
	$(PYTHON) -m unittest discover -s surface/tests/unit

.PHONY: surface-compiler
surface-compiler:
	cd core && lake build surfaceCompiler

test-surface test-surface-unit test-surface-component test-surface-evidence test-surface-core test-surface-exports: surface-compiler

.PHONY: research-evidence
research-evidence:
	$(PYTHON) scripts/artifacts.py restore research

test-surface-component test-surface-evidence test-surface: research-evidence

test-surface-component:
	$(PYTHON) -m unittest discover -s surface/tests/component

test-surface-evidence:
	$(PYTHON) -m unittest discover -s surface/tests/retained_evidence

test-surface:
	$(PYTHON) -m unittest discover -s surface/tests -p 'test_*.py'

test-surface-core:
	@work=$$(mktemp -d "$${TMPDIR:-/tmp}/vive-scalar.XXXXXX") && \
	  echo "Scalar report in $$work/report.json" && \
	  $(PYTHON) surface/tests/cross_layer/integration.py --report "$$work/report.json"
	$(PYTHON) surface/tests/libraries/variant-results/check.py

# These binding suites consume the same Core C exporter.
.PHONY: core-native-c
core-native-c:
	cd core && lake build nativeC

test-surface-exports: core-native-c
	@work=$$(mktemp -d "$${TMPDIR:-/tmp}/vive-exports.XXXXXX") && \
	  echo "Export artifacts in $$work" && \
	  $(PYTHON) surface/tests/cross_layer/exports.py --artifacts "$$work/run"

.PHONY: test-core-word-unit test-core-byte-unit test-core-byte-integration test-stdlib-collections test-ffmpeg-unit test-ffmpeg-bindings test-ffmpeg-upstream test-defradb-unit test-defradb-bindings test-defradb-upstream

.PHONY: test-core-source-forms
test-core-source-forms:
	cd core && lake build vive nativeC
	$(PYTHON) core/tests/integration/source_forms/check.py
	$(PYTHON) core/tests/integration/source_forms/frame_places.py
	$(PYTHON) core/tests/integration/source_forms/logical_calls.py
	$(PYTHON) core/tests/integration/source_forms/hex.py
	$(PYTHON) core/tests/integration/source_forms/propagate.py
	$(PYTHON) core/tests/integration/source_forms/word_or.py

.PHONY: test-core-host-integration
test-core-host-integration:
	cd core && lake build nativeC Vive.JsonInput && lake env lean tests/integration/host_text/transport.lean
	$(PYTHON) core/tests/integration/host_views.py
	$(PYTHON) core/tests/integration/host_storage/check.py
	$(PYTHON) core/tests/integration/host_text/check.py
	$(PYTHON) core/tests/integration/scan_views.py
	$(PYTHON) core/tests/integration/initialization/check.py

.PHONY: test-core-build-inputs
test-core-build-inputs: core-native-c
	$(PYTHON) core/tests/integration/native_artifacts_check.py
	$(PYTHON) core/tests/integration/embedded_sources.py

.PHONY: test-core-packages
test-core-packages:
	cd core && lake build packageCore
	$(PYTHON) core/tests/integration/packages/check.py
	$(PYTHON) core/tests/integration/packages/mixed_check.py
	$(PYTHON) core/tests/integration/packages/mixed_oracle.py
	$(PYTHON) surface/tests/package-interop/task-projection/check.py
	cd core && lake env lean --run tests/integration/packages/Effects.lean

.PHONY: test-core-linked-calls
test-core-linked-calls:
	cd core && lake build vive nativeC declarations
	$(PYTHON) core/tests/integration/linked_calls.py
	$(PYTHON) core/tests/integration/requirements/check.py
	$(PYTHON) core/tests/integration/place_values/check.py

.PHONY: test-core-loops test-core-loop-unit test-core-loop-integration
test-core-loops:
	$(MAKE) test-core-loop-unit
	$(MAKE) test-core-loop-integration

test-core-loop-unit:
	cd core && for suite in tests/unit/Loop*.lean; do lake lean "$$suite" || exit; done

test-core-loop-integration:
	cd core && lake build vive nativeC
	cd core && lake lean tests/integration/checked_optimizer/OrderedMaps.lean -- --run ../benchmarks/cases/ports/ffmpeg/audio/audio_pcm_maps/packet.vive
	cd core && CC="$(CC)" lake lean tests/integration/ordered_loops/Guards.lean -- --run
	cd core && lake lean tests/integration/loop_plans/Reference.lean -- --run ../benchmarks/studies/core/checked_lanes/fixtures/byte/multiview.vive
	cd core && lake lean tests/integration/loop_plans/AffineExits.lean -- --run
	cd core && lake lean tests/integration/loop_plans/CallAccess.lean -- --run
	cd core && lake lean tests/integration/loop_storage.lean -- --run
	cd core && lake lean tests/integration/loop_affine/Plans.lean -- --run tests/integration/loop_affine/kernels.vive
	$(PYTHON) core/tests/integration/loop_affine/check.py
	CC="$(CC)" $(PYTHON) core/tests/integration/loop_affine/rank.py
	$(PYTHON) core/tests/integration/loop_qualification/refusing_nest.py
	$(PYTHON) core/tests/integration/loop_qualification/linear_fold.py
	CC="$(CC)" $(PYTHON) core/tests/integration/ambient_region/check.py
	$(PYTHON) core/tests/integration/loop_qualification/overlap.py
	CC="$(CC)" $(PYTHON) core/tests/integration/loop_plans/motion.py
	$(PYTHON) core/tests/integration/ordered_loops.py
	$(PYTHON) core/tests/integration/loop_profile.py
	CC="$(CC)" $(PYTHON) core/tests/integration/typed_lanes/check.py
	CC="$(CC)" $(PYTHON) core/tests/integration/channel_recurrences/check.py
	$(PYTHON) core/tests/integration/loop_report.py

test-core-word-unit:
	cd core && lake build Vive.Core.SSA.Build Vive.Core.SSA.Arguments && lake env lean tests/unit/WordSSA.lean

test-core-byte-unit:
	cd core && lake build Vive.Analysis.Difference && lake env lean tests/unit/Difference.lean

test-core-byte-integration:
	cd core && lake build nativeC declarations
	$(PYTHON) core/tests/integration/fixed_byte_reads.py
	$(PYTHON) core/tests/integration/named_byte_fields.py

.PHONY: test-stdlib-storage
test-stdlib-storage:
	cd core && lake build nativeC
	$(PYTHON) core/std/tests/storage/check.py

test-stdlib-collections:
	$(PYTHON) core/std/tests/collections/check.py

test-ffmpeg-unit:
	$(PYTHON) -m unittest discover -s ports/ffmpeg/tests/unit

test-ffmpeg-bindings: core-native-c
	$(PYTHON) ports/ffmpeg/tests/bindings/qoi_codec.py
	$(PYTHON) ports/ffmpeg/tests/bindings/bmp_encode.py

test-ffmpeg-upstream:
	$(PYTHON) ports/ffmpeg/tests/upstream/qoi_callbacks.py $(FFMPEG_TEST_ARGS)

test-defradb-unit:
	$(PYTHON) -m unittest discover -s ports/defradb/tests/unit

test-defradb-bindings: export PYTHONPATH := $(CURDIR)
test-defradb-bindings: core-native-c
	$(PYTHON) -m ports.defradb.tests.bindings.borrowed_query core
	$(PYTHON) -m ports.defradb.tests.bindings.native_limit core
	$(PYTHON) -m ports.defradb.tests.bindings.native_cursor core

test-defradb-upstream:
	@test -n "$(DEFRA_ORIGINAL)" && test -n "$(DEFRA_CANDIDATE)" || { echo "Set DEFRA_ORIGINAL and DEFRA_CANDIDATE to the matched defra binaries." >&2; exit 2; }
	PYTHONPATH=ports/defradb/tests/upstream $(PYTHON) ports/defradb/tests/upstream/cursor_pages.py "$(DEFRA_ORIGINAL)" "$(DEFRA_CANDIDATE)"

.PHONY: test-bench test-bench-unit test-bench-integration
test-bench: test-bench-unit test-bench-integration

test-bench-unit:
	$(PYTHON) -E -S -m unittest discover -s benchmarks/tests/unit

test-bench-integration:
	$(PYTHON) -E -S -m unittest discover -s benchmarks/tests/integration
