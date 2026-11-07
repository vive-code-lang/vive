"""Admission/correspondence prerequisites, not execution of recovery histories."""
from pathlib import Path

from surface.compiler.authored_sites import index_scope_origins
from surface.compiler.frontend import Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
from surface.tests.component.test_scope_origins import _SourceFixture


ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/context/scoped-recovery'
SEEDS = ROOT / 'surface/tests/context/scope-origins'
EDITIONS = (
    (SEEDS / 'before.vive', PACKET / 'candidate-main.vive'),
    (SEEDS / 'after.vive', PACKET / 'candidate-wrapper9.vive'),
    (SEEDS / 'shadow.vive', PACKET / 'candidate-shadow.vive'),
)


class ScopedRecoveryPrerequisites(_SourceFixture):
    def test_complete_api_and_trace_products_preserve_the_source_contract(self):
        for seed, candidate in EDITIONS:
            apis = {}
            for path in (seed, candidate):
                models = {trace: load(path, self.library(), trace_authored_origins=trace)
                          for trace in (False, True)}
                for model in models.values():
                    self.assertIs(model._ownership_validated, True)
                self.json_equal(models[False].api(), models[True].api())
                apis[path] = models[False].api()
                for name, function in models[False].functions.items():
                    if not function.public or function.body is None:
                        continue
                    with self.subTest(source=path.name, entry=name):
                        self.assertEqual(Emitter(models[False]).program_export(name),
                                         Emitter(models[True]).program_export(name))
                        self.assertEqual(emit_shared(models[False], name),
                                         emit_shared(models[True], name))
            self.json_equal(apis[seed], apis[candidate])

    def test_fresh_origin_indexes_cover_the_nested_consuming_match(self):
        for pair in EDITIONS:
            for path in pair:
                with self.subTest(source=path.name):
                    model = load(path, self.library(), trace_authored_origins=True)
                    index = index_scope_origins(path.read_text(), model, source_name=path.name)
                    index.require_current(model)
                    self.assertEqual(index.source_name, path.name)
        # No collected facts, dependency freshness, actual edits or runtime
        # observations are inferred from successful index construction.
