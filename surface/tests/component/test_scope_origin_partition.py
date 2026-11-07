"""Frozen R01 transfer faults from the independent origin audit.

Independent origin-audit control R01 was frozen against d0e29f5 before
execution. It requires ordinary Source success
and correspondence refusal, with no fact, when an authored fallback RHS name is
relabeled as generated cleanup. The borrowed-return variant preserves a real
transformation anchor/part; missing retained raw expressions remain forbidden.
"""
from dataclasses import replace
from unittest.mock import patch

from surface.compiler.authored_sites import AuthoredIndexError, index_scope_origins
from surface.compiler.custody_facts import collect_entry
from surface.compiler.failure_scopes import _Expand
from surface.tests.component.test_scope_origins import ORACLE, _SourceFixture


class ScopeOriginPartition(_SourceFixture):
    def fact(self, checked):
        expected = next(row for row in ORACLE['positives'] if row['fixture'] == 'before'
                        and row['expected']['site']['function']['name'] == 'worker'
                        and row['expected']['site']['kind'] == 'return')
        index = index_scope_origins(self.source(), checked, source_name='source.vive')
        selected = expected['selection']
        site = index.select(selected['function_ordinal'], selected['function_span'],
                            selected['statement_ordinal'], selected['head_span'])
        return collect_entry(checked, index, site), expected['expected']

    def corrupted(self, borrowed):
        touched = []
        clean = _Expand.clean
        def fault(expansion, node):
            result = clean(expansion, node)
            if node.kind == 'name' and node.value == 'work_code' and node.token.line == 13:
                self.assertEqual(node.token.column, 45)
                lineage = result._scope_origin.synthetic('cleanup')
                if borrowed:
                    raw = expansion.origins.raw_inventory
                    # Read the actual frozen return/owner origins, rather than
                    # manufacturing an invalid source or guessing a fresh name.
                    rows = [(row.kind, row.lineage) if hasattr(row, 'lineage') else row for row in raw]
                    returned = next(mark for kind, mark in rows if kind == 'return'
                                    and mark.function == 3 and mark.entry == 2)
                    acquired = next(mark for kind, mark in rows if kind == 'failure_scope' and mark.function == 3)
                    lineage = replace(lineage, anchor=returned.raw)
                    object.__setattr__(lineage, 'part', (acquired.declarations[0], 'owner'))
                result._scope_origin = lineage
                touched.append(True)
            return result
        with patch.object(_Expand, 'clean', new=fault):
            checked = self.checked()
        self.assertEqual(touched, [True])
        self.assertIs(checked._ownership_validated, True)
        return checked

    def test_r01_authored_rhs_cannot_be_reclassified_as_cleanup(self):
        observed, expected = self.fact(self.checked())
        self.json_equal(observed, expected)
        with self.assertRaises(AuthoredIndexError) as caught:
            self.fact(self.corrupted(False))
        self.assertEqual(caught.exception.reason, 'correspondence')

    def test_r01_borrowed_return_anchor_cannot_replace_a_retained_expression(self):
        with self.assertRaises(AuthoredIndexError) as caught:
            self.fact(self.corrupted(True))
        self.assertEqual(caught.exception.reason, 'correspondence')
