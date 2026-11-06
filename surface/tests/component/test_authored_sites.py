"""Authored identities versus independent source spans, without custody claims."""
import unittest

from surface.compiler.authored_sites import AuthoredIndexError
from surface.tests.component.custody_support import ORACLE, SOURCE, SourceFixture


class AuthoredSites(SourceFixture):
    def test_all_literal_function_binding_and_statement_ids(self):
        checked = self.checked(); index = self.index(checked)
        self.assertEqual(len(index.functions), 6)
        for name in ORACLE['functions']:
            self.assertEqual(index.function_ref(checked.functions[name]), self.function_ref(name))
        for label, expected in ORACLE['bindings'].items():
            matches = [row for row in index.bindings if row.function is checked.functions[expected['function']]
                       and row.name_span == tuple(expected['span'])]
            self.assertEqual(len(matches), 1, label)
            self.assert_binding(index.binding_ref(matches[0].binding), label)
        for name, expected in ORACLE['selections'].items():
            site = self.select(index, name)
            self.assertEqual(index.statement_ref(site.function, site.node)['head_span'], expected['head_span'])
            self.assertEqual(index.statement_ref(site.function, site.node)['ordinal'], expected['statement'])

    def test_authored_ordinals_ignore_checked_container_order(self):
        checked = self.checked()
        for fn in checked.functions.values():
            fn.bindings.reverse()
        checked.functions = dict(reversed(tuple(checked.functions.items())))
        # This is a correspondence-only fault injection, not permission to use
        # reordered parameter storage in the normal custody checker or emitter.
        index = self.index(checked)
        for label, expected in ORACLE['bindings'].items():
            matches = [row for row in index.bindings if row.function is checked.functions[expected['function']]
                       and row.name_span == tuple(expected['span'])]
            self.assertEqual(len(matches), 1, label)
            self.assert_binding(index.binding_ref(matches[0].binding), label)
        self.assertEqual(self.select(index, 'shadow-continue').ordinal, 7)

    def test_scope_visibility_is_before_binding_and_after_branch_scope(self):
        checked = self.checked(); index = self.index(checked)
        def visible(name):
            site = self.select(index, name)
            return {name: index.binding_ref(b) for name,b in index.visible_bindings(site.function,site.node).items()}
        self.assertNotIn('total', visible('open-ok'))
        self.assertNotIn('i', visible('count-preheader'))
        self.assertNotIn('i', visible('idle-preheader'))
        self.assert_binding(visible('shadow-continue')['h'], 'run.shadow')
        self.assert_binding(visible('read-err-retained')['h'], 'run.owner')
        self.assert_binding(visible('read-err-retained')['i'], 'run.index')
        self.assertNotIn('i', visible('close-err-consumed'))

    def test_reused_or_inserted_checked_statement_is_not_an_authored_site(self):
        checked = self.checked(); good = checked.functions['run'].body[0].value[1].children
        good.insert(1, good[0])
        with self.assertRaises(AuthoredIndexError):
            self.index(checked)

    def test_same_name_different_checked_binding_is_not_a_name_resolution_match(self):
        checked = self.checked(); fn = checked.functions['run']
        owner = next(b for b in fn.bindings if b.token.line == 16)
        shadow = next(b for b in fn.bindings if b.token.line == 20)
        names = []
        def walk(node):
            if node.kind == 'name' and node.binding is owner:
                names.append(node)
            for child in node.children:
                if isinstance(child,list):
                    for item in child:walk(item)
                else:walk(child)
            if node.kind in ('match','owner_match','transition_match'):
                for arm in node.value:
                    for child in arm.children:walk(child)
        for node in fn.body:walk(node)
        self.assertTrue(names)
        names[0].binding = shadow
        with self.assertRaises(AuthoredIndexError):
            self.index(checked)

    def test_exact_spans_and_ordinals_refuse_invalid_scalar_shapes(self):
        checked = self.checked(); index = self.index(checked)
        for ordinal,span,statement,head in [
            (True,[11,5,11,8],2,[17,7,17,12]),
            (3,[11,5,11,8],-1,[17,7,17,12]),
            (3,[11,5,11,9],2,[17,7,17,12]),
            (3,[11,5,11,8],2,[17,7,18,12]),
            (3,[11,5,11,8],2,[17,7,17,7]),
            (3,[11,5,11,8],2,[17,8,17,13]),
        ]:
            with self.subTest(ordinal=ordinal,span=span,statement=statement,head=head), self.assertRaises(AuthoredIndexError):
                index.select(ordinal,span,statement,head)


if __name__ == '__main__':
    unittest.main()
