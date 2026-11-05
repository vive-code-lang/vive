"""Independent metadata controls; these do not execute or authenticate Core."""
from copy import deepcopy
import unittest

from surface.compiler.host_schemas import build_host_schemas


def record(name, fields=()):
    return {'name': name, 'params': [], 'resource': False, 'hostOwned': False,
            'anchor': None, 'constructible': True, 'hostView': True,
            'fields': [{'name': field, 'ty': deepcopy(ty)} for field, ty in fields]}


def interface():
    # Provider order deliberately differs from root and dependency order.
    return {'procedures': [], 'nominals': [
        record('Condition', [('fields', {'kind': 'host-slice', 'element': {'kind': 'str'}}),
                             ('desc', {'kind': 'bool'})]),
        record('Unused'),
        record('Index', [('fields', {'kind': 'host-slice', 'element': {
            'kind': 'host-record', 'name': 'IndexField'}})]),
        record('Order', [('conditions', {'kind': 'host-slice', 'element': {
            'kind': 'host-record', 'name': 'Condition'}})]),
        record('IndexField', [('name', {'kind': 'str'}), ('desc', {'kind': 'bool'})]),
    ]}


class HostSchemas(unittest.TestCase):
    def test_selected_closure_keeps_provider_and_field_order(self):
        data = interface()
        self.assertEqual(build_host_schemas(data, ['Order', 'Index', 'Order']), [
            {'name': 'Condition', 'hostView': True, 'fields': [
                {'name': 'fields', 'type': {'kind': 'host-slice', 'element': {'kind': 'str'}}},
                {'name': 'desc', 'type': {'kind': 'bool'}}]},
            {'name': 'Index', 'hostView': True, 'fields': [
                {'name': 'fields', 'type': {'kind': 'host-slice', 'element': {
                    'kind': 'host-record', 'name': 'IndexField'}}}]},
            {'name': 'Order', 'hostView': True, 'fields': [
                {'name': 'conditions', 'type': {'kind': 'host-slice', 'element': {
                    'kind': 'host-record', 'name': 'Condition'}}}]},
            {'name': 'IndexField', 'hostView': True, 'fields': [
                {'name': 'name', 'type': {'kind': 'str'}},
                {'name': 'desc', 'type': {'kind': 'bool'}}]},
        ])

    def test_empty_unused_records_and_empty_selection(self):
        data = interface()
        self.assertEqual(build_host_schemas(data, (name for name in ['Unused', 'Unused'])),
                         [{'name': 'Unused', 'hostView': True, 'fields': []}])
        self.assertEqual(build_host_schemas(data, []), [])

    def test_all_supported_field_kinds_and_recursive_records(self):
        data = {'nominals': [record('Leaf', [('parent', {'kind': 'host-record', 'name': 'Root'})]),
                             record('Root', [('count', {'kind': 'word'}),
                                             ('ready', {'kind': 'bool'}),
                                             ('text', {'kind': 'str'}),
                                             ('leaf', {'kind': 'host-record', 'name': 'Leaf'}),
                                             ('texts', {'kind': 'host-slice', 'element': {'kind': 'str'}}),
                                             ('children', {'kind': 'host-slice', 'element': {
                                                 'kind': 'host-record', 'name': 'Root'}})])]}
        result = build_host_schemas(data, ['Root'])
        self.assertEqual([row['name'] for row in result], ['Leaf', 'Root'])
        self.assertEqual(result[0]['fields'], [
            {'name': 'parent', 'type': {'kind': 'host-record', 'name': 'Root'}}])
        self.assertEqual([f['name'] for f in result[1]['fields']],
                         ['count', 'ready', 'text', 'leaf', 'texts', 'children'])

    def test_query_and_catalogue_results_are_independent_copies(self):
        data = interface()
        before = deepcopy(data)
        first = build_host_schemas(data, ['Order'])
        second = build_host_schemas(data, ['Order'])
        first[0]['fields'][0]['type']['element']['kind'] = 'word'
        first[1]['fields'].clear()
        first[0]['name'] = 'Changed'
        self.assertEqual(data, before)
        self.assertEqual(second[0]['fields'][0]['type'],
                         {'kind': 'host-slice', 'element': {'kind': 'str'}})
        data['nominals'][0]['fields'][0]['ty']['element']['kind'] = 'bool'
        self.assertEqual(second[0]['fields'][0]['type']['element'], {'kind': 'str'})

    def test_marker_is_exact_on_roots_and_transitive_records(self):
        for index in (0, 3):
            for marker in (False, None, 1, 'true', [], {}):
                data = interface()
                data['nominals'][index]['hostView'] = marker
                with self.subTest(index=index, marker=marker), self.assertRaises(ValueError):
                    build_host_schemas(data, ['Order'])
            data = interface()
            del data['nominals'][index]['hostView']
            with self.subTest(index=index, marker='absent'), self.assertRaises(ValueError):
                build_host_schemas(data, ['Order'])

    def test_missing_roots_and_transitive_schemas_are_not_reconstructed(self):
        data = interface()
        data['nominals'] = [n for n in data['nominals'] if n['name'] != 'Condition']
        data['source'] = 'host Condition fields:slice.str desc:bool'
        for roots in (['Order'], ['Missing']):
            with self.subTest(roots=roots), self.assertRaisesRegex(ValueError, 'missing'):
                build_host_schemas(data, roots)

    def test_formals_and_matching_ordinary_shapes_do_not_grant_authority(self):
        data = {'procedures': [{'name': 'choose', 'formals': [
            {'name': 'arg', 'ty': {'kind': 'host-record', 'name': 'Plain'}}]}],
            'nominals': [record('Plain', [('value', {'kind': 'word'})])]}
        del data['nominals'][0]['hostView']
        with self.assertRaisesRegex(ValueError, 'hostView'):
            build_host_schemas(data, ['Plain'])

    def test_unrelated_nominal_contents_are_not_host_dependencies(self):
        data = interface()
        data['nominals'].extend([
            {'name': 'Plain', 'hostView': False, 'fields': 'not a host schema'},
            {'name': 'Hidden', 'constructible': False, 'fields': []},
            {'name': 'Opaque', 'hostOwned': True, 'params': ['T']},
        ])
        data['procedures'] = [{'name': 'unrelated', 'ty': {'kind': 'host-record', 'name': 'Missing'}}]
        self.assertEqual(build_host_schemas(data, ['Unused']),
                         [{'name': 'Unused', 'hostView': True, 'fields': []}])
        for name in ('Plain', 'Hidden', 'Opaque'):
            with self.subTest(name=name), self.assertRaises(ValueError):
                build_host_schemas(data, [name])

    def test_public_availability_and_exact_owner_flags_are_required(self):
        for key, values in (
                ('constructible', (False, None, 1, 'true')),
                ('resource', (True, None, 0, 'false')),
                ('hostOwned', (True, None, 0, 'false'))):
            for value in values:
                data = interface()
                data['nominals'][0][key] = value
                with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                    build_host_schemas(data, ['Order'])
        # A partial checked projection is not repaired from source or a marker.
        data = interface()
        data['nominals'][0].update(constructible=False, fields=[])
        with self.assertRaisesRegex(ValueError, 'complete available public'):
            build_host_schemas(data, ['Order'])

    def test_generic_scoped_and_variant_records_are_refused(self):
        for key, value in (
                ('params', ['T']), ('params', None), ('params', ()),
                ('anchor', {'kind': 'word'}), ('anchorView', {'kind': 'bytes'}),
                ('anchorField', 'root'), ('pairedRoots', []), ('pairedFields', []),
                ('alternatives', [{'name': 'Case', 'payload': []}]), ('alternatives', None)):
            data = interface()
            data['nominals'][0][key] = value
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                build_host_schemas(data, ['Order'])

    def test_mandatory_selected_record_facts_cannot_be_omitted(self):
        for key in ('params', 'resource', 'hostOwned', 'anchor', 'constructible', 'fields'):
            data = interface()
            del data['nominals'][0][key]
            with self.subTest(key=key), self.assertRaises(ValueError):
                build_host_schemas(data, ['Order'])

    def test_duplicate_nominal_and_field_names_are_ambiguous(self):
        for name in ('Condition', 'Unused'):
            data = interface()
            data['nominals'].append(record(name))
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, 'ambiguous'):
                build_host_schemas(data, ['Order'])
        data = interface()
        data['nominals'][0]['fields'].append(deepcopy(data['nominals'][0]['fields'][0]))
        with self.assertRaisesRegex(ValueError, 'duplicate host field'):
            build_host_schemas(data, ['Order'])

    def test_only_exact_admitted_field_type_shapes_are_supported(self):
        invalid = [None, 'word', {}, {'kind': 'word', 'width': 64}, {'kind': 'span'},
                   {'kind': 'bytes'}, {'kind': 'nominal', 'name': 'Unused', 'arguments': []},
                   {'kind': 'ref', 'element': {'kind': 'word'}},
                   {'kind': 'host-record', 'name': 'Unused', 'arguments': []},
                   {'kind': 'host-record', 'name': ''},
                   {'kind': 'host-record', 'name': 7},
                   {'kind': 'host-slice', 'element': {'kind': 'word'}},
                   {'kind': 'host-slice', 'element': {'kind': 'bool'}},
                   {'kind': 'host-slice', 'element': {'kind': 'str', 'encoding': 'utf8'}},
                   {'kind': 'host-slice', 'element': {'kind': 'host-slice', 'element': {'kind': 'str'}}},
                   {'kind': 'host-slice', 'element': {'kind': 'host-record', 'name': 'Unused'}, 'mutable': False}]
        for ty in invalid:
            data = {'nominals': [record('Root', [('field', ty)])]}
            with self.subTest(ty=ty), self.assertRaises(ValueError):
                build_host_schemas(data, ['Root'])

    def test_malformed_or_hidden_field_metadata_is_not_silently_erased(self):
        for fields in (None, {}, [None], [{'name': 'x'}],
                       [{'name': 'x', 'type': {'kind': 'word'}}],
                       [{'name': 'x', 'ty': {'kind': 'word'}, 'visible': False}],
                       [{'name': '', 'ty': {'kind': 'word'}}],
                       [{'name': 'bad\x00name', 'ty': {'kind': 'word'}}]):
            row = record('Root')
            row['fields'] = fields
            with self.subTest(fields=fields), self.assertRaises(ValueError):
                build_host_schemas({'nominals': [row]}, ['Root'])

    def test_malformed_envelopes_roots_and_nominal_names_fail_with_value_error(self):
        for data in (None, [], {}, {'nominals': None}, {'nominals': {}},
                     {'nominals': [None]}, {'nominals': [{}]},
                     {'nominals': [{'name': False}]}, {'nominals': [{'name': 'bad name'}]}):
            with self.subTest(data=data), self.assertRaises(ValueError):
                build_host_schemas(data, [])
        for roots in (None, False, 1, 'Order', b'Order', [None], [1], [''], ['Order\n'], ['a\x00b']):
            with self.subTest(roots=roots), self.assertRaises(ValueError):
                build_host_schemas(interface(), roots)

    def test_core_names_are_not_restricted_to_source_identifier_spelling(self):
        data = {'nominals': [record('namespace.Order-λ', [('field-name', {'kind': 'str'})])]}
        self.assertEqual(build_host_schemas(data, ['namespace.Order-λ']), [
            {'name': 'namespace.Order-λ', 'hostView': True,
             'fields': [{'name': 'field-name', 'type': {'kind': 'str'}}]}])


if __name__ == '__main__':
    unittest.main()
