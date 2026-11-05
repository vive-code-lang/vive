"""Input-only Rust observer for the six frozen Source accessor wrappers.

Trust the existing run_native record constructors and allocator/publication
template. Adapt only selected host declarations and the authored call shape.
This module neither compiles Rust nor computes semantic expected answers.
"""
from importlib import import_module
import json

native = import_module('surface.tests.host-ordering.run_native')
CARRIER = 'Option<(u64,u64)>'
U64_MAX = 18446744073709551615

# Independently authored parameter roles from accessor-source-plan.json at
# 8151c063337ddf4ce80d449cad6d1de76431e447; never inferred from generated Rust.
SHAPES = {
    'read_order_count': ('host_order_count', 'CountRead', [('order', 'Order')]),
    'read_index_count': ('host_index_count', 'CountRead', [('index', 'Index')]),
    'read_order_path_length': ('host_order_path_length', 'CountRead', [('order', 'Order'), ('condition', 'word')]),
    'compare_names': ('host_names_equal', 'BitRead', [('order', 'Order'), ('index', 'Index'),
                                                   ('condition', 'word'), ('segment', 'word'), ('field', 'word')]),
    'read_order_desc': ('host_order_desc', 'BitRead', [('order', 'Order'), ('condition', 'word')]),
    'read_index_desc': ('host_index_desc', 'BitRead', [('index', 'Index'), ('field', 'word')]),
}
ORDER_RECORDS = '''#[derive(Clone,Debug,PartialEq,Eq)]
struct Order { conditions: Vec<Condition> }
#[derive(Clone,Debug,PartialEq,Eq)]
struct Condition { fields: Vec<String>, desc: bool }
'''
INDEX_RECORDS = '''#[derive(Clone,Debug,PartialEq,Eq)]
struct Index { fields: Vec<IndexField> }
#[derive(Clone,Debug,PartialEq,Eq)]
struct IndexField { name: String, desc: bool }
'''
ORDER_BINDING = '''    type Order = Order;
    type Condition = Condition;
    fn order_conditions<'call>(x: &'call Self::Order) -> &'call [Self::Condition] { &x.conditions }
    fn condition_fields<'call>(x: &'call Self::Condition) -> &'call [String] { &x.fields }
    fn condition_desc<'call>(x: &'call Self::Condition) -> bool { x.desc }
'''
INDEX_BINDING = '''    type Index = Index;
    type IndexField = IndexField;
    fn index_fields<'call>(x: &'call Self::Index) -> &'call [Self::IndexField] { &x.fields }
    fn indexfield_name<'call>(x: &'call Self::IndexField) -> &'call str { &x.name }
    fn indexfield_desc<'call>(x: &'call Self::IndexField) -> bool { x.desc }'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def _same(actual, expected, message):
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), message)


def _roles(wrapper):
    require(type(wrapper) is dict, 'wrapper must be an object')
    entry = wrapper.get('entry')
    require(type(entry) is str and entry in SHAPES, 'unknown accessor wrapper')
    accessor, result, roles = SHAPES[entry]
    roots = [(name, kind) for name, kind in roles if kind != 'word']
    types = ["&'call " + kind if kind != 'word' else 'u64' for _, kind in roles]
    expected = dict(entry=entry, accessor=accessor,
        api=dict(parameters=[[name, {'host': kind} if kind != 'word' else 'Count'] for name, kind in roles],
                 result=result, access={name: 'view' for name, _ in roots}),
        selected_hosts=[kind for _, root in roots for kind in
                        (['Order', 'Condition'] if root == 'Order' else ['Index', 'IndexField'])],
        rust_signature='fn(' + ', '.join(types) + ') -> ' + CARRIER)
    _same(wrapper, expected, 'wrapper differs from frozen authored call shape')
    return roles, roots, types


def _host_value(kind, value):
    # The trusted constructors check exact field sets, strings and Boolean
    # desc values; validate containers here before their shape operations.
    require(type(value) is dict, 'host root must be an object')
    key = 'conditions' if kind == 'Order' else 'fields'
    require(type(value.get(key)) is list and all(type(x) is dict for x in value[key]),
            'host children must be an array of objects')
    try:
        return native.rust_order(value) if kind == 'Order' else native.rust_index(value)
    except (RuntimeError, UnicodeError) as error:
        raise ValueError('invalid host input: ' + str(error)) from error


def _once(text, old, new):
    require(text.count(old) == 1, 'changed trusted observer template anchor')
    return text.replace(old, new, 1)


def render_observer(wrapper, rows):
    """Render one exact wrapper over input-only rows.

    Each row is {id, words, order?, index?}; include exactly the selected roots
    and scalar names. IDs must be unique; words are physical u64 values, so the
    separately frozen out-of-Count boundary remains representable. Expected
    outcomes, extra roots and generated declarations are not accepted inputs.
    """
    roles, roots, types = _roles(wrapper)
    require(type(rows) is list and bool(rows), 'observer requires a nonempty input array')
    scalar_names = {name for name, kind in roles if kind == 'word'}
    keys = {'id', 'words'} | {name for name, _ in roots}
    seen, inputs = set(), []
    for position, row in enumerate(rows):
        require(type(row) is dict and set(row) == keys, 'unknown or missing input row fields')
        identity = row['id']
        require(type(identity) is str and bool(identity) and identity not in seen, 'invalid or duplicate input ID')
        seen.add(identity)
        words = row['words']
        require(type(words) is dict and set(words) == scalar_names, 'unknown or missing scalar input')
        require(all(type(value) is int and 0 <= value <= U64_MAX for value in words.values()),
                'scalar input must be a physical u64 integer')
        values = [_host_value(kind, row[name]) if kind != 'word' else str(words[name]) + 'u64'
                  for name, kind in roles]
        value = values[0] if len(values) == 1 else '(' + ','.join(values) + ')'
        inputs.append('        ' + str(position) + ' => ' + value + ',')

    root_kinds = {kind for _, kind in roots}
    text = native.RUST_OBSERVER
    text = _once(text, ORDER_RECORDS, ORDER_RECORDS if 'Order' in root_kinds else '')
    text = _once(text, INDEX_RECORDS, INDEX_RECORDS if 'Index' in root_kinds else '')
    text = _once(text, ORDER_BINDING, ORDER_BINDING if 'Order' in root_kinds else '')
    names = [name for name, _ in roles]
    input_types = [kind if kind != 'word' else 'u64' for _, kind in roles]
    binding = names[0] if len(names) == 1 else '(' + ','.join(names) + ')'
    setup = '    let ' + binding + ' = input(selected);\n' + '\n'.join(
        '    let before_' + name + ' = ' + name + '.clone();' for name, _ in roots)
    replacements = dict(INPUT_ROWS='\n'.join(inputs), ROW_COUNT=str(len(rows)),
        INPUT_TYPE=input_types[0] if len(input_types) == 1 else '(' + ','.join(input_types) + ')',
        CARRIER=CARRIER, ARGUMENT_TYPES=', '.join(types),
        PARAMETER_DECLARATIONS=', '.join(name + ': ' + kind for (name, _), kind in zip(roles, types)),
        PARAMETER_NAMES=','.join(names), SETUP=setup,
        ARGUMENTS=','.join('std::hint::black_box(' + ('&' if kind != 'word' else '') + name + ')'
                           for name, kind in roles),
        UNCHANGED=' && '.join(name + '==before_' + name for name, _ in roots),
        INDEX_BINDING=INDEX_BINDING if 'Index' in root_kinds else '',
        PUBLISH='''    match result {
        Some((tag,value)) => publish(true,Some(tag),Some(value),counts,unchanged),
        None => publish(false,None,None,counts,unchanged),
    }''')
    for key, value in replacements.items():
        marker = '@' + key + '@'
        require(marker in text, 'missing trusted observer placeholder ' + key)
        text = text.replace(marker, value)
    require('@' not in text, 'unexpanded trusted observer placeholder')
    return text
