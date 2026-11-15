"""One scoped scalar child and foreground call; no general observation values."""
from dataclasses import dataclass

from .model import Binding, OutcomeType, RecordType, ResultType, Type, fail, unify
from .pattern_bindings import nodes
from . import task_bytes
from .readonly_views import is_word_span_type


@dataclass(frozen=True)
class ScalarTask:
    """scalar_task.children = [foreground call, child call, checked tail list]."""
    scope: object
    observation: object
    foreground: Binding
    background: Binding
    error_kind: str


_SCALAR_NODES = frozenset({'bind', 'assign', 'return', 'if', 'while', 'for',
    'break', 'continue', 'call', 'convert', 'int', 'bool', 'name', 'binary',
    'neg', 'not', 'shift_count'})


def _scalar(checked, kind):
    return isinstance(kind, str) and (kind == 'Bool' or kind in checked.domains)


_RECORD_NODES = frozenset({'record', 'field', 'field_assign', 'record_bind'})


def _task_value(checked, kind):
    if isinstance(kind, str) and kind in checked.records:
        kind = checked.records[kind]
    if isinstance(kind, RecordType):
        return (checked.records.get(kind.name) == kind and bool(kind.leaf_types) and
                all(_scalar(checked, leaf) for leaf in kind.leaf_types))
    return _scalar(checked, kind) or (isinstance(kind, OutcomeType) and
        kind not in getattr(checked, 'variant_types', {}) and
        all(_task_value(checked, field) for _, fields in kind.variants() for field in fields))


def _control(checked, body, roots, *, results=False, matching=False, fn):
    allowed = _SCALAR_NODES | _RECORD_NODES | {'result'}
    if results or matching:
        allowed |= {'match', 'arm'}
    if results:
        allowed |= {'propagate'}
    hidden = set()
    for item in nodes(body):
        if id(item) in hidden:
            continue
        projection = task_bytes.projection(checked, fn, item)
        if projection is not None:
            hidden.update(projection)
            continue
        if item.kind not in allowed:
            fail('S_UNSUPPORTED', 'task control requires closed copyable value operations', item.token)
        if item.kind == 'field':
            receiver = item.children[0].type.root().name
            if not isinstance(receiver, RecordType) or not _task_value(checked, receiver):
                fail('S_UNSUPPORTED', 'task fields require a closed copyable record value', item.token)
        if item.kind == 'match' and not _task_value(checked, item.children[0].type.root().name):
            fail('S_UNSUPPORTED', 'task matching requires a scalar-payload outcome', item.token)
        if item.kind == 'call':
            if item.value not in checked.functions:
                fail('S_UNSUPPORTED', 'task control cannot reach a provider', item.token)
            roots.add(item.value)
        if item.kind in ('bind', 'assign', 'field_assign') and not _task_value(checked, item.binding.type.root().name):
            fail('S_UNSUPPORTED', 'task binding has an unsupported value contract', item.token)


def _call(checked, value, scopes, observation):
    if value.kind != 'call' or value.value not in checked.functions:
        fail('S_UNSUPPORTED', 'task computation requires one closed Source call', value.token)
    fn = checked.functions[value.value]
    if fn.module_only or fn.body is None or not task_bytes.signature(checked, fn):
        fail('S_UNSUPPORTED', 'task computation requires a closed Source value helper', value.token)
    for actual in value.children:
        if actual.kind not in ('name', 'int', 'bool') or actual.value == observation:
            fail('S_UNSUPPORTED', 'task actuals require scalar names or literals', actual.token)
    if isinstance(fn.result, OutcomeType):
        checked.result_value(value, scopes)
    else:
        checked.expression(value, scopes)
    for actual in value.children:
        if not _task_value(checked, actual.type.root().name) and not task_bytes.actual(checked, checked.current, actual):
            fail('S_UNSUPPORTED', 'task calls require scalar inputs, copyable values or the incoming readonly Bytes root', actual.token)
    roots = getattr(checked, '_scalar_task_roots', set())
    roots.add(fn.name); checked._scalar_task_roots = roots
    return value


def check(checked, node, scopes, loop_depth):
    """Return None for another statement, otherwise the scope's terminal flag."""
    if node.kind != 'task_scope':
        return None
    if loop_depth or len(scopes) != 1 or checked.current.name in getattr(checked, '_scalar_task_functions', ()):
        fail('S_SCOPE', 'one top-level task scope outside loops is selected per function', node.token)
    if checked.current.body[-1] is not node:
        fail('S_SCOPE', 'scalar task scope must end the function body', node.token)
    result = checked.current.result
    if (not isinstance(result, ResultType) or not _scalar(checked, result.ok) or
            not isinstance(result.err, str) or checked.domains.get(result.err) != (0, 0)):
        fail('S_TYPE', 'task scope requires scalar Result with a singleton-zero error domain', node.token)
    body = node.children
    if len(body) < 4 or any(n.kind != 'bind' for n in body[:3]):
        fail('S_SCOPE', 'task scope requires spawn, foreground, await and terminal tail', node.token)
    publication, foreground, background = body[:3]
    wrapped, call, awaited = (n.children[0] for n in body[:3])
    if (publication.value is not None or wrapped.kind != 'propagate' or
            len(wrapped.children) != 1 or wrapped.children[0].kind != 'task_spawn'):
        fail('S_SCOPE', 'task observation requires complete spawn-success binding', publication.token)
    spawn = wrapped.children[0]
    if (spawn.value.text != node.value.text or len(spawn.children) != 1 or
            spawn.children[0].kind != 'return' or len(spawn.children[0].children) != 1):
        fail('S_SCOPE', 'spawn must name this scope and return one Source call', spawn.token)
    if (awaited.kind != 'task_await' or len(awaited.children) != 1 or
            awaited.children[0].kind != 'name' or awaited.children[0].value != publication.token.text):
        fail('S_SCOPE', 'task scope requires one immediate await of its child observation', background.token)
    names = [n.token.text for n in body[:3]]
    if len(set(names)) != 3:
        fail('S_DUPLICATE', 'task observation and scalar results require distinct fresh names', node.token)
    tail = body[3:]
    # Await has settled the child. Ordinary statement checking below owns the
    # branch/loop scopes and proves that every function path returns.
    for item in nodes(tail):
        if item.kind in ('task_scope', 'task_spawn', 'task_await') or (item.kind == 'name' and item.value == names[0]):
            fail('S_SCOPE', 'task observation cannot escape or be awaited again', item.token)
    # Source capture checking order is child first, foreground second. No body
    # expression is evaluated here or hoisted out of either computation.
    child = _call(checked, spawn.children[0].children[0], scopes, names[0])
    call = _call(checked, call, scopes, names[0])
    local, bindings = {}, []
    for statement, computation in ((foreground, call), (background, child)):
        kind = checked.named_type(statement.value, statement.token) if statement.value else Type()
        binding = Binding(statement.token.text, statement.token, kind)
        unify(binding.type, computation.type, statement.token)
        local[binding.name] = binding; bindings.append(binding)
        statement.binding = binding; checked.current.bindings.append(binding)
    terminal = checked.statements(tail, scopes + [local], loop_depth, reuse_scope=True)
    if not terminal:
        fail('S_RETURN', 'task scope must return after awaiting its child', node.token)
    checked.current.intrinsic_effects = set(getattr(checked.current, 'intrinsic_effects', ())) | {'spawn'}
    selected = getattr(checked, '_scalar_task_functions', set())
    selected.add(checked.current.name); checked._scalar_task_functions = selected
    node.kind = 'scalar_task'
    node.value = ScalarTask(node.value, publication.token, *bindings, result.err)
    node.children = [call, child, tail]
    return True


def validate(checked):
    """Run after body/inference/effect checking; purity is a closed graph fact."""
    roots = set(getattr(checked, '_scalar_task_roots', ()))
    for fn in checked.functions.values():
        for scope in nodes(fn.body):
            if scope.kind != 'scalar_task':
                continue
            for call in scope.children[:2]:
                if not _task_value(checked, call.type.root().name) or any(
                        not _task_value(checked, arg.type.root().name) and not task_bytes.actual(checked, fn, arg)
                        for arg in call.children):
                    fail('S_UNSUPPORTED', 'task calls require scalar inputs and scalar-leaf outputs', call.token)
            spans = [[arg.binding for arg in call.children
                      if is_word_span_type(checked, arg.type.root().name)]
                     for call in scope.children[:2]]
            if any(spans) and (any(len(values) != 1 for values in spans) or spans[0][0] is not spans[1][0]):
                fail('S_UNSUPPORTED', 'word task readers require the same incoming root in both computations', scope.token)
            prelude = fn.body[:fn.body.index(scope)]
            for item in nodes(prelude):
                if item.kind == 'return':
                    fail('S_SCOPE', 'scalar task prelude cannot return before its terminal scope', item.token)
            _control(checked, prelude, roots, matching=True, fn=fn)
            _control(checked, scope.children[2], roots, results=True, fn=fn)
    seen = set()
    while roots:
        name = roots.pop()
        if name in seen:
            continue
        seen.add(name); fn = checked.functions[name]
        if (fn.module_only or fn.body is None or not task_bytes.signature(checked, fn) or
                getattr(fn, 'declared_effects', ()) or getattr(fn, 'intrinsic_effects', ()) or
                getattr(checked, 'required_effects', {}).get(name) or
                not _task_value(checked, fn.result) or
                any(not _task_value(checked, value.type.root().name) and
                    not task_bytes.incoming(checked, fn, value) for value in fn.bindings)):
            fail('S_UNSUPPORTED', 'task worker closure requires effect-free scalar Source helpers', fn.token)
        _control(checked, fn.body, roots, results=True, fn=fn)
