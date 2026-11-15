"""Bounded discovery of exact copyable outcome and record contracts before body checking.

This pass supplies missing private input facts; the ordinary semantic checker
still checks every use, constructor, conflict and ownership obligation.
"""
from .model import HostType, OutcomeType, RecordType, ResultType, Type, fail, unify


def infer_outcome_inputs(checked):
    parameters = [kind for fn in checked.functions.values() for kind in fn.parameter_types]
    if all(kind.root().name is not None for kind in parameters):
        return

    subscribers = {}
    changed = set()
    schema_names, record_fields = None, {}

    def schemas():
        nonlocal schema_names
        if schema_names is None:
            schema_names = {row['name']: row for row in checked.host_schemas}
        return schema_names

    def field_type(record, name):
        # Retain the immutable record with its identity-keyed table. Neither
        # evolving Type facts nor lookups from another invocation are cached.
        key = id(record)
        if key not in record_fields:
            record_fields[key] = (record, dict(record.fields))
        return record_fields[key][1].get(name)

    def closed(kind):
        return isinstance(kind, RecordType) or (isinstance(kind, OutcomeType) and not checked.owns(kind))

    def learn(target, kind, token):
        previous = target.root().name
        if ((previous is None and closed(kind)) or
                (isinstance(target.root().name, RecordType) and isinstance(kind, RecordType))):
            unify(target, Type(kind), token)
            if previous is None:
                changed.update(subscribers.get(target, ()))

    def annotation(kind):
        return checked.records.get(kind, checked.sums.get(kind, kind)) if isinstance(kind, str) else kind

    def lookup(scopes, name):
        return next((scope[name] for scope in reversed(scopes) if name in scope), Type())

    def expression(node, scopes, expected=None, *, defer_untyped_tag=True, depth=0):
        if depth > 64:
            fail('S_LIMIT', 'outcome inference expression depth exceeds 64', node.token)
        expected = annotation(expected)
        if node.kind == 'name':
            kind = lookup(scopes, node.value)
            learn(kind, expected, node.token)
            return kind
        if node.kind == 'field':
            # Resolve only a complete Bool leaf. Intermediate host references
            # never become inferred Source values or helper entry contracts.
            base, count = node, 0
            while base.kind in ('field', 'host_index'):
                count += 1
                if depth + count > 64:
                    fail('S_LIMIT', 'host field path exceeds semantic expression depth 64', node.token)
                base = base.children[0]
            root = lookup(scopes, base.value).root().name if base.kind == 'name' else None
            if isinstance(root, HostType):
                fields, cursor = [], node
                while cursor.kind in ('field', 'host_index'):
                    fields.append(cursor); cursor = cursor.children[0]
                schema_index = schemas()
                ty = {'kind': 'host-record', 'name': root.name}
                for offset, item in enumerate(reversed(fields)):
                    if item.kind == 'host_index':
                        expression(item.children[1], scopes, defer_untyped_tag=False,
                                   depth=depth + count - offset)
                        ty = ty.get('element', {}) if ty.get('kind') == 'host-slice' else {}
                    elif ty.get('kind') == 'host-slice' and item.value == 'len':
                        ty = {'kind': 'word'}
                    else:
                        schema = schema_index.get(ty.get('name')) if ty.get('kind') == 'host-record' else None
                        field = next((row for row in schema['fields'] if row['name'] == item.value), None) if schema else None
                        ty = field['type'] if field is not None else {}
                return Type('Bool' if ty == {'kind': 'bool'} else None)
            record = annotation(expression(node.children[0], scopes, depth=depth + 1).root().name)
            return Type(annotation(field_type(record, node.value)) if isinstance(record, RecordType) else None)
        if node.kind == 'call':
            if isinstance(expected, OutcomeType) and expected.payloads(node.constructor_name) is not None:
                for arg, kind in zip(node.children, expected.payloads(node.constructor_name)):
                    expression(arg, scopes, kind, depth=depth + 1)
                return Type(expected)
            if node.value in checked.records:
                record = checked.records[node.value]
                for arg, (_, kind) in zip(node.children, record.fields):
                    expression(arg, scopes, kind, depth=depth + 1)
                return Type(record)
            if node.value in checked.domains:
                for arg in node.children: expression(arg, scopes, defer_untyped_tag=False, depth=depth + 1)
                return Type(node.value)
            # An unresolved constructor/function collision needs a determined
            # context; choosing the function here could invent a nominal type.
            if expected is None and defer_untyped_tag and node.constructor_name in checked.constructor_names:
                return Type()
            fn = checked.functions.get(node.value)
            if fn is not None:
                for arg, formal in zip(node.children, fn.parameter_types):
                    subscribers.setdefault(formal, set()).add(current)
                    actual = expression(arg, scopes, formal.root().name, depth=depth + 1)
                    learn(formal, actual.root().name, arg.token)
                    learn(actual, formal.root().name, arg.token)
                return Type(fn.result)
            return Type()
        if node.kind == 'propagate':
            kind = expression(node.children[0], scopes, defer_untyped_tag=False, depth=depth + 1).root().name
            return Type(annotation(kind.ok) if isinstance(kind, ResultType) else None)
        for child in node.children:
            # Arithmetic, comparisons and boolean operators require scalar
            # operands, not an unresolved contextual outcome constructor.
            expression(child, scopes, defer_untyped_tag=False, depth=depth + 1)
        return Type('Bool' if node.kind in ('bool', 'not') or
                    (node.kind == 'binary' and node.value in ('==','!=','<','<=','>','>=','&&','||')) else None)

    def block(statements, scopes, result, nested=True):
        if nested: scopes = scopes + [{}]
        for node in statements:
            if node.kind == 'record_bind':
                kind = expression(node.children[0], scopes, defer_untyped_tag=False).root().name
                fields = kind.fields if isinstance(kind, RecordType) else ()
                for token, (_, field) in zip(node.value, fields):
                    if token.text != '_':
                        scopes[-1][token.text] = Type(annotation(field))
            elif node.kind == 'bind':
                kind = annotation(node.value)
                # With no annotation, the ordinary checker uses a known callee's
                # declared result. This is a definite value context even when
                # that result is another named sum. Unknown call arguments above
                # still defer tag/function choices until their contract is known.
                actual = expression(node.children[0], scopes, kind, defer_untyped_tag=False)
                scopes[-1][node.token.text] = Type(kind) if kind is not None else actual
            elif node.kind == 'field_assign':
                record = lookup(scopes, node.token.text).root().name
                kind = field_type(record, node.value.text) if isinstance(record, RecordType) else None
                # Replacing a field never invents the root's entry contract.
                expression(node.children[0], scopes, annotation(kind), defer_untyped_tag=False)
            elif node.kind == 'assign':
                target = lookup(scopes, node.token.text)
                # A replacement does not establish an unannotated input's
                # entry contract. Calls, annotations and returns supply that.
                # Even an unresolved numeric target has a definite replacement
                # expression. Resolve its calls without learning a new entry
                # contract for the target from the replacement.
                expression(node.children[0], scopes, target.root().name, defer_untyped_tag=False)
            elif node.kind == 'return':
                expression(node.children[0], scopes, result)
            elif node.kind == 'if':
                condition, yes, no = node.children
                expression(condition, scopes, 'Bool')
                block(yes, scopes, result); block(no, scopes, result)
            elif node.kind == 'while':
                expression(node.children[0], scopes, 'Bool')
                block(node.children[1], scopes, result)
            elif node.kind == 'for':
                # Resolve the endpoint before introducing its lexical index.
                # Both share constraints; this pass still learns outcomes only.
                bound = expression(node.children[0], scopes, defer_untyped_tag=False)
                block(node.children[1], scopes + [{node.value.text: bound}],
                      result, nested=False)
            elif node.kind == 'pattern_bind':
                kind = expression(node.children[0], scopes, defer_untyped_tag=False).root().name
                # RHS and else see the old lexical environment. The pattern
                # cannot invent an outcome contract from its alternative name.
                block(node.children[1], scopes, result)
                fields = kind.payloads(node.token.text) if isinstance(kind, OutcomeType) else None
                scopes[-1].update({token.text: Type(annotation(field)) for token, field in zip(node.value, fields or ())
                                   if token.text != '_'})
            elif node.kind == 'match':
                kind = expression(node.children[0], scopes, defer_untyped_tag=False).root().name
                for arm in node.value:
                    fields = kind.payloads(arm.token.text) if isinstance(kind, OutcomeType) else None
                    local = {token.text:Type(annotation(field)) for token, field in zip(arm.value, fields or ())
                             if token.text != '_'}
                    block(arm.children, scopes + [local], result, nested=False)

    # Only unresolved input contracts can change, and each changes once to one
    # exact closed type. Fixed-point discovery is capped independently of source size.
    functions = [fn for fn in checked.functions.values() if fn.body is not None]
    for current, fn in enumerate(functions):
        for formal in fn.parameter_types:
            subscribers.setdefault(formal, set()).add(current)
    pending = range(len(functions))
    for _ in range(64):
        changed.clear()
        for current in pending:
            fn = functions[current]
            scope = {token.text:kind for (token, _), kind in zip(fn.params, fn.parameter_types)}
            block(fn.body, [scope], fn.result, nested=False)
        if not changed or all(kind.root().name is not None for kind in parameters):
            return
        pending = sorted(changed)
    fail('S_LIMIT', 'private outcome inference exceeds 64 passes; add annotations',
         next(iter(checked.functions.values())).token)
