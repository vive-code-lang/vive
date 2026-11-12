#!/usr/bin/env python3
"""Read-only, source-bound function context for the development Surface profile."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from surface.compiler.frontend import Diagnostic, Node, OutcomeType, SumType, PROFILE
from surface.compiler.model import HostCaptureType, HostType, RecordType
from surface.compiler.core_interface import CoreSourceRejected
from surface.compiler.json_wire import encode
from surface.tools.edit import EditError, body_span, read_source, source_graph, source_revision, revision_scope, span_offsets


def nodes(value):
    if isinstance(value, Node):
        yield value
        yield from nodes(value.children)
        # Match arms live in value, not children. Scalar values are ignored.
        yield from nodes(value.value)
    elif isinstance(value, list):
        for item in value:
            yield from nodes(item)


def _describe(checked, entry, expand=(), dependencies=False):
    """Close types/signatures, not behavior or flow-sensitive resource duties."""
    bodies = {entry, *expand}
    if hasattr(checked, 'operation_unit_names'):
        records = {}
        for name in sorted(bodies):
            if name not in checked.operation_unit_names:
                raise EditError('E_ENTRY', f'operation unit does not exist: {name}')
            record = dict(checked.operation_contract(name), body='static private Core forwarding')
            if hasattr(checked, 'operation_body_units'):
                fn = checked.functions[name]
                declaration = fn.lexical if fn.lexical is not None else fn.forwarding
                lines = [0, *[i+1 for i, char in enumerate(checked.source) if char == '\n']]
                start = lines[declaration.start.line-1] + declaration.start.column-1
                end = lines[declaration.end.line-1] + declaration.end.column
                record.update(body='private operation continuations', declaration=checked.source[start:end])
                if fn.lexical is not None:
                    record['body'] = 'private lexical operation continuations'
                    record['locations'] = checked.operation_body_units[name].locations()
            records[name] = record
        return dict(module=checked.module, entry=entry, functions=records, callers=[],
            omitted_functions=len(checked.functions)-len(records),
            boundaries=dict(signatures='complete ordinary exit roles, not behavior summaries',
                custody='exact declared anchors and branch roles; no runtime event authentication',
                core_admission='not-run', revision='source bytes only; compiler and libraries unbound'))
    for name in sorted(bodies):
        fn = checked.functions.get(name)
        if fn is None:
            raise EditError('E_ENTRY', f'function does not exist: {name}')
        if fn.body is None:
            raise EditError('E_ENTRY', f'binding declaration has no Surface body: {name}')
    if dependencies:
        pending = list(bodies)
        while pending:
            for name in checked.calls[pending.pop()]:
                if name not in bodies and checked.functions[name].body is not None:
                    bodies.add(name)
                    pending.append(name)
    functions = set(bodies)
    for name in bodies:
        functions.update(checked.calls[name])
    types, domains, sums, resources, products = set(), {}, {}, {}, {}

    def use(kind):
        pending_types = [kind]
        while pending_types:
            kind = pending_types.pop()
            if kind is None or kind in types:
                continue
            types.add(kind)
            if isinstance(kind, HostCaptureType):
                pending_types.append(HostType(kind.root))
            elif isinstance(kind, RecordType):
                products[kind.name] = [[name, field] for name, field in kind.fields]
                pending_types.extend(field for _, field in reversed(kind.fields))
            elif isinstance(kind, str) and kind in checked.records:
                pending_types.append(checked.records[kind])
            elif isinstance(kind, OutcomeType):
                if isinstance(kind, SumType):
                    sums[kind.name] = [[tag, list(fields)] for tag, fields in kind.variants()]
                for _, fields in kind.variants():
                    pending_types.extend(fields)
            elif kind in checked.domains:
                domains[kind] = list(checked.domains[kind])
            elif kind in checked.resources:
                terminal = checked.resources[kind]
                if terminal is None:
                    resources[kind] = {'trap_finalizer': None,
                        'role': 'pending duty' if kind in checked.pending_resources else 'retained view'}
                    if kind in checked.pending_resources:
                        resources[kind]['view_contract'] = checked.pending_roots[kind]
                        pending_types.append(checked.pending_roots[kind])
                    continue
                finalizer = terminal.text
                resources[kind] = {'trap_finalizer': finalizer}
                functions.add(finalizer)

    for name in bodies:
        fn = checked.functions[name]
        for binding in fn.bindings:
            use(binding.type.root().name)
        for node in nodes(fn.body):
            use(node.type.root().name)
    pending = functions.copy(); seen = set(); records = {}
    while pending:
        name = min(pending); pending.remove(name); seen.add(name)
        fn = checked.functions[name]
        use(fn.result)
        parameters = []
        for (token, _), kind in zip(fn.params, fn.parameter_types):
            kind = kind.root().name; use(kind)
            parameter = [token.text, kind.api() if isinstance(kind, HostType) else str(kind)]
            if token.text in fn.modes:
                parameter.append(fn.modes[token.text])
            parameters.append(parameter)
        record = dict(parameters=parameters, result=str(fn.result), public=fn.public)
        source = checked.source
        if hasattr(checked, 'function_sources'):
            record['source'] = checked.function_sources[name]
            record['module_public'] = checked.module_public[name]
            source = checked.module_sources[record['source']]
        if fn.body is None:
            record['body'] = 'Core binding'
            if fn.projection_origin is not None:
                record['binding_origin'] = dict(fn.projection_origin)
            if fn.core_target is not None:
                target = fn.core_target
                record['core_target'] = target.token.text + (
                    '[' + ','.join(target.arguments) + ']' if target.arguments else '')
        elif name in bodies:
            if fn.forwarding is not None:
                declaration = fn.forwarding
                lines = [0, *[i+1 for i,char in enumerate(source) if char == '\n']]
                start = lines[declaration.start.line-1] + declaration.start.column-1
                end = lines[declaration.end.line-1] + declaration.end.column
                record['body'] = 'static forwarding declaration'
                record['declaration'] = source[start:end]
                record['bound_literals'] = [[formal.text,value.value]
                                            for formal,value in declaration.bindings]
            else:
                if fn.body_span is not None:
                    start, end = span_offsets(source, fn.body_span)
                else:
                    start, end = body_span(source, fn.token.text,
                        experimental_failure_scopes=hasattr(checked, 'failure_scope_report'))
                record['body'] = source[start:end]
            record['calls'] = sorted(checked.calls[name])
        else:
            record['body'] = 'omitted; use --expand ' + name
        records[name] = record
        pending.update(functions - seen)
    result = dict(module=checked.module, entry=entry,
        domains=dict(sorted(domains.items())), sums=dict(sorted(sums.items())),
        resources=dict(sorted(resources.items())), functions=dict(sorted(records.items())),
        callers=sorted(name for name, calls in checked.calls.items() if entry in calls),
        omitted_functions=len(checked.functions.keys() - functions),
        boundaries=dict(signatures='not behavior summaries', custody='no flow-sensitive obligation map',
                        core_admission='not-run', revision='source bytes only; compiler and libraries unbound'))
    if products:
        result['records'] = dict(sorted(products.items()))
    hosts = [kind.name for kind in types if isinstance(kind, HostType)]
    if hosts:
        from surface.compiler.host_schemas import build_host_schemas
        result['hosts'] = build_host_schemas(checked.library.provider.interface, hosts)
    return result


def describe(checked, entry, expand=(), dependencies=False):
    """Return lossless public JSON after closing internal semantic types."""
    return encode(_describe(checked, entry, expand, dependencies))


def serialized(value):
    return json.dumps(encode(value), separators=(',', ':'), ensure_ascii=False)


def inspect(path, entry, expand=(), library=None, dependencies=False, output_format='structured', *,
            experimental_lexical=False, experimental_failure_scopes=False):
    if output_format not in ('structured', 'source', 'auto'):
        raise EditError('E_ARGUMENT', 'context format must be structured, source or auto')
    data, _ = read_source(path)
    graph, root = source_graph(path, data, experimental_lexical=experimental_lexical,
                               experimental_failure_scopes=experimental_failure_scopes)
    checked = graph.check(root, library)
    description = describe(checked, entry, expand, dependencies)
    result = dict(profile=checked.interface_profile((checked.functions[entry],)),
                  revision=source_revision(graph, root), validation='surface-check-passed',
                  **revision_scope(root), **description)
    if hasattr(checked, 'failure_scope_report'):
        result.update({key: checked.failure_scope_report[key]
                       for key in ('experimental', 'public_admission')})
    if root.parser.imports:
        result['boundaries']['revision'] = 'complete module source graph; compiler and libraries unbound'
    if output_format == 'structured':
        return result
    # Build both replies from the same checked snapshot. Validate selections even
    # when returning every source file; a size fallback cannot conceal an error.
    source = {key: result[key] for key in ('profile', 'revision', 'validation', 'module', 'entry', 'boundaries')}
    source.update(format='source', files=graph.source_files(), **revision_scope(root))
    if checked.host_schemas:
        # Full-source replies advertise every declaration, including functions
        # omitted from the selected structured context. Their host schema is
        # provider metadata and cannot be recovered from the Source files.
        source['hosts'] = checked.host_schemas
    if hasattr(checked, 'failure_scope_report'):
        source.update({key: checked.failure_scope_report[key]
                       for key in ('experimental', 'public_admission')})
    if hasattr(checked, 'operation_unit_names'):
        # Every alias visible in a full-source reply needs its owning contract,
        # even when the selected structured reply would omit that declaration.
        source['operation_contracts'] = describe(checked, entry, checked.operation_unit_names)['functions']
        source['omitted_functions'] = 0
    if output_format == 'source':
        return source
    # No tokenizer dependency in the tool. UTF-8 length is only a transport-size
    # heuristic; token counts and agent outcomes require separate measurement.
    return source if len(serialized(source).encode('utf-8')) < len(serialized(result).encode('utf-8')) else result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--entry', required=True)
    parser.add_argument('--expand', action='append', default=[], help='also include this function body')
    parser.add_argument('--dependencies', action='store_true', help='include reachable Surface callee bodies in one reply')
    parser.add_argument('--format', choices=('structured', 'source', 'auto'), default='structured',
                        help='source returns all checked files; auto chooses the shorter UTF-8 reply')
    parser.add_argument('--core-library', type=Path)
    parser.add_argument('--lake')
    parser.add_argument('--core-query', choices=('interpreted', 'compiled'),
                        help='select the checked declaration engine; default: interpreted')
    args = parser.parse_args(argv)
    try:
        if args.lake and not args.core_library:
            raise EditError('E_ARGUMENT', '--lake requires --core-library')
        if args.core_query and not args.core_library:
            raise EditError('E_ARGUMENT', '--core-query requires --core-library')
        library = None
        if args.core_library:
            from surface.compiler.core_interface import query
            from surface.compiler.core_calls import CoreLibrary
            library = CoreLibrary.for_source(args.core_library, query(args.core_library, lake=args.lake,
                                                          engine=args.core_query or 'interpreted'))
        result = inspect(args.source, args.entry, args.expand, library, args.dependencies, args.format)
        print(serialized(result))
        return 0
    except (Diagnostic, CoreSourceRejected) as error:
        result = dict(status='rejected', diagnostic=error.record())
    except EditError as error:
        result = dict(status='rejected', code=error.code, message=str(error))
    except (OSError, UnicodeError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        result = dict(status='tool-error', message=str(error))
    print(json.dumps(encode(result), separators=(',', ':')), file=sys.stderr)
    return 2


if __name__ == '__main__':
    raise SystemExit(main())
