# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Internal scalar return-payload preview; no draft is parsed or published."""
import argparse
from contextlib import nullcontext
import json
from pathlib import Path
import subprocess
import sys

from surface.tools import edit, provider_snapshot, resource_edit
from surface.tools.authored_source import SourceLines
from surface.tools.core_interface import CoreSourceRejected, provider_engine, query_batch
from surface.tools.native_frontend import Diagnostic, Site, request


def _payload_range(source, tokens, line, column, body_start, body_end):
    # The caller already chose a checked return. Lex only that captured source;
    # comments or a later identical spelling cannot change the token identity.
    index = next((i for i, token in enumerate(tokens)
                  if (token['line'], token['column']) == (line, column)
                  and token['text'] in ('return', '=>')), None)
    if index is None:
        raise edit.EditError('E_DRAFT_FOCUS', 'select an authored return or expression-body arrow')
    stack = []
    openings = {'(': ')', '[': ']'}
    for finish in range(index + 1, len(tokens)):
        token = tokens[finish]['text']
        if token == ';' and not stack and finish > index + 1:
            lines = SourceLines(source)
            first, last = Site(**tokens[index + 1]), Site(**tokens[finish - 1])
            start, end = lines.offsets((first, last))
            if body_start < start < end < body_end:
                return start, end, lines.offset(Site(**tokens[finish]))
            break
        if token in openings:
            stack.append(openings[token])
        elif token in (')', ']'):
            if not stack or stack.pop() != token:
                break
        elif token in ('{', '}', ';', '<eof>'):
            break
    raise edit.EditError('E_DRAFT_FOCUS', 'select a scalar return payload without nested statement syntax')


def _preview(path, entry, line, column, *, provider, lake, expected, payload=None):
    graph, _, span = resource_edit._prepare_inspection(path, entry)
    engine = provider_engine(None, lake)
    with (nullcontext() if provider is None else query_batch(engine=engine)) as batch:
        query = dict(lake=lake, engine=engine, batch=batch)
        captured = None if provider is None else provider_snapshot.capture(provider, **query)
        draft = _draft(graph, span, entry, line, column, captured=captured, expected=expected, payload=payload)
        if captured is not None:
            captured.require_current(**query)
        if not graph.unchanged():
            raise edit.EditError('E_STALE', 'Surface source changed during preview')
        return draft


def _draft(graph, span, entry, line, column, *, captured, expected, payload):
    root = graph.root
    body_start, body_end = span
    if captured is None:
        revision = edit.source_revision(graph, root)
        scope = edit.revision_scope(root).get('revision_scope', 'entry-source')
    else:
        revision = resource_edit.bound_revision(graph, root, captured)
        scope = 'surface-source-graph-and-core-provider-closure'
    if expected is not None and revision != expected:
        raise edit.EditError('E_STALE', 'source or provider changed; inspect again')

    index = graph.authoring_request('authoring-sites', entry, captured, sourceName=root.path.name)
    head = root.functions[entry].body_span[0]
    # A conditional expression lowers to a branch at the authored arrow.
    inline = (head.text, head.line, head.column) == ('=>', line, column)
    selected = [row for row in index['statements']
                if row['function']['file'] == root.path.name and row['function']['name'] == entry
                and (inline or row['kind'] == 'return')
                and row['head_span'][:2] == [line, column]]
    if len(selected) != 1:
        raise edit.EditError('E_DRAFT_FOCUS', 'select an exact checked return in the requested root function')
    site = selected[0]
    nominal = site['return_contract']
    bounds = site['domains'].get(nominal) if isinstance(nominal, str) else None
    if nominal != 'Bool' and bounds is None:
        raise edit.EditError('E_DRAFT_TYPE', 'preview supports only Bool and declared numeric results')
    tokens = request('lex', path=str(graph.entry), source=root.text)
    start, end, delimiter = _payload_range(root.text, tokens, line, column, body_start, body_end)
    candidate = None
    if payload is not None:
        source = root.text[:start] + payload + root.text[end:]
        delta = len(payload) - (end - start)
        tokens = request('lex', path=str(graph.entry), source=source)
        first, last, stop = _payload_range(source, tokens, line, column, body_start, body_end + delta)
        if not (start <= first < last <= start + len(payload)) or stop != delimiter + delta:
            raise edit.EditError('E_DRAFT_FOCUS', 'payload must preserve the authored return terminator')
        candidate = source[body_start:body_end + delta]

    result = dict(status='incomplete', entry=entry, revision=revision, revision_scope=scope,
                  focus=dict(head=[line, column], offsets=[start, end], units='unicode-codepoints',
                             original=root.text[start:end]),
                  obligation=dict(kind='fill-scalar-return', nominal=nominal, bounds=bounds),
                  core_admission='not-run')
    if candidate is not None:
        result.update(status='candidate', body=candidate)
    return result


def preview(path, entry, line, column, *, provider=None, lake=None, expected=None):
    """Observe one authored return on the original checked, revision-bound graph."""
    return _preview(path, entry, line, column, provider=provider, lake=lake, expected=expected)


def splice(path, entry, line, column, payload, *, expected, provider=None, lake=None):
    """Compose an unvalidated body for the ordinary writer without publishing it."""
    if expected is None:
        raise edit.EditError('E_DRAFT_REVISION', 'a payload candidate requires its preview revision')
    return _preview(path, entry, line, column, provider=provider, lake=lake, expected=expected,
                    payload=payload)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--entry', required=True)
    parser.add_argument('--line', type=int, required=True, help='one-based line of return or the expression-body arrow')
    parser.add_argument('--column', type=int, required=True, help='one-based Unicode character column')
    parser.add_argument('--expect', help='optional exact revision from the ordinary inspection route')
    parser.add_argument('--payload', help='compose an unchecked body at the selected site; requires --expect')
    parser.add_argument('--core-library', type=Path)
    parser.add_argument('--lake')
    opts = parser.parse_args(argv)
    try:
        options = dict(provider=opts.core_library, lake=opts.lake, expected=opts.expect)
        location = (opts.source, opts.entry, opts.line, opts.column)
        result = (preview(*location, **options) if opts.payload is None
                  else splice(*location, opts.payload, **options))
    except edit.EditError as error:
        print(json.dumps(dict(status='rejected', code=error.code, message=str(error))), file=sys.stderr)
        return 2
    except (Diagnostic, CoreSourceRejected) as error:
        print(json.dumps(dict(status='rejected', diagnostic=error.record())), file=sys.stderr)
        return 2
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired) as error:
        print(json.dumps(dict(status='tool-error', message=str(error))), file=sys.stderr)
        return 3
    print(json.dumps(result, ensure_ascii=False))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
