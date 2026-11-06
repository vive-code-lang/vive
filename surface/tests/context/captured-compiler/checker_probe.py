"""Captured test adapter: synthetic declarations, no query or public basis.

The qualification captures this file as surface.tools.captured_probe. The
served logical member path is distinct from this fixture's Git source path.
"""
from pathlib import Path
from surface.compiler.authored_sites import AuthoredIndexError, index_authored
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.custody_facts import CustodyUnavailable, collect_entry
from surface.compiler.declarations import validate_interface
from surface.compiler.model import Diagnostic, Token
from surface.compiler.modules import Graph


def run(request):
    if request.get('provider_kind') != 'synthetic-source-only-test-input':
        raise ValueError('no checked provider query is available in this adapter')
    library = CoreLibrary.for_source(request['provider'],
        validate_interface(request['interface']), output_directory=request['anchor'])
    graph = Graph(request['entry'])
    try:
        entry = graph.read(graph.entry, Token('', 1, 1, graph.entry.name))
        checked = graph.check(entry, library)
    except Diagnostic as error:
        return dict(status='source-rejected', code=error.code)
    try:
        index = index_authored(entry.text, checked, source_name=str(Path(request['entry']).resolve()))
        selection = request['selection']
        site = index.select(selection['function'], selection['function_span'],
                            selection['statement'], selection['head_span'])
        facts = collect_entry(checked, index, site, **request.get('limits', {}))
        if not graph.unchanged():
            return dict(status='unavailable', reason='source-changed')
    except (AuthoredIndexError, CustodyUnavailable) as error:
        return dict(status='unavailable', reason=error.reason)
    return dict(status='collected-internal-source-only',
                provider_metadata='synthetic-source-only-test-input',
                query='not-run', facts=facts)
