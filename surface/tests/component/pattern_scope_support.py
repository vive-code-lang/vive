"""Observations shared by the pattern/scope fixtures."""
from pathlib import Path

from surface.tests.native import request


def token_at(source, diagnostic):
    """Read the authored token at the position selected by the native checker."""
    site = diagnostic.token
    tokens = request('lex', path=site.source or '<source>', source=source)
    return next(token['text'] for token in tokens
                if (token['line'], token['column']) == (site.line, site.column))


def binding_names(checked, module, function):
    fields = checked.fields
    if module is not None:
        # Authored sites describe one file at a time. The enclosing program's checked
        # call graph independently identifies this helper by its qualified name.
        path = Path(fields['path']).parent / (module + '.vive')
        fields = {key: value for key, value in fields.items() if key != 'source'}
        fields['path'] = str(path)
    return {row['name'] for row in request('authoring-sites', **fields, entry=function)['bindings']}


def syntax_node_count(tree):
    """Count statements and expressions from the native parse tree."""
    pending = [declaration['body']['statements'] for declaration in tree['declarations']
               if declaration['kind'] == 'function' and declaration['body']['kind'] == 'statements']
    count = 0
    while pending:
        value = pending.pop()
        if isinstance(value, list):
            pending.extend(value)
        elif isinstance(value, dict):
            if 'site' in value or {'tag', 'names', 'body'} <= value.keys():
                count += 1
            pending.extend(value.values())
    return count
