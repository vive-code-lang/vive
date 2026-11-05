"""Expand private host signatures from supplied checked declaration metadata.

No query, source reconstruction, inferred scalar policy or execution authority is
introduced here. Ordinary checking binds the explicit result and its guards.
"""
from dataclasses import replace
import re

from .core_calls import borrowed
from .host_schemas import build_host_schemas
from .model import Function, HostType, fail
from .parser import RESERVED


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def _name(value):
    return (type(value) is str and re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', value) is not None
            and value not in RESERVED)


def _location(token):
    return dict(line=token.line, column=token.column, **({'source': token.source} if token.source is not None else {}))


def _input(provider, name):
    interface = provider.interface
    _require(type(interface) is dict and type(interface.get('procedures')) is list,
             'requires a checked Core procedure catalogue')
    _require(all(type(row) is dict for row in interface['procedures']), 'malformed Core procedure metadata')
    rows = [row for row in interface['procedures'] if row.get('name') == name]
    _require(len(rows) == 1, 'requires exactly one public Core procedure')
    procedure = rows[0]
    _require(all(type(procedure.get(key)) is list and not procedure[key]
                 for key in ('params', 'keyParams', 'orderParams'))
             and procedure.get('finiteDomains', {}) == {}, 'generic/family procedures require a separate profile')
    formals = procedure.get('formals')
    _require(type(formals) is list and len(formals) == 2 and all(type(row) is dict for row in formals),
             'requires exactly one host input and one success-only word output')
    _require(all(type(row.get(key)) is bool for row in formals for key in ('entry', 'ok', 'err')),
             'Core formal occupancy must use Boolean facts')
    _require(all(type(row.get('name')) is str and row['name'] for row in formals)
             and len({row['name'] for row in formals}) == 2, 'Core formal names must be distinct')
    _require(not any(borrowed(row) for row in formals), 'origin-dependent formals require a separate profile')
    incoming = [row for row in formals if row['entry']]
    outgoing = [row for row in formals if not row['entry']]
    _require(len(incoming) == len(outgoing) == 1, 'requires one live input and one fresh output')
    host, output = incoming[0], outgoing[0]
    _require(_name(host['name']), 'host parameter must have a representable Source name')
    ty = host.get('ty')
    _require(type(ty) is dict and set(ty) == {'kind', 'name'} and ty['kind'] == 'host-record'
             and type(ty['name']) is str, 'incoming formal must be an exact host-record')
    _require(host.get('valueInput') is True and host['ok'] and host['err'], 'host input requires retained val on both exits')
    _require(output.get('ty') == {'kind': 'word'} and output['ok'] and not output['err'],
             'fresh output must be an ordinary success-only word')
    _require(output.get('valueInput') is None or output['valueInput'] is False, 'fresh output cannot have valueInput')
    build_host_schemas(interface, [ty['name']])
    # Reuse the authoritative normal host binder as well as the narrower shape
    # checks above. Result domains/tags remain entirely Source-authored.
    provider.bind_host_outcome(name, [host['name']], [(host['name'], ty['name'])], 1, 0)
    return host['name'], ty['name']


def expand(parser, functions, library):
    """Replace raw member stubs afresh; leave all functions intact on refusal."""
    groups = getattr(parser, 'core_projection_groups', ())
    if not groups:
        return
    replacements = {}
    for group in groups:
        for member in group['members']:
            try:
                provider = library.provider if library is not None else None
                _require(provider is not None and getattr(provider, 'source_host_bindings', None) is True,
                         'projection groups require a checked Source host provider')
                _require(member.text in functions and member.text not in replacements,
                         'projection member must reserve one private declaration')
                parameter, kind = _input(provider, member.text)
                token = replace(member, text=parameter)
                function = Function(member.text, member, False,
                                    [(token, replace(member, text=kind))], group['result'], None)
                function.annotations = {parameter: HostType(kind)}
                function.modes = {parameter: 'view'}
                function.projection_origin = dict(kind='core-projection-group', member=member.text,
                    start=_location(group['start']), end=_location(group['end']))
                replacements[member.text] = function
            except (ValueError, TypeError, KeyError, AttributeError) as error:
                fail('S_LIBRARY', str(error), member)
    functions.update(replacements)
