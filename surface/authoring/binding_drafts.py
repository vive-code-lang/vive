"""Internal scalar binding-draft experiment; no public command or new syntax.

The existing Lean inquiry supplies physical admission. Callers must supply every
Source refinement and explicitly recheck the draft in its surrounding module.
An interface projection is not evidence of provider-body freshness or behavior.
"""
from dataclasses import dataclass

from surface.tools.native_frontend import request

PLACEHOLDER = '/* BINDING_DRAFT */'


def _identifier(value):
    if not isinstance(value, str):
        raise ValueError('binding names and type names must be strings')
    tree = request('parse', path='<source>',
                   source=f'module binding_identifier; domain {value}=0..0;')
    declarations = tree['declarations']
    if (tree['imports'] or len(declarations) != 1
            or declarations[0]['kind'] != 'domain'
            or declarations[0]['name']['text'] != value):
        raise ValueError('one unqualified identifier is required')
    return value


def _retained_words(plan):
    # Deliberately narrower than the normal binder, which also admits other
    # scalar occupancy patterns. This experiment grants no additional authority.
    for formal in plan['formals']:
        if formal['ty'] != {'kind': 'word'}:
            raise ValueError('the draft experiment supports only word carriers')
        if formal['entry'] and not (formal['ok'] and formal['err']):
            raise ValueError('the draft experiment requires retained scalar inputs')
    if (plan['stored'] is not None or len(plan['ok']['outputs']) != 1
            or len(plan['err']['outputs']) != 1):
        raise ValueError('the draft experiment requires one word on each exit')


@dataclass(frozen=True)
class BindingDraft:
    target: str
    prototype: str
    plan: dict

    def source(self, template):
        if template.count(PLACEHOLDER) != 1:
            raise ValueError('the surrounding module requires exactly one binding placeholder')
        return template.replace(PLACEHOLDER, self.prototype)


def draft_binding(interface, *, target, parameters, success, error, provider_options):
    """Draft an ordinary prototype from explicit ordered name/type assignments.

    No domain, effect, finalizer, generic instance, alias or exit policy is
    inferred. The returned text is a draft, not an admitted program. Options are
    forwarded exactly; this helper never turns on an inquiry admission flag.
    """
    parameters = tuple(parameters)
    identifiers = [target, success, error]
    for name, type_name in parameters:
        identifiers.extend((name, type_name))
    for identifier in dict.fromkeys(identifiers):
        _identifier(identifier)
    plan = request('provider-inquiry', path='', action='bind',
                   providerInterface=interface, providerOptions=provider_options,
                   callee=target,
                   arguments=[[name, {'kind': 'word'}] for name, _ in parameters],
                   successCount=1, errorCount=1)
    _retained_words(plan)
    arguments = ','.join(f'{name}:{type_name}' for name, type_name in parameters)
    prototype = f'{target}({arguments})->Result[{success},{error}];'
    return BindingDraft(target, prototype, plan)


def recheck(draft, template, *, interface, provider_options, path='<source>'):
    """Recheck actual draft text with the current ordinary frontend and options.

    This can also check an intentionally edited draft. Its saved plan is never
    authority: the frontend computes a fresh binding from the supplied interface.
    Full provider closure freshness and runtime qualification remain separate.
    """
    result = request('inspect', path=path, source=draft.source(template),
                     providerInterface=interface, providerOptions=provider_options)
    _retained_words(result['providers'][draft.target])
    return result
