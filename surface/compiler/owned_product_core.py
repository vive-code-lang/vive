"""Internal owned-product Core generation, not Source admission or metadata authority."""
from dataclasses import dataclass
import re

from surface.compiler.core_calls import OwnerCall
from surface.compiler.core_instances import Instance

_BUFFER = {'kind': 'buffer', 'element': {'kind': 'word'}}
_NAME = re.compile(r'Owned[A-Za-z0-9_]{1,48}\Z')
_CALLEE = re.compile(r'[A-Za-z_][A-Za-z0-9_]*(?:<word(?:,word)*>)?\Z')


def _require(condition, message):
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class OwnedProductPlan:
    name: str
    metadata_words: int
    terminal_procedure: str
    source_singletons: tuple
    provider_path: str

    def __post_init__(self):
        _require(isinstance(self.name, str) and _NAME.fullmatch(self.name), 'invalid internal product name')
        _require(type(self.metadata_words) is int and 0 <= self.metadata_words <= 4, 'invalid metadata width')
        _require(isinstance(self.terminal_procedure, str) and _CALLEE.fullmatch(self.terminal_procedure), 'unsafe terminal spelling')

    @property
    def core_type(self):
        return self.name

    @property
    def make_name(self):
        return self.name + '_make'

    @property
    def unpack_name(self):
        return self.name + '_unpack'

    @property
    def finish_name(self):
        return self.name + '_finish'

    @property
    def field_schema(self):
        return (('child', 'buffer<word>'), *tuple((f'm{i}', 'word') for i in range(self.metadata_words)))

    @property
    def typed_slots(self):
        return dict(wrapper=self.core_type, child='buffer<word>',
                    metadata=tuple('word' for _ in range(self.metadata_words)))

    def render(self):
        """Caller imports the checked provider; type and workers remain private.

        Requires Core's private-resource declaration dispatch; this generator
        does not add that Core parser rule or grant Source admission.
        """
        names = [f'm{i}' for i in range(self.metadata_words)]
        saved = [f's{i}' for i in range(self.metadata_words)]
        restored = [f'r{i}' for i in range(self.metadata_words)]
        words = lambda xs: ' '.join(xs) or '-'
        fields = ' '.join(f'{n}:{t}' for n, t in self.field_schema)
        make_inputs = ' '.join(['child:buffer<word>', *(n + ':word' for n in names), 'box?:' + self.core_type])
        lines = [f'private resource {self.core_type} {fields}', '',
                 f'private proc {self.make_name} in {make_inputs} ok {words([*names, "box"])} err {words(["child", *names])}']
        if saved:
            lines.append('  locals ' + ' '.join(n + ':word' for n in saved))
        lines += [f'  set {dest} {src}' for dest, src in zip(saved, names)]
        lines += ['  pack box ' + ' '.join(['child', *saved]), '  return ok', 'end', '']
        outputs = ['child?:buffer<word>', *(n + '?:word' for n in restored)]
        lines += [f'private proc {self.unpack_name} in box:{self.core_type} ' + ' '.join(outputs)
                  + ' ok ' + words(['child', *restored]) + ' err box',
                  '  unpack box ' + ' '.join(['child', *restored]), '  return ok', 'end', '',
                  f'private proc {self.finish_name} in box:{self.core_type} ok - err -',
                  '  locals ' + ' '.join(['child:buffer<word>', *(n + ':word' for n in restored)]),
                  '  unpack box ' + ' '.join(['child', *restored])]
        lines += ['  drop ' + n for n in restored]
        lines += [f'  call {self.terminal_procedure} child -> done refused',
                  'done:', '  return ok', 'refused:', '  return err', 'end', '']
        return '\n'.join(lines)


def select_product(name, metadata_words, *, terminal, instance):
    """Recheck a narrow plan supplied with an already checked Core instance.

    This validates shapes, not the provenance of caller-supplied metadata.
    Source singleton outcomes are recorded separately from Core physical ports.
    """
    _require(isinstance(name, str) and _NAME.fullmatch(name), 'require a bounded internal Owned name')
    _require(type(metadata_words) is int and 0 <= metadata_words <= 4, 'require zero to four metadata words')
    _require(type(terminal) is OwnerCall and type(instance) is Instance, 'require ordinary OwnerCall and checked Instance')
    ty, spelling = instance.terminal_type()
    _require(ty == _BUFFER and spelling == 'buffer<word>', 'require an ordinary checked word buffer')
    proc = instance.procedure
    _require(not any(proc.get(k) for k in ('params', 'keyParams', 'orderParams', 'finiteDomains')),
             'require a closed unconstrained instance')
    _require(len(proc['formals']) == 1, 'terminal may have no extra physical ports')
    formal = proc['formals'][0]
    _require(all(type(formal[k]) is bool for k in ('entry', 'ok', 'err')) and
             (formal['entry'], formal['ok'], formal['err']) == (True, False, False),
             'terminal must consume its sole owner on both exits')
    _require(terminal.mode == 'take' and terminal.owner == formal['name'] and
             terminal.inputs == terminal.formals == (terminal.owner,) and
             terminal.occupancy == ((True, False, False),) and
             terminal.success is None and terminal.error is None,
             'OwnerCall must match the sole checked consuming port')
    _require(isinstance(instance.callee, str) and _CALLEE.fullmatch(instance.callee) and
             instance.callee.split('<', 1)[0] == proc['name'] and terminal.procedure == instance.callee,
             'require the exact safely rendered checked terminal')
    _require(type(terminal.constants) is tuple and len(terminal.constants) == 2 and
             all(type(n) is int and 0 <= n < 2**64 for n in terminal.constants),
             'require reconstructed Source word singletons, not physical outputs')
    return OwnedProductPlan(name, metadata_words, instance.callee, terminal.constants,
                            str(instance.library.path))


def plan_for_product(product):
    """Project a checked semantic descriptor onto internal physical workers.

    Metadata domain guards belong to future Source construction admission; this
    projection does not check values or authorize a Source constructor/unpack.
    """
    from surface.compiler.owned_products import OwnedProduct
    _require(type(product) is OwnedProduct, 'require a checked private product descriptor')
    plan = select_product(product.core_name, product.metadata_words,
                          terminal=product.terminal, instance=product.instance)
    _require(plan.field_schema == product.core_fields, 'semantic and physical field layouts differ')
    return plan
